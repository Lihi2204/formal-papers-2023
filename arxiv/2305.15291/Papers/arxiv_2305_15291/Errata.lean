module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.Defs
public import Papers.arxiv_2305_15291.ArcFlowDefs
public import Papers.arxiv_2305_15291.ArcFlowDecompose
public import Papers.arxiv_2305_15291.ArcFlow
public import Papers.arxiv_2305_15291.Examples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalized Errata and Counterexamples for `arXiv:2305.15291`

Machine-checked counterexamples, non-vacuity witnesses, and repaired counterparts for five
compiled-source mathematical discrepancies in Yulle G. F. Borges, Rafael C. S. Schouery, and
Flávio K. Miyazawa, *"Mathematical Models and Exact Algorithms for the Colored Bin Packing
Problem"* (`arXiv:2305.15291`, 2023), proved under standard Lean axioms.

## Main declarations

- **Erratum 1** (`tex/pseudo.tex:29`, `\eqref{constr:mlaf:flow}`):
  `erratum_mlaf_literal_infeasible`, `erratum_mlaf_literal_example1_infeasible`,
  `erratum_mlaf_repaired_example1_feasible`, `erratum_mlaf_repaired_example1_caaf`.
- **Erratum 2** (`tex/preliminaries.tex:133`, `Alternate` color ordering):
  `alternateByColorOrder`, `erratum2Inst`, `erratum2Inst_hypotheses`,
  `erratum_alternate_nondecreasing_fails`, `erratum_alternate_nonincreasing_succeeds`.
- **Erratum 3** (`tex/pseudo.tex:156`, `DecomposeAF` blocking loop):
  `IsLiteralLoopBlocked`, `erratum3Inst`, `erratum3Flow`, `erratum3Flow_feasible`,
  `erratum_blockingLoop_blocks_all_outgoing`, `erratum_blockingDef_unblocked`.
- **Erratum 4** (`tex/pseudo.tex:175-180`, `DecomposeAF` decrement & loop-nested `z` update):
  `erratum4Inst`, `erratum4Flow`, `erratum4Flow_feasible`, `erratum4WalkP_unblocked`,
  `erratum_decompose_bottleneck_violates_colorAlt`,
  `erratum_decompose_loop_z_violates_flow`, `erratum_decompose_repaired_step_feasible`.
- **Erratum 5** (`tex/pseudo.tex:304`, normal patterns over `I` instead of `I'`):
  `literalNormalPointsI`, `repairedNormalPointsI'`, `IsSupportedOnVertices`,
  `erratum5Inst`, `erratum5_one_bin_exists`, `erratum_normalPatterns_I_lp_lb`,
  `erratum_normalPatterns_I_milp_ge_two`, `erratum_normalPatterns_I'_one_bin_feasible`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private theorem walkAssignment_one_int {V : Type*} {A : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk A s t) {u v : V} (e : A u v) :
    ∃ n : ℕ, TauCeti.walkAssignment p (1 : ℝ) e = n :=
  ⟨_, by rw [TauCeti.walkAssignment_apply, nsmul_eq_mul, mul_one]⟩

/-! ## Erratum 1: Per-color sink conservation in `AF_ml` -/

/-- Under the literal per-color sink conservation constraint of `\eqref{constr:mlaf:flow}`
(`tex/pseudo.tex:29`), every CBPP instance with at least one item type is infeasible. -/
theorem erratum_mlaf_literal_infeasible {I : CBPPInstance} (hm : 0 < I.m) :
    ¬ ∃ (x : TauCeti.Assignment (MLArc I) ℝ) (z : ℝ), IsMLAFLiteralFlow I x z := by
  rintro ⟨x, z, h⟩
  have hz : z = 0 := ml_literalFlow_z_eq_zero h
  rcases (isMLAFLiteralFlow_def I x z).1 h with ⟨hnonneg, _, hsrc, hint, hsink, hdem⟩
  have hx0 : ∀ n : ℕ, ∀ v : MLVertex I, v.pos = n →
      ∀ (w : MLVertex I) (e : MLArc I v w), x e = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v rfl w e
      have hin0 : (∑ u : MLVertex I, ∑ e' : MLArc I u v, x e') = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e' _ ↦
          ih u.pos (mlArc_pos_lt e') u rfl v e'
      have hex0 : TauCeti.excessAt x v = 0 := by
        cases v with
        | source => rw [hsrc, hz, neg_zero]
        | node j q =>
          by_cases hj : j.1 + 1 < I.L
          · exact hint j q hj
          · have hL := I.L_pos
            have hjeq : j = ⟨I.L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
              Fin.ext (by dsimp only; have := j.2; omega)
            rw [hjeq, ← MLVertex.sink_def, hsink q, hz]
      rw [TauCeti.excessAt_def, hin0, zero_sub, neg_eq_zero] at hex0
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun e' _ ↦ hnonneg v u e').1 hex0 w (Finset.mem_univ w)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hnonneg v w e').1
        hw0 e (Finset.mem_univ e)
  let u₀ : Fin I.m := ⟨0, hm⟩
  have hzero : mlDemandSum I x u₀ = 0 := by
    rw [mlDemandSum_def]
    exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦
      Finset.sum_eq_zero fun e _ ↦ by rw [hx0 v.pos v rfl w e]; simp
  have hpos : (0 : ℝ) < (I.demand u₀ : ℝ) := by exact_mod_cast I.demand_pos u₀
  linarith [hdem u₀]

/-- Concrete witness on `example1`: the literal `AF_ml` sink equation admits no feasible flow. -/
theorem erratum_mlaf_literal_example1_infeasible :
    ¬ ∃ (x : TauCeti.Assignment (MLArc example1) ℝ) (z : ℝ), IsMLAFLiteralFlow example1 x z :=
  erratum_mlaf_literal_infeasible (by decide)

private def ex1MLLoss (i : Fin example1.L) (hi : i.1 + 1 < example1.L) (q : Fin example1.Q) :
    MLArc example1 (.node i q) (MLVertex.sink example1 q) :=
  (MLVertex.sink_def example1 q).symm ▸ MLArc.lossArc i hi q

private theorem ex1MLLoss_isItemFor (i : Fin example1.L) (hi : i.1 + 1 < example1.L)
    (q : Fin example1.Q) (u : Fin example1.m) :
    (ex1MLLoss i hi q).isItemFor example1 u ↔ False := by
  have h : ∀ (t : MLVertex example1)
      (ht : t = .node ⟨example1.L - 1, Nat.sub_lt example1.L_pos Nat.one_pos⟩ q),
      (ht.symm ▸ MLArc.lossArc i hi q : MLArc example1 (.node i q) t).isItemFor example1 u ↔
        False := by rintro _ rfl; exact MLArc.isItemFor_lossArc example1 u i hi q
  exact h (MLVertex.sink example1 q) (MLVertex.sink_def example1 q)

private def ex1MLWalk1 : TauCeti.ArrowWalk (MLArc example1) .source (MLVertex.sink example1 1) :=
  (((TauCeti.ArrowWalk.nil .source).cons
      (MLArc.sourceArc ⟨3, by decide⟩ (0 : Fin example1.Q) ⟨⟨0, by decide⟩, rfl, rfl⟩)).cons
      (MLArc.itemArc ⟨3, by decide⟩ ⟨6, by decide⟩ (0 : Fin example1.Q) (1 : Fin example1.Q)
        (by decide) (by decide) ⟨⟨1, by decide⟩, rfl, rfl⟩)).cons
      (ex1MLLoss ⟨6, by decide⟩ (by decide) (1 : Fin example1.Q))

private def ex1MLWalk2 : TauCeti.ArrowWalk (MLArc example1) .source (MLVertex.sink example1 2) :=
  (((TauCeti.ArrowWalk.nil .source).cons
      (MLArc.sourceArc ⟨3, by decide⟩ (0 : Fin example1.Q) ⟨⟨0, by decide⟩, rfl, rfl⟩)).cons
      (MLArc.itemArc ⟨3, by decide⟩ ⟨6, by decide⟩ (0 : Fin example1.Q) (2 : Fin example1.Q)
        (by decide) (by decide) ⟨⟨2, by decide⟩, rfl, rfl⟩)).cons
      (ex1MLLoss ⟨6, by decide⟩ (by decide) (2 : Fin example1.Q))

private def ex1MLWalk3 : TauCeti.ArrowWalk (MLArc example1) .source (MLVertex.sink example1 2) :=
  ((TauCeti.ArrowWalk.nil .source).cons
      (MLArc.sourceArc ⟨1, by decide⟩ (2 : Fin example1.Q) ⟨⟨3, by decide⟩, rfl, rfl⟩)).cons
      (ex1MLLoss ⟨1, by decide⟩ (by decide) (2 : Fin example1.Q))

private theorem mlDemandSum_add {I : CBPPInstance}
    (x y : TauCeti.Assignment (MLArc I) ℝ) (u : Fin I.m) :
    mlDemandSum I (x + y) u = mlDemandSum I x u + mlDemandSum I y u := by
  simp_rw [mlDemandSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private theorem mlDemandSum_single {I : CBPPInstance} {v w : MLVertex I} (e : MLArc I v w)
    (u : Fin I.m) :
    mlDemandSum I (TauCeti.Assignment.single e (1 : ℝ)) u =
      if e.isItemFor I u then 1 else 0 := by
  rw [mlDemandSum_def, Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w),
    Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
  · intro w' _ hw'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1
      (fun h ↦ hw' (congrArg (fun a : Σ x y, MLArc I x y ↦ a.2.1) h))]; simp
  · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hv' (congrArg Sigma.fst h))]; simp

private theorem mlDemandSum_walk_zero {I : CBPPInstance} (v : MLVertex I) (u : Fin I.m) :
    mlDemandSum I (TauCeti.walkAssignment (TauCeti.ArrowWalk.nil v :
      TauCeti.ArrowWalk (MLArc I) v v) (1 : ℝ)) u = 0 := by
  simp [TauCeti.walkAssignment_nil, mlDemandSum_def]

private theorem mlDemandSum_walk_cons {I : CBPPInstance} {s v w : MLVertex I}
    (p : TauCeti.ArrowWalk (MLArc I) s v) (e : MLArc I v w) (u : Fin I.m) :
    mlDemandSum I (TauCeti.walkAssignment (p.cons e) (1 : ℝ)) u =
      mlDemandSum I (TauCeti.walkAssignment p (1 : ℝ)) u +
        if e.isItemFor I u then 1 else 0 := by
  rw [TauCeti.walkAssignment_cons, mlDemandSum_add, mlDemandSum_single]

/-- Repaired counterpart on `example1`: under summed sink conservation, `AF_ml` admits an
integer feasible 3-bin solution. -/
theorem erratum_mlaf_repaired_example1_feasible :
    ∃ x : TauCeti.Assignment (MLArc example1) ℝ, IsMLAFFEasible example1 x 3 := by
  let x1 := TauCeti.walkAssignment ex1MLWalk1 (1 : ℝ)
  let x2 := TauCeti.walkAssignment ex1MLWalk2 (1 : ℝ)
  let x3 := TauCeti.walkAssignment ex1MLWalk3 (1 : ℝ)
  refine ⟨x1 + x2 + x3, (isMLAFFEasible_def _ _ _).2 ⟨?_, ?_⟩⟩
  · refine IsMLAFLPRelaxFeasible.of_interior ?_ (by norm_num) ?_ ?_ ?_
    · intro v w e
      have h1 : 0 ≤ x1 e :=
        TauCeti.walkAssignment_nonneg ex1MLWalk1 (zero_le_one : (0 : ℝ) ≤ 1) v w e
      have h2 : 0 ≤ x2 e :=
        TauCeti.walkAssignment_nonneg ex1MLWalk2 (zero_le_one : (0 : ℝ) ≤ 1) v w e
      have h3 : 0 ≤ x3 e :=
        TauCeti.walkAssignment_nonneg ex1MLWalk3 (zero_le_one : (0 : ℝ) ≤ 1) v w e
      change 0 ≤ x1 e + x2 e + x3 e; linarith
    · have hne1 : (.source : MLVertex example1) ≠ MLVertex.sink example1 1 := by
        rw [MLVertex.sink_def]; simp
      have hne2 : (.source : MLVertex example1) ≠ MLVertex.sink example1 2 := by
        rw [MLVertex.sink_def]; simp
      rw [TauCeti.excessAt_add, TauCeti.excessAt_add, TauCeti.excessAt_walkAssignment,
        TauCeti.excessAt_walkAssignment, TauCeti.excessAt_walkAssignment,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
    · intro j q hj
      have hns : (MLVertex.node j q : MLVertex example1) ≠ .source := by simp
      have hnk : ∀ c : Fin example1.Q,
          (MLVertex.node j q : MLVertex example1) ≠ MLVertex.sink example1 c := fun c heq ↦ by
        have hp := congrArg MLVertex.pos heq; rw [MLVertex.pos_node, MLVertex.pos_sink] at hp; omega
      rw [TauCeti.excessAt_add, TauCeti.excessAt_add, TauCeti.excessAt_walkAssignment,
        TauCeti.excessAt_walkAssignment, TauCeti.excessAt_walkAssignment,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hnk 1)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hnk 2)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hns)]; ring
    · intro u
      rw [mlDemandSum_add, mlDemandSum_add]
      dsimp only [x1, x2, x3, ex1MLWalk1, ex1MLWalk2, ex1MLWalk3]
      simp only [mlDemandSum_walk_cons, mlDemandSum_walk_zero,
        MLArc.isItemFor_sourceArc, MLArc.isItemFor_itemArc, ex1MLLoss_isItemFor]
      have h12 : (1 : Fin example1.Q) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
      rcases u with ⟨u, hu⟩; have hu4 : u < 4 := by simpa [example1_m] using hu
      interval_cases u
      · have h1 : example1.len ⟨0, hu⟩ = 4 := rfl; have h2 : example1.color ⟨0, hu⟩ = 0 := rfl
        have h3 : example1.demand ⟨0, hu⟩ = 2 := rfl
        simp only [h1, h2, h3, and_self, false_and, ↓reduceIte, Nat.reduceEqDiff,
          add_zero, zero_add]; norm_num
      · have h1 : example1.len ⟨1, hu⟩ = 3 := rfl; have h2 : example1.color ⟨1, hu⟩ = 1 := rfl
        have h3 : example1.demand ⟨1, hu⟩ = 1 := rfl
        simp only [h1, h2, h3, h12.symm, and_self, and_false, false_and, ↓reduceIte,
          Nat.reduceEqDiff, add_zero, zero_add]; norm_num
      · have h1 : example1.len ⟨2, hu⟩ = 3 := rfl; have h2 : example1.color ⟨2, hu⟩ = 2 := rfl
        have h3 : example1.demand ⟨2, hu⟩ = 1 := rfl
        simp only [h1, h2, h3, h12, and_self, and_false, false_and, ↓reduceIte,
          Nat.reduceEqDiff, add_zero, zero_add]; norm_num
      · have h1 : example1.len ⟨3, hu⟩ = 2 := rfl; have h2 : example1.color ⟨3, hu⟩ = 2 := rfl
        have h3 : example1.demand ⟨3, hu⟩ = 1 := rfl
        simp only [h1, h2, h3, and_self, false_and, ↓reduceIte, Nat.reduceEqDiff,
          add_zero, zero_add]; norm_num
  · rw [isMLIntegral_def]; refine ⟨⟨3, by norm_num⟩, fun _ _ e ↦ ?_⟩
    obtain ⟨n1, h1⟩ := walkAssignment_one_int ex1MLWalk1 e
    obtain ⟨n2, h2⟩ := walkAssignment_one_int ex1MLWalk2 e
    obtain ⟨n3, h3⟩ := walkAssignment_one_int ex1MLWalk3 e
    exact ⟨n1 + n2 + n3, by simp [x1, x2, x3, Pi.add_apply, h1, h2, h3]⟩

/-- Repaired counterpart on `example1`: `AF_ca` also admits an integer feasible 3-bin solution. -/
theorem erratum_mlaf_repaired_example1_caaf :
    ∃ x : TauCeti.Assignment (CAArc example1) ℝ, IsCAAFFeasible example1 x 3 :=
  (af_ca_models_cbpp example1 3).1 ⟨example1OptSolution, example1OptSolution_numBins⟩

/-! ## Erratum 2: Color ordering in `Alternate(S, Q)` -/

/-- Faithfully implements `Alternate(S, Q)` (`tex/preliminaries.tex:136-171`) parameterized by an
explicit color order `order : List (Fin I.Q)`: the first color opens `k = |S_{order[0]}|` buckets,
remaining colors are distributed round-robin across those `k` buckets, and the buckets are
concatenated. -/
noncomputable def alternateByColorOrder (I : CBPPInstance) (S : Finset I.CopyItem)
    (order : List (Fin I.Q)) : List I.CopyItem :=
  match order with
  | [] => []
  | q₀ :: rest =>
      let sq₀ := (I.colorPart S q₀).toList
      if hne : sq₀ = [] then []
      else
        let k := sq₀.length
        have hk : 0 < k := List.length_pos_iff.2 hne
        let initBuckets : Fin k → List I.CopyItem := fun i ↦ [sq₀[i]]
        let remaining : List I.CopyItem := rest.flatMap fun q ↦ (I.colorPart S q).toList
        let finalBuckets := CBPPInstance.distributeBuckets k hk remaining 0 initBuckets
        (List.finRange k).flatMap finalBuckets

theorem alternateByColorOrder_def (I : CBPPInstance) (S : Finset I.CopyItem)
    (order : List (Fin I.Q)) :
    alternateByColorOrder I S order =
      match order with
      | [] => []
      | q₀ :: rest =>
          let sq₀ := (I.colorPart S q₀).toList
          if hne : sq₀ = [] then []
          else
            let k := sq₀.length
            have hk : 0 < k := List.length_pos_iff.2 hne
            let initBuckets : Fin k → List I.CopyItem := fun i ↦ [sq₀[i]]
            let remaining : List I.CopyItem := rest.flatMap fun q ↦ (I.colorPart S q).toList
            let finalBuckets := CBPPInstance.distributeBuckets k hk remaining 0 initBuckets
            (List.finRange k).flatMap finalBuckets := by rfl

/-- Concrete valid CBPP instance for Erratum 2: `L = 3`, `Q = 2`, `m = 2`, item 0 has
`(len = 1, demand = 1, color = 0)` and item 1 has `(len = 1, demand = 2, color = 1)`. -/
@[expose]
def erratum2Inst : CBPPInstance where
  L := 3
  L_pos := by decide
  Q := 2
  Q_ge_two := by decide
  m := 2
  len := ![1, 1]
  len_pos := by intro u; fin_cases u <;> decide
  demand := ![1, 2]
  demand_pos := by intro u; fin_cases u <;> decide
  color := ![0, 1]
  unique_len_color := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem erratum2Inst_L : erratum2Inst.L = 3 := rfl
theorem erratum2Inst_Q : erratum2Inst.Q = 2 := rfl
theorem erratum2Inst_m : erratum2Inst.m = 2 := rfl

private def e2c00 : erratum2Inst.CopyItem := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private def e2c10 : erratum2Inst.CopyItem := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
private def e2c11 : erratum2Inst.CopyItem := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

private theorem e2_copy_cases (x : erratum2Inst.CopyItem) :
    x = e2c00 ∨ x = e2c10 ∨ x = e2c11 := by
  rcases x with ⟨⟨u, hu⟩, ⟨k, hk⟩⟩; have hu2 : u < 2 := hu
  interval_cases u
  · have hk1 : k < 1 := hk; interval_cases k; exact Or.inl rfl
  · have hk2 : k < 2 := hk; interval_cases k
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma erratum2_card_univ : (Finset.univ : Finset erratum2Inst.CopyItem).card = 3 := by
  rw [Finset.card_univ, CBPPInstance.card_copyItem]; decide

private lemma erratum2_colorPart0_card : (erratum2Inst.colorPart Finset.univ 0).card = 1 := by
  have hne : (0 : Fin erratum2Inst.Q) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have heq : erratum2Inst.colorPart Finset.univ 0 = {e2c00} := by
    ext x; rw [CBPPInstance.mem_colorPart_iff, Finset.mem_singleton, CBPPInstance.copyColor_def]
    rcases e2_copy_cases x with rfl | rfl | rfl
    · rw [show erratum2Inst.color e2c00.1 = 0 from rfl]; simp
    · rw [show erratum2Inst.color e2c10.1 = 1 from rfl]
      simp [hne.symm, show e2c10 ≠ e2c00 from by decide]
    · rw [show erratum2Inst.color e2c11.1 = 1 from rfl]
      simp [hne.symm, show e2c11 ≠ e2c00 from by decide]
  rw [heq, Finset.card_singleton]

private lemma erratum2_colorPart1_card : (erratum2Inst.colorPart Finset.univ 1).card = 2 := by
  have hne : (0 : Fin erratum2Inst.Q) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  have heq : erratum2Inst.colorPart Finset.univ 1 = {e2c10, e2c11} := by
    ext x
    rw [CBPPInstance.mem_colorPart_iff, Finset.mem_insert, Finset.mem_singleton,
      CBPPInstance.copyColor_def]
    rcases e2_copy_cases x with rfl | rfl | rfl
    · rw [show erratum2Inst.color e2c00.1 = 0 from rfl]
      simp [hne, show e2c00 ≠ e2c10 from by decide, show e2c00 ≠ e2c11 from by decide]
    · rw [show erratum2Inst.color e2c10.1 = 1 from rfl]; simp
    · rw [show erratum2Inst.color e2c11.1 = 1 from rfl]; simp
  rw [heq, Finset.card_pair]; decide

private theorem distributeBuckets_len_one {α : Type*} {k : ℕ} (hk : k = 1) (hpos : 0 < k)
    (b c : α) (f : Fin k → List α) :
    (List.finRange k).flatMap (CBPPInstance.distributeBuckets k hpos [b, c] 0 f) =
      f ⟨0, hpos⟩ ++ [b, c] := by
  subst hk; rw [CBPPInstance.distributeBuckets_def]; dsimp only
  rw [CBPPInstance.distributeBuckets_def]; dsimp only
  rw [CBPPInstance.distributeBuckets_def]; simp [List.finRange_succ]

private theorem distributeBuckets_len_two {α : Type*} {k : ℕ} (hk : k = 2) (hpos : 0 < k)
    (h1 : 1 < k) (a : α) (f : Fin k → List α) :
    (List.finRange k).flatMap (CBPPInstance.distributeBuckets k hpos [a] 0 f) =
      f ⟨0, hpos⟩ ++ [a] ++ f ⟨1, h1⟩ := by
  subst hk; rw [CBPPInstance.distributeBuckets_def]; dsimp only
  rw [CBPPInstance.distributeBuckets_def]; simp [List.finRange_succ]

/-- Non-vacuity and hypothesis check for Erratum 2: `S = Finset.univ` satisfies `δ^S = 1 ≤ 1`,
`binLength S ≤ L`, and color order `[0, 1]` is strictly non-decreasing in color frequency. -/
theorem erratum2Inst_hypotheses :
    erratum2Inst.discrepancy Finset.univ = 1 ∧
      erratum2Inst.binLength Finset.univ ≤ erratum2Inst.L ∧
      (erratum2Inst.colorPart Finset.univ 0).card ≤
        (erratum2Inst.colorPart Finset.univ 1).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CBPPInstance.discrepancy_def]
    have h0 : erratum2Inst.colorDiscrepancy Finset.univ 0 = -1 := by
      rw [CBPPInstance.colorDiscrepancy_eq, erratum2_colorPart0_card, erratum2_card_univ]; norm_num
    have h1 : erratum2Inst.colorDiscrepancy Finset.univ 1 = 1 := by
      rw [CBPPInstance.colorDiscrepancy_eq, erratum2_colorPart1_card, erratum2_card_univ]; norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_)
      (h1 ▸ Finset.le_sup' (fun q ↦ erratum2Inst.colorDiscrepancy Finset.univ q)
        (Finset.mem_univ 1))
    fin_cases q
    · change erratum2Inst.colorDiscrepancy Finset.univ 0 ≤ 1; omega
    · change erratum2Inst.colorDiscrepancy Finset.univ 1 ≤ 1; omega
  · rw [CBPPInstance.binLength_def]
    have hlen1 : ∀ x : erratum2Inst.CopyItem, erratum2Inst.copyLen x = 1 := fun x ↦ by
      rw [CBPPInstance.copyLen_def]
      rcases e2_copy_cases x with rfl | rfl | rfl <;> rfl
    simp only [hlen1, Finset.sum_const, erratum2_card_univ, smul_eq_mul, mul_one, erratum2Inst_L]
    omega
  · rw [erratum2_colorPart0_card, erratum2_colorPart1_card]; omega

/-- Erratum 2 (`tex/preliminaries.tex:133`): running `Alternate(S, Q)` under the stated
non-decreasing color-frequency order `[0, 1]` produces a non-alternating sequence. -/
theorem erratum_alternate_nondecreasing_fails :
    ¬ erratum2Inst.IsColorAlternating
      (alternateByColorOrder erratum2Inst Finset.univ [0, 1]) := by
  rw [alternateByColorOrder_def]; dsimp only
  set sq0 := (erratum2Inst.colorPart Finset.univ 0).toList
  set sq1 := (erratum2Inst.colorPart Finset.univ 1).toList
  have hlen0 : sq0.length = 1 := by rw [Finset.length_toList]; exact erratum2_colorPart0_card
  have hlen1 : sq1.length = 2 := by rw [Finset.length_toList]; exact erratum2_colorPart1_card
  split_ifs with hc
  · change sq0 = [] at hc; simp [hc] at hlen0
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen0
  obtain ⟨b, c, hbc⟩ := List.length_eq_two.1 hlen1
  have hb_col : erratum2Inst.copyColor b = 1 :=
    (CBPPInstance.mem_colorPart_iff.1 (Finset.mem_toList.1 (by rw [hbc]; simp : b ∈ sq1))).2
  have hc_col : erratum2Inst.copyColor c = 1 :=
    (CBPPInstance.mem_colorPart_iff.1 (Finset.mem_toList.1 (by rw [hbc]; simp : c ∈ sq1))).2
  have hrem : (([1] : List (Fin erratum2Inst.Q)).flatMap
      fun q ↦ (erratum2Inst.colorPart Finset.univ q).toList) = [b, c] := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hbc
  have heq : (List.finRange sq0.length).flatMap
      (CBPPInstance.distributeBuckets sq0.length (List.length_pos_iff.2 hc)
        (([1] : List (Fin erratum2Inst.Q)).flatMap
          fun q ↦ (erratum2Inst.colorPart Finset.univ q).toList)
        0 (fun i ↦ [sq0[i]])) = [a, b, c] := by
    rw [hrem, distributeBuckets_len_one hlen0]; simp [ha]
  rw [heq, CBPPInstance.isColorAlternating_cons_cons, CBPPInstance.isColorAlternating_cons_cons,
    hb_col, hc_col]
  exact fun h ↦ h.2.1 rfl

/-- Repaired counterpart for Erratum 2: running `Alternate(S, Q)` under the non-increasing
color-frequency order `[1, 0]` produces a valid color-alternating permutation of `S`. -/
theorem erratum_alternate_nonincreasing_succeeds :
    erratum2Inst.IsColorAlternating
      (alternateByColorOrder erratum2Inst Finset.univ [1, 0]) ∧
    (alternateByColorOrder erratum2Inst Finset.univ [1, 0]).Perm
      (Finset.univ : Finset erratum2Inst.CopyItem).toList := by
  rw [alternateByColorOrder_def]; dsimp only
  set sq0 := (erratum2Inst.colorPart Finset.univ 0).toList
  set sq1 := (erratum2Inst.colorPart Finset.univ 1).toList
  have hlen0 : sq0.length = 1 := by rw [Finset.length_toList]; exact erratum2_colorPart0_card
  have hlen1 : sq1.length = 2 := by rw [Finset.length_toList]; exact erratum2_colorPart1_card
  split_ifs with hc
  · change sq1 = [] at hc; simp [hc] at hlen1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen0
  obtain ⟨b, c, hbc⟩ := List.length_eq_two.1 hlen1
  have ha_col : erratum2Inst.copyColor a = 0 :=
    (CBPPInstance.mem_colorPart_iff.1 (Finset.mem_toList.1 (by rw [ha]; simp : a ∈ sq0))).2
  have hb_col : erratum2Inst.copyColor b = 1 :=
    (CBPPInstance.mem_colorPart_iff.1 (Finset.mem_toList.1 (by rw [hbc]; simp : b ∈ sq1))).2
  have hc_col : erratum2Inst.copyColor c = 1 :=
    (CBPPInstance.mem_colorPart_iff.1 (Finset.mem_toList.1 (by rw [hbc]; simp : c ∈ sq1))).2
  have hrem : (([0] : List (Fin erratum2Inst.Q)).flatMap
      fun q ↦ (erratum2Inst.colorPart Finset.univ q).toList) = [a] := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact ha
  have heq : (List.finRange sq1.length).flatMap
      (CBPPInstance.distributeBuckets sq1.length (List.length_pos_iff.2 hc)
        (([0] : List (Fin erratum2Inst.Q)).flatMap
          fun q ↦ (erratum2Inst.colorPart Finset.univ q).toList)
        0 (fun i ↦ [sq1[i]])) = [b, a, c] := by
    rw [hrem, distributeBuckets_len_two hlen1 _ (by omega)]; simp [hbc]
  rw [heq]; refine ⟨?_, ?_⟩
  · rw [CBPPInstance.isColorAlternating_cons_cons, CBPPInstance.isColorAlternating_cons_cons,
      ha_col, hb_col, hc_col]
    exact ⟨by decide, by decide, CBPPInstance.isColorAlternating_singleton _ _⟩
  · have hnd_sq1 : sq1.Nodup := Finset.nodup_toList _
    rw [hbc, List.nodup_cons, List.mem_singleton] at hnd_sq1
    have hab : a ≠ b := fun h ↦ absurd ((ha_col.symm.trans (congrArg _ h)).trans hb_col) (by decide)
    have hac : a ≠ c := fun h ↦ absurd ((ha_col.symm.trans (congrArg _ h)).trans hc_col) (by decide)
    have hnd : ([b, a, c] : List erratum2Inst.CopyItem).Nodup := by simp [hab.symm, hac, hnd_sq1.1]
    refine (List.perm_ext_iff_of_nodup hnd Finset.univ.nodup_toList).2 fun x ↦ ?_
    simp only [Finset.mem_toList, Finset.mem_univ, iff_true, List.mem_cons, List.not_mem_nil,
      or_false]
    have hx_col : erratum2Inst.copyColor x = 0 ∨ erratum2Inst.copyColor x = 1 := by
      rcases hq : erratum2Inst.copyColor x with ⟨q, hqlt⟩; have hq2 : q < 2 := hqlt
      interval_cases q
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
    rcases hx_col with hc | hc
    · have hx0 : x ∈ sq0 := Finset.mem_toList.2
        (CBPPInstance.mem_colorPart_iff.2 ⟨Finset.mem_univ x, hc⟩)
      rw [ha, List.mem_singleton] at hx0; exact Or.inr (Or.inl hx0)
    · have hx1 : x ∈ sq1 := Finset.mem_toList.2
        (CBPPInstance.mem_colorPart_iff.2 ⟨Finset.mem_univ x, hc⟩)
      rw [hbc, List.mem_cons, List.mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)

/-! ## Erratum 3: Omitted `q ≠ a` in `DecomposeAF` blocking loop -/

/-- Literal blocking predicate from the `DecomposeAF` pseudocode (`tex/pseudo.tex:156-163`),
which tests all `q ∈ [Q]` with `q ≠ e₂.color` and omits `q ≠ e₁.color`. -/
def IsLiteralLoopBlocked (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    {i j k : CAVertex I} (e₁ : CAArc I i j) (e₂ : CAArc I j k) : Prop :=
  e₁.color = e₂.color ∨
    ∃ q : Fin I.Q, q.castSucc ≠ e₂.color ∧
      caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc

theorem isLiteralLoopBlocked_def (I : CBPPInstance) (x : TauCeti.Assignment (CAArc I) ℝ)
    {i j k : CAVertex I} (e₁ : CAArc I i j) (e₂ : CAArc I j k) :
    IsLiteralLoopBlocked I x e₁ e₂ ↔
      e₁.color = e₂.color ∨
        ∃ q : Fin I.Q, q.castSucc ≠ e₂.color ∧
          caInColorSum I x j q.castSucc = caOutOtherSum I x j q.castSucc := by rfl

/-- Concrete valid CBPP instance for Erratum 3: `L = 2`, `Q = 2`, `m = 2`, item 0 has
`(len = 1, demand = 1, color = 0)` and item 1 has `(len = 1, demand = 1, color = 1)`. -/
@[expose]
def erratum3Inst : CBPPInstance where
  L := 2
  L_pos := by decide
  Q := 2
  Q_ge_two := by decide
  m := 2
  len := ![1, 1]
  len_pos := by intro u; fin_cases u <;> decide
  demand := ![1, 1]
  demand_pos := by intro u; fin_cases u <;> decide
  color := ![0, 1]
  unique_len_color := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem erratum3Inst_L : erratum3Inst.L = 2 := rfl
theorem erratum3Inst_Q : erratum3Inst.Q = 2 := rfl
theorem erratum3Inst_m : erratum3Inst.m = 2 := rfl

/-- Incoming arc `(0, 1, 0)` in `G_ca(erratum3Inst)`. -/
def erratum3Arc1 : CAArc erratum3Inst 0 1 :=
  CAArc.itemArc 0 1 0 (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩

/-- Outgoing arc `(1, 2, 1)` in `G_ca(erratum3Inst)`. -/
def erratum3Arc2 : CAArc erratum3Inst 1 (caSink erratum3Inst) :=
  CAArc.itemArc 1 (caSink erratum3Inst) 1 (by rw [caSink_val]; decide)
    ⟨⟨1, by decide⟩, by rw [caSink_val]; decide, by decide⟩

private def erratum3Walk : TauCeti.ArrowWalk (CAArc erratum3Inst) 0 (caSink erratum3Inst) :=
  ((TauCeti.ArrowWalk.nil 0).cons erratum3Arc1).cons erratum3Arc2

/-- Unit flow along `0 →(0) 1 →(1) 2` in `G_ca(erratum3Inst)`. -/
noncomputable def erratum3Flow : TauCeti.Assignment (CAArc erratum3Inst) ℝ :=
  TauCeti.walkAssignment erratum3Walk 1

private theorem caDemandSum_single_item {I : CBPPInstance} {u v : CAVertex I}
    (e : CAArc I u v) (w : Fin I.m) :
    caDemandSum I (TauCeti.Assignment.single e (1 : ℝ)) w =
      if v.1 - u.1 = I.len w ∧ e.color = (I.color w).castSucc then 1 else 0 := by
  rw [caDemandSum_def, Finset.sum_eq_single_of_mem u (Finset.mem_univ u),
    Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
    Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
  · intro j _ hj; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1
      (fun h ↦ hj (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h))]; simp
  · intro i _ hi; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hi (congrArg Sigma.fst h))]; simp

private theorem caInColorSum_single_item {I : CBPPInstance} {u v : CAVertex I}
    (e : CAArc I u v) (j : CAVertex I) (c : Fin (I.Q + 1)) :
    caInColorSum I (TauCeti.Assignment.single e (1 : ℝ)) j c =
      if v = j ∧ e.color = c then 1 else 0 := by
  rw [caInColorSum_def]; by_cases hvj : v = j
  · subst hvj
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp
    · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
    · intro i _ hi; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hi (congrArg Sigma.fst h))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hvj]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1
      (fun h ↦ hvj (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h).symm)]; simp

private theorem caOutOtherSum_single_item {I : CBPPInstance} {u v : CAVertex I}
    (e : CAArc I u v) (j : CAVertex I) (c : Fin (I.Q + 1)) :
    caOutOtherSum I (TauCeti.Assignment.single e (1 : ℝ)) j c =
      if u = j ∧ e.color ≠ c then 1 else 0 := by
  rw [caOutOtherSum_def]; by_cases huj : u = j
  · subst huj
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp
    · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
    · intro k _ hk; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [TauCeti.Assignment.single_apply_of_ne e 1
        (fun h ↦ hk (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 huj]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ huj (congrArg Sigma.fst h).symm)]; simp

/-- Non-vacuity witness for Erratum 3: `(erratum3Flow, 1)` is an integer feasible `AF_ca`
solution for `erratum3Inst`. -/
theorem erratum3Flow_feasible : IsCAAFFeasible erratum3Inst erratum3Flow 1 := by
  have halt : IsColorAlternatingCAArcWalk erratum3Inst erratum3Walk := by
    rw [isColorAlternatingCAArcWalk_def]
    simp only [erratum3Walk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, erratum3Arc1, erratum3Arc2, CAArc.color_itemArc]
    decide
  have hcore : IsCAAFCore erratum3Inst erratum3Flow 1 := ca_isCAAFCore_walkAssignment_one halt
  have hdem : ∀ u : Fin erratum3Inst.m,
      caDemandSum erratum3Inst erratum3Flow u = (erratum3Inst.demand u : ℝ) := by
    intro u; dsimp only [erratum3Flow, erratum3Walk]
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
      caDemandSum_add, caDemandSum_add, caDemandSum_zero, zero_add,
      caDemandSum_single_item, caDemandSum_single_item]
    have hc1 : erratum3Arc1.color = (0 : Fin erratum3Inst.Q).castSucc :=
      CAArc.color_itemArc _ _ _ _ _
    have hc2 : erratum3Arc2.color = (1 : Fin erratum3Inst.Q).castSucc :=
      CAArc.color_itemArc _ _ _ _ _
    have h01 : (0 : Fin erratum3Inst.Q).castSucc ≠ (1 : Fin erratum3Inst.Q).castSucc :=
      fun h ↦ absurd (congrArg Fin.val (Fin.castSucc_injective _ h)) (by decide)
    rw [hc1, hc2]; rcases u with ⟨u, hu⟩; have hu2 : u < 2 := hu
    interval_cases u
    · have hl : erratum3Inst.len ⟨0, hu⟩ = 1 := rfl; have hc : erratum3Inst.color ⟨0, hu⟩ = 0 := rfl
      have hd : erratum3Inst.demand ⟨0, hu⟩ = 1 := rfl
      simp only [hl, hc, hd, caSink_val, h01.symm, and_false, ↓reduceIte, add_zero, Nat.cast_one]
      have h10 : (1 : CAVertex erratum3Inst).1 - (0 : CAVertex erratum3Inst).1 = 1 := rfl
      rw [h10]; simp
    · have hl : erratum3Inst.len ⟨1, hu⟩ = 1 := rfl; have hc : erratum3Inst.color ⟨1, hu⟩ = 1 := rfl
      have hd : erratum3Inst.demand ⟨1, hu⟩ = 1 := rfl
      simp only [hl, hc, hd, caSink_val, h01, and_false, ↓reduceIte, zero_add, Nat.cast_one]
      have h21 : erratum3Inst.L - (1 : CAVertex erratum3Inst).1 = 1 := rfl
      rw [h21]; simp
  have hint : IsCAIntegral erratum3Inst erratum3Flow 1 :=
    (isCAIntegral_def _ _ _).2 ⟨⟨1, by norm_num⟩, fun _ _ e ↦ walkAssignment_one_int erratum3Walk e⟩
  exact (isCAAFFeasible_def _ _ _).2 ⟨(isCAAFLPRelaxFeasible_def _ _ _).2 ⟨hcore, hdem⟩, hint⟩

/-- At interior vertex `1`, `erratum3Arc1` has flow `1 > 0` and color `0` is tight
(`in(1, 0) = 1 = out_{≠ 0}(1)`). -/
theorem erratum3Flow_tight_at_color0 :
    0 < erratum3Flow erratum3Arc1 ∧
    caInColorSum erratum3Inst erratum3Flow 1 (0 : Fin erratum3Inst.Q).castSucc = 1 ∧
    caOutOtherSum erratum3Inst erratum3Flow 1 (0 : Fin erratum3Inst.Q).castSucc = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : (⟨0, 1, erratum3Arc1⟩ : Σ i j, CAArc erratum3Inst i j) ∈ erratum3Walk.arrows := by
      simp [erratum3Walk]
    rw [erratum3Flow, TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows erratum3Walk) 1 hm]
    norm_num
  · dsimp only [erratum3Flow, erratum3Walk]
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
      caInColorSum_add, caInColorSum_add, caInColorSum_zero, zero_add,
      caInColorSum_single_item, caInColorSum_single_item]
    have hne : caSink erratum3Inst ≠ (1 : CAVertex erratum3Inst) := by rw [caSink_def]; decide
    simp [erratum3Arc1, hne]
  · dsimp only [erratum3Flow, erratum3Walk]
    rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
      caOutOtherSum_add, caOutOtherSum_add, caOutOtherSum_zero, zero_add,
      caOutOtherSum_single_item, caOutOtherSum_single_item]
    have hne01 : (0 : CAVertex erratum3Inst) ≠ 1 := by decide
    have hc2 : erratum3Arc2.color = (1 : Fin erratum3Inst.Q).castSucc :=
      CAArc.color_itemArc _ _ _ _ _
    have hcol : (1 : Fin erratum3Inst.Q).castSucc ≠ (0 : Fin erratum3Inst.Q).castSucc :=
      fun h ↦ absurd (congrArg Fin.val (Fin.castSucc_injective _ h)) (by decide)
    simp only [hne01, false_and, ↓reduceIte, zero_add, true_and, hc2]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcol h

/-- Erratum 3 (`tex/pseudo.tex:156`): under the literal `DecomposeAF` loop (omitting `q ≠ a`),
every outgoing arc from vertex `1` (in particular every positive-flow outgoing arc) is blocked
for `erratum3Arc1`. -/
theorem erratum_blockingLoop_blocks_all_outgoing (k : CAVertex erratum3Inst)
    (e₂ : CAArc erratum3Inst 1 k) :
    IsLiteralLoopBlocked erratum3Inst erratum3Flow erratum3Arc1 e₂ := by
  rw [isLiteralLoopBlocked_def]; by_cases hcol : erratum3Arc1.color = e₂.color
  · exact Or.inl hcol
  · right; refine ⟨0, by simpa [erratum3Arc1] using hcol, ?_⟩
    have ht := erratum3Flow_tight_at_color0; linarith [ht.2.1, ht.2.2]

/-- Repaired counterpart for Erratum 3: under the paper's Definition (`IsBlockedArc`, requiring
`q ∉ {a, b}`), `erratum3Arc2` has positive flow and is NOT blocked for `erratum3Arc1`. -/
theorem erratum_blockingDef_unblocked :
    0 < erratum3Flow erratum3Arc2 ∧
      ¬ IsBlockedArc erratum3Inst erratum3Flow erratum3Arc1 erratum3Arc2 := by
  refine ⟨?_, ?_⟩
  · have hm : (⟨1, caSink erratum3Inst, erratum3Arc2⟩ : Σ i j, CAArc erratum3Inst i j) ∈
        erratum3Walk.arrows := by simp [erratum3Walk]
    rw [erratum3Flow, TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows erratum3Walk) 1 hm]
    norm_num
  · rw [isBlockedArc_def]; push Not
    have hc1 : erratum3Arc1.color = (0 : Fin erratum3Inst.Q).castSucc :=
      CAArc.color_itemArc _ _ _ _ _
    have hc2 : erratum3Arc2.color = (1 : Fin erratum3Inst.Q).castSucc :=
      CAArc.color_itemArc _ _ _ _ _
    have hne : erratum3Arc1.color ≠ erratum3Arc2.color := by
      rw [hc1, hc2]
      exact fun h ↦ absurd (congrArg Fin.val (Fin.castSucc_injective _ h)) (by decide)
    refine ⟨hne, fun q hq1 hq2 _ ↦ ?_⟩
    rcases q with ⟨q, hq⟩; have hq2' : q < 2 := hq
    interval_cases q
    · exact hq1 (hc1 ▸ congrArg Fin.castSucc (Fin.ext rfl))
    · exact hq2 (hc2 ▸ congrArg Fin.castSucc (Fin.ext rfl))

/-! ## Erratum 4: Uncapped bottleneck decrement and loop-nested `z` update in `DecomposeAF` -/

/-- Concrete valid CBPP instance for Erratum 4: `L = 2`, `Q = 3`, `m = 3`, items `u = 0, 1, 2`
with `len = 1`, `color = u`, and demands `[3, 3, 4]`. -/
@[expose]
def erratum4Inst : CBPPInstance where
  L := 2
  L_pos := by decide
  Q := 3
  Q_ge_two := by decide
  m := 3
  len := ![1, 1, 1]
  len_pos := by intro u; fin_cases u <;> decide
  demand := ![3, 3, 4]
  demand_pos := by intro u; fin_cases u <;> decide
  color := ![0, 1, 2]
  unique_len_color := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem erratum4Inst_L : erratum4Inst.L = 2 := rfl
theorem erratum4Inst_Q : erratum4Inst.Q = 3 := rfl
theorem erratum4Inst_m : erratum4Inst.m = 3 := rfl

private theorem fin_e4Q_cases (q : Fin erratum4Inst.Q) : q = 0 ∨ q = 1 ∨ q = 2 := by
  rcases q with ⟨q, hq⟩; have hq3 : q < 3 := hq
  interval_cases q
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))

private lemma e4Q_ne01 : (0 : Fin erratum4Inst.Q) ≠ 1 :=
  fun h ↦ absurd (congrArg Fin.val h) (by decide)
private lemma e4Q_ne02 : (0 : Fin erratum4Inst.Q) ≠ 2 :=
  fun h ↦ absurd (congrArg Fin.val h) (by decide)
private lemma e4Q_ne12 : (1 : Fin erratum4Inst.Q) ≠ 2 :=
  fun h ↦ absurd (congrArg Fin.val h) (by decide)

private theorem e4_len_eq_one (u : Fin erratum4Inst.m) : erratum4Inst.len u = 1 := by
  rcases u with ⟨u, hu⟩; have hu3 : u < 3 := hu; interval_cases u <;> rfl

private theorem e4_color_val (u : Fin erratum4Inst.m) : (erratum4Inst.color u).1 = u.1 := by
  rcases u with ⟨u, hu⟩; have hu3 : u < 3 := hu; interval_cases u <;> rfl

private def e4In (q : Fin erratum4Inst.Q) : CAArc erratum4Inst 0 1 :=
  CAArc.itemArc 0 1 q (by decide)
    ⟨⟨q.1, q.2⟩, e4_len_eq_one ⟨q.1, q.2⟩, Fin.ext (e4_color_val ⟨q.1, q.2⟩)⟩

private def e4Out (q : Fin erratum4Inst.Q) : CAArc erratum4Inst 1 (caSink erratum4Inst) :=
  CAArc.itemArc 1 (caSink erratum4Inst) q (by rw [caSink_val]; decide)
    ⟨⟨q.1, q.2⟩, (e4_len_eq_one ⟨q.1, q.2⟩).trans (by rw [caSink_val]; rfl),
      Fin.ext (e4_color_val ⟨q.1, q.2⟩)⟩

private def e4Walk (a b : Fin erratum4Inst.Q) :
    TauCeti.ArrowWalk (CAArc erratum4Inst) 0 (caSink erratum4Inst) :=
  ((TauCeti.ArrowWalk.nil 0).cons (e4In a)).cons (e4Out b)

/-- The extracted color-alternating walk `P = [(0, 1, 0), (1, 2, 1)]` in `G_ca(erratum4Inst)`. -/
def erratum4WalkP : TauCeti.ArrowWalk (CAArc erratum4Inst) 0 (caSink erratum4Inst) :=
  e4Walk 0 1

/-- Integer feasible 3-color `AF_ca` flow of value `z = 5`:
inflows `(0,1,0)=2, (0,1,1)=1, (0,1,2)=2`; outflows `(1,2,0)=1, (1,2,1)=2, (1,2,2)=2`. -/
noncomputable def erratum4Flow : TauCeti.Assignment (CAArc erratum4Inst) ℝ :=
  TauCeti.walkAssignment (e4Walk 0 2) 1 + TauCeti.walkAssignment (e4Walk 0 2) 1 +
    TauCeti.walkAssignment (e4Walk 1 0) 1 +
    TauCeti.walkAssignment (e4Walk 2 1) 1 + TauCeti.walkAssignment (e4Walk 2 1) 1

private theorem e4Walk_colorAlt {a b : Fin erratum4Inst.Q} (hab : a ≠ b) :
    IsColorAlternatingCAArcWalk erratum4Inst (e4Walk a b) := by
  rw [isColorAlternatingCAArcWalk_def]
  simp only [e4Walk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
    List.singleton_append, List.map_cons, List.map_nil, List.isChain_cons_cons,
    List.isChain_singleton, and_true, e4In, e4Out, CAArc.color_itemArc]
  exact fun h ↦ hab (Fin.castSucc_injective _ h)

private theorem e4Walk_inColorSum (a b q : Fin erratum4Inst.Q) :
    caInColorSum erratum4Inst (TauCeti.walkAssignment (e4Walk a b) 1) 1 q.castSucc =
      if a = q then 1 else 0 := by
  dsimp only [e4Walk]
  rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
    caInColorSum_add, caInColorSum_add, caInColorSum_zero, zero_add,
    caInColorSum_single_item, caInColorSum_single_item]
  have hne : caSink erratum4Inst ≠ (1 : CAVertex erratum4Inst) := by rw [caSink_def]; decide
  have ha : (e4In a).color = a.castSucc := by simp [e4In]
  simp only [hne, false_and, ↓reduceIte, add_zero, true_and, ha]
  by_cases h : a = q
  · subst h; simp
  · have h' : a.castSucc ≠ q.castSucc := fun hc ↦ h (Fin.castSucc_injective _ hc); simp [h, h']

private theorem e4Walk_outOtherSum (a b q : Fin erratum4Inst.Q) :
    caOutOtherSum erratum4Inst (TauCeti.walkAssignment (e4Walk a b) 1) 1 q.castSucc =
      if b ≠ q then 1 else 0 := by
  dsimp only [e4Walk]
  rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
    caOutOtherSum_add, caOutOtherSum_add, caOutOtherSum_zero, zero_add,
    caOutOtherSum_single_item, caOutOtherSum_single_item]
  have hne : (0 : CAVertex erratum4Inst) ≠ (1 : CAVertex erratum4Inst) := by decide
  have hb : (e4Out b).color = b.castSucc := by simp [e4Out]
  simp only [hne, false_and, ↓reduceIte, zero_add, true_and, hb]
  by_cases h : b = q
  · subst h; simp
  · have h' : b.castSucc ≠ q.castSucc := fun hc ↦ h (Fin.castSucc_injective _ hc); simp [h, h']

private theorem e4Walk_demand (a b : Fin erratum4Inst.Q) (u : Fin erratum4Inst.m) :
    caDemandSum erratum4Inst (TauCeti.walkAssignment (e4Walk a b) 1) u =
      (if a.1 = u.1 then 1 else 0) + (if b.1 = u.1 then 1 else 0) := by
  dsimp only [e4Walk]
  rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
    caDemandSum_add, caDemandSum_add, caDemandSum_zero, zero_add,
    caDemandSum_single_item, caDemandSum_single_item]
  have ha : (e4In a).color = a.castSucc := by simp [e4In]
  have hb : (e4Out b).color = b.castSucc := by simp [e4Out]
  have h1 : (1 : CAVertex erratum4Inst).1 - (0 : CAVertex erratum4Inst).1 = erratum4Inst.len u := by
    rw [e4_len_eq_one u]; rfl
  have h2 : (caSink erratum4Inst).1 - (1 : CAVertex erratum4Inst).1 = erratum4Inst.len u := by
    rw [caSink_val, e4_len_eq_one u]; rfl
  simp only [ha, hb, h1, h2, true_and]
  have hca : a.castSucc = (erratum4Inst.color u).castSucc ↔ a.1 = u.1 := by
    rw [Fin.castSucc_inj, Fin.ext_iff, e4_color_val u]
  have hcb : b.castSucc = (erratum4Inst.color u).castSucc ↔ b.1 = u.1 := by
    rw [Fin.castSucc_inj, Fin.ext_iff, e4_color_val u]
  by_cases hpa : a.1 = u.1 <;> by_cases hpb : b.1 = u.1 <;>
    simp [hpa, hpb, hca.2, hcb.2, mt hca.1, mt hcb.1]

/-- Non-vacuity witness for Erratum 4: `(erratum4Flow, 5)` is an integer feasible `AF_ca`
solution for `erratum4Inst`. -/
theorem erratum4Flow_feasible : IsCAAFFeasible erratum4Inst erratum4Flow 5 := by
  have hcore : IsCAAFCore erratum4Inst erratum4Flow 5 := by
    have h02 := ca_isCAAFCore_walkAssignment_one (e4Walk_colorAlt e4Q_ne02)
    have h10 := ca_isCAAFCore_walkAssignment_one (e4Walk_colorAlt e4Q_ne01.symm)
    have h21 := ca_isCAAFCore_walkAssignment_one (e4Walk_colorAlt e4Q_ne12.symm)
    simpa only [erratum4Flow, show (1 : ℝ) + 1 + 1 + 1 + 1 = 5 by norm_num] using
      (((h02.add h02).add h10).add h21).add h21
  have hdem : ∀ u : Fin erratum4Inst.m,
      caDemandSum erratum4Inst erratum4Flow u = (erratum4Inst.demand u : ℝ) := by
    intro u; dsimp only [erratum4Flow]; simp only [caDemandSum_add, e4Walk_demand]
    have h0v : (0 : Fin erratum4Inst.Q).1 = 0 := rfl
    have h1v : (1 : Fin erratum4Inst.Q).1 = 1 := rfl
    have h2v : (2 : Fin erratum4Inst.Q).1 = 2 := rfl
    rcases u with ⟨u, hu⟩; have hu3 : u < 3 := hu
    interval_cases u
    · have hd : erratum4Inst.demand ⟨0, hu⟩ = 3 := rfl; rw [hd, h0v, h1v, h2v]; norm_num
    · have hd : erratum4Inst.demand ⟨1, hu⟩ = 3 := rfl; rw [hd, h0v, h1v, h2v]; norm_num
    · have hd : erratum4Inst.demand ⟨2, hu⟩ = 4 := rfl; rw [hd, h0v, h1v, h2v]; norm_num
  have hint : IsCAIntegral erratum4Inst erratum4Flow 5 := by
    rw [isCAIntegral_def]; refine ⟨⟨5, by norm_num⟩, fun _ _ e ↦ ?_⟩
    obtain ⟨n1, h1⟩ := walkAssignment_one_int (e4Walk 0 2) e
    obtain ⟨n2, h2⟩ := walkAssignment_one_int (e4Walk 1 0) e
    obtain ⟨n3, h3⟩ := walkAssignment_one_int (e4Walk 2 1) e
    exact ⟨n1 + n1 + n2 + n3 + n3, by simp [erratum4Flow, Pi.add_apply, h1, h2, h3]⟩
  exact (isCAAFFeasible_def _ _ _).2 ⟨(isCAAFLPRelaxFeasible_def _ _ _).2 ⟨hcore, hdem⟩, hint⟩

private theorem erratum4Flow_inColor (q : Fin erratum4Inst.Q) :
    caInColorSum erratum4Inst erratum4Flow 1 q.castSucc =
      if q = 0 then 2 else if q = 1 then 1 else 2 := by
  dsimp only [erratum4Flow]; simp only [caInColorSum_add, e4Walk_inColorSum]
  rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
    simp only [e4Q_ne01, e4Q_ne02, e4Q_ne12, e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm,
      ↓reduceIte] <;> norm_num

private theorem erratum4Flow_outOther (q : Fin erratum4Inst.Q) :
    caOutOtherSum erratum4Inst erratum4Flow 1 q.castSucc =
      if q = 0 then 4 else if q = 1 then 3 else 3 := by
  dsimp only [erratum4Flow]; simp only [caOutOtherSum_add, e4Walk_outOtherSum]
  rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
    simp only [ne_eq, e4Q_ne01, e4Q_ne02, e4Q_ne12, e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm,
      not_false_eq_true, not_true_eq_false, ↓reduceIte] <;> norm_num

private theorem erratum4Flow_eval_in (a : Fin erratum4Inst.Q) :
    erratum4Flow (e4In a) = if a = 0 then 2 else if a = 1 then 1 else 2 := by
  have heval : ∀ x y : Fin erratum4Inst.Q,
      TauCeti.walkAssignment (e4Walk x y) (1 : ℝ) (e4In a) = if x = a then 1 else 0 := fun x y ↦ by
    by_cases hxa : x = a
    · subst hxa; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows (e4Walk x y)) (1 : ℝ)
        (by simp [e4Walk])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxa]
      refine TauCeti.walkAssignment_eq_zero_of_notMem (e4Walk x y) (1 : ℝ) fun hm ↦ ?_
      simp only [e4Walk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
        List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · have hc := congrArg (fun p : Σ u v, CAArc erratum4Inst u v ↦ p.2.2.color) hm
        dsimp only [e4In] at hc; rw [CAArc.color_itemArc, CAArc.color_itemArc] at hc
        exact hxa (Fin.castSucc_injective _ hc.symm)
      · have h01 := congrArg (fun p : Σ u v, CAArc erratum4Inst u v ↦ p.1.1) hm
        exact Nat.zero_ne_one h01
  simp only [erratum4Flow, Pi.add_apply, heval]
  rcases fin_e4Q_cases a with rfl | rfl | rfl <;>
    simp only [e4Q_ne01, e4Q_ne02, e4Q_ne12, e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm,
      ↓reduceIte] <;> norm_num

private theorem erratum4Flow_eval_out (b : Fin erratum4Inst.Q) :
    erratum4Flow (e4Out b) = if b = 0 then 1 else if b = 1 then 2 else 2 := by
  have heval : ∀ x y : Fin erratum4Inst.Q,
      TauCeti.walkAssignment (e4Walk x y) (1 : ℝ) (e4Out b) = if y = b then 1 else 0 := fun x y ↦ by
    by_cases hyb : y = b
    · subst hyb; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows (e4Walk x y)) (1 : ℝ)
        (by simp [e4Walk])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyb]
      refine TauCeti.walkAssignment_eq_zero_of_notMem (e4Walk x y) (1 : ℝ) fun hm ↦ ?_
      simp only [e4Walk, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
        List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · have h10 := congrArg (fun p : Σ u v, CAArc erratum4Inst u v ↦ p.1.1) hm
        exact Nat.one_ne_zero h10
      · have hc := congrArg (fun p : Σ u v, CAArc erratum4Inst u v ↦ p.2.2.color) hm
        dsimp only [e4Out] at hc; rw [CAArc.color_itemArc, CAArc.color_itemArc] at hc
        exact hyb (Fin.castSucc_injective _ hc.symm)
  simp only [erratum4Flow, Pi.add_apply, heval]
  rcases fin_e4Q_cases b with rfl | rfl | rfl <;>
    simp only [e4Q_ne01, e4Q_ne02, e4Q_ne12, e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm,
      ↓reduceIte] <;> norm_num

/-- Both arcs of `erratum4WalkP` carry flow `2 > 0` (so the bottleneck is `ď = 2`), and the walk
is unblocked under `erratum4Flow`. -/
theorem erratum4WalkP_unblocked :
    (∀ a ∈ erratum4WalkP.arrows, erratum4Flow a.2.2 = 2) ∧
    erratum4WalkP.arrows.IsChain (ArrowPairUnblocked erratum4Inst erratum4Flow) := by
  have harr : erratum4WalkP.arrows =
      [⟨0, 1, e4In 0⟩, ⟨1, caSink erratum4Inst, e4Out 1⟩] := by simp [erratum4WalkP, e4Walk]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [harr, List.mem_cons, List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rw [erratum4Flow_eval_in]; simp only [↓reduceIte]
    · rw [erratum4Flow_eval_out]; simp only [e4Q_ne01.symm, ↓reduceIte]
  · rw [harr, List.isChain_cons_cons]
    refine ⟨(arrowPairUnblocked_def _ _ _ _).2 ⟨rfl, ?_⟩, List.isChain_singleton _⟩
    rw [isBlockedArc_def]; push Not
    refine ⟨by dsimp only [e4In, e4Out]; rw [CAArc.color_itemArc, CAArc.color_itemArc]; exact
      fun h ↦ e4Q_ne01 (Fin.castSucc_injective _ h), fun q _ _ htight ↦ ?_⟩
    dsimp only at htight; rw [erratum4Flow_inColor q, erratum4Flow_outOther q] at htight
    rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
      simp only [e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm, ↓reduceIte] at htight <;>
      norm_num at htight

private theorem walkAssignment_e4WalkP_inColor (d : ℝ) (q : Fin erratum4Inst.Q) :
    caInColorSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP d) 1 q.castSucc =
      if q = 0 then d else 0 := by
  have hmul : caInColorSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP d) 1 q.castSucc =
      d * caInColorSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP 1) 1 q.castSucc := by
    simp_rw [caInColorSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs; · simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; ring
      · ring
  rw [hmul, erratum4WalkP, e4Walk_inColorSum]
  rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
    simp only [e4Q_ne01, e4Q_ne02, e4Q_ne01.symm, e4Q_ne02.symm, ↓reduceIte, mul_one, mul_zero]

private theorem walkAssignment_e4WalkP_outOther (d : ℝ) (q : Fin erratum4Inst.Q) :
    caOutOtherSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP d) 1 q.castSucc =
      if q = 1 then 0 else d := by
  have hmul : caOutOtherSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP d) 1 q.castSucc =
      d * caOutOtherSum erratum4Inst (TauCeti.walkAssignment erratum4WalkP 1) 1 q.castSucc := by
    simp_rw [caOutOtherSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      split_ifs; · simp only [TauCeti.walkAssignment_apply, nsmul_eq_mul]; ring
      · ring
  rw [hmul, erratum4WalkP, e4Walk_outOtherSum]
  rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
    simp only [ne_eq, e4Q_ne01, e4Q_ne12, e4Q_ne01.symm, e4Q_ne12.symm, not_false_eq_true,
      not_true_eq_false, ↓reduceIte, mul_one, mul_zero]

/-- Erratum 4a (`tex/pseudo.tex:175-180`): subtracting the uncapped bottleneck `ď = 2` along the
unblocked walk `erratum4WalkP` violates `\eqref{constr:caaf:color-alt}` at vertex `1`, color `2`
(`2 > 1`), leaving no valid `IsCAAFCore` solution for any `z'`. -/
theorem erratum_decompose_bottleneck_violates_colorAlt :
    let x' := erratum4Flow - TauCeti.walkAssignment erratum4WalkP 2
    caOutOtherSum erratum4Inst x' 1 (2 : Fin erratum4Inst.Q).castSucc <
      caInColorSum erratum4Inst x' 1 (2 : Fin erratum4Inst.Q).castSucc ∧
    ∀ z' : ℝ, ¬ IsCAAFCore erratum4Inst x' z' := by
  dsimp only
  have hin : caInColorSum erratum4Inst
      (erratum4Flow - TauCeti.walkAssignment erratum4WalkP 2) 1
      (2 : Fin erratum4Inst.Q).castSucc = 2 := by
    rw [caInColorSum_sub, erratum4Flow_inColor, walkAssignment_e4WalkP_inColor]
    simp only [e4Q_ne02.symm, e4Q_ne12.symm, ↓reduceIte, sub_zero]
  have hout : caOutOtherSum erratum4Inst
      (erratum4Flow - TauCeti.walkAssignment erratum4WalkP 2) 1
      (2 : Fin erratum4Inst.Q).castSucc = 1 := by
    rw [caOutOtherSum_sub, erratum4Flow_outOther, walkAssignment_e4WalkP_outOther]
    simp only [e4Q_ne02.symm, e4Q_ne12.symm, ↓reduceIte]; norm_num
  refine ⟨by linarith, fun z' hcore ↦ ?_⟩
  have hle := ((isCAAFCore_def _ _ _).1 hcore).2.2.2.2.2 1 (by decide) (by decide) 2; linarith

/-- Erratum 4b (`tex/pseudo.tex:179`): decrementing `z` once per arc inside the `For` loop
subtracts `|P| * d = 2 * d` instead of `d`, violating flow conservation at source `0` for every
`d > 0` (including both `d = 2` and the repaired step `d = 1`). -/
theorem erratum_decompose_loop_z_violates_flow {d : ℝ} (hd : 0 < d) :
    erratum4WalkP.arrows.length = 2 ∧
    ¬ IsCAAFCore erratum4Inst (erratum4Flow - TauCeti.walkAssignment erratum4WalkP d)
      (5 - (erratum4WalkP.arrows.length : ℝ) * d) := by
  have hlen : erratum4WalkP.arrows.length = 2 := by simp [erratum4WalkP, e4Walk]
  refine ⟨hlen, fun hcore ↦ ?_⟩
  have hsrc := ((isCAAFCore_def _ _ _).1 hcore).2.2.1
  have horig := ((isCAAFCore_def _ _ _).1
    ((isCAAFLPRelaxFeasible_def _ _ _).1 ((isCAAFFeasible_def _ _ _).1 erratum4Flow_feasible).1).1
    ).2.2.1
  rw [TauCeti.excessAt_sub, horig, TauCeti.excessAt_walkAssignment,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (ca_zero_ne_sink erratum4Inst)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlen] at hsrc
  norm_num at hsrc; linarith

/-- Repaired counterpart for Erratum 4: capping the decrement by the minimum positive color slack
(`w = 1`) and updating `z` once (`z' = 5 - 1 = 4`) preserves `IsCAAFCore`. -/
theorem erratum_decompose_repaired_step_feasible :
    IsCAAFCore erratum4Inst (erratum4Flow - TauCeti.walkAssignment erratum4WalkP 1) (5 - 1) := by
  rcases (isCAAFCore_def _ _ _).1 ((isCAAFLPRelaxFeasible_def _ _ _).1
    ((isCAAFFeasible_def _ _ _).1 erratum4Flow_feasible).1).1 with ⟨hnonneg, _, hsrc, hint, _, _⟩
  refine IsCAAFCore.of_interior ?_ (by norm_num) ?_ ?_ ?_
  · intro i j e; change 0 ≤ erratum4Flow e - TauCeti.walkAssignment erratum4WalkP 1 e
    by_cases hm : ⟨i, j, e⟩ ∈ erratum4WalkP.arrows
    · rw [TauCeti.walkAssignment_eq_of_mem (caWalk_nodup_arrows erratum4WalkP) 1 hm]
      have h2 := erratum4WalkP_unblocked.1 ⟨i, j, e⟩ hm; dsimp only at h2; linarith
    · rw [TauCeti.walkAssignment_eq_zero_of_notMem erratum4WalkP 1 hm, sub_zero]
      exact hnonneg i j e
  · rw [TauCeti.excessAt_sub, hsrc, TauCeti.excessAt_walkAssignment,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ca_zero_ne_sink erratum4Inst)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  · intro j hj0 hjL
    have hne0 : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
    have hneL : j ≠ caSink erratum4Inst := fun h ↦ hjL (by rw [h]; simp)
    rw [TauCeti.excessAt_sub, hint j hj0 hjL, TauCeti.excessAt_walkAssignment,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hneL),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]; ring
  · intro j hj0 hjL q
    have hj1 : j = (1 : CAVertex erratum4Inst) := Fin.ext (by
      change j.1 = 1; have hL : erratum4Inst.L = 2 := rfl; omega)
    subst hj1
    rw [caInColorSum_sub, caOutOtherSum_sub, erratum4Flow_inColor q, erratum4Flow_outOther q,
      walkAssignment_e4WalkP_inColor 1 q, walkAssignment_e4WalkP_outOther 1 q]
    rcases fin_e4Q_cases q with rfl | rfl | rfl <;>
      simp only [e4Q_ne01, e4Q_ne01.symm, e4Q_ne02.symm, e4Q_ne12.symm, ↓reduceIte] <;> norm_num

/-! ## Erratum 5: Normal patterns over `I` instead of `I'` -/

/-- Literal normal-pattern vertex set from `tex/pseudo.tex:304`, formed by subset sums over item
types `I` (at most one copy per type) together with the sink `L`. -/
def literalNormalPointsI (I : CBPPInstance) : Finset (CAVertex I) :=
  insert (caSink I) (Finset.univ.filter fun v ↦
    ∃ S : Finset (Fin I.m), (∑ u ∈ S, I.len u) = v.1)

theorem literalNormalPointsI_def (I : CBPPInstance) :
    literalNormalPointsI I = insert (caSink I) (Finset.univ.filter fun v ↦
      ∃ S : Finset (Fin I.m), (∑ u ∈ S, I.len u) = v.1) := by rfl

/-- Repaired normal-pattern vertex set over the expanded copy set `I'` (up to `d_u` copies of
each type `u`) together with the sink `L`. -/
def repairedNormalPointsI' (I : CBPPInstance) : Finset (CAVertex I) :=
  insert (caSink I) (Finset.univ.filter fun v ↦
    ∃ S : Finset I.CopyItem, I.binLength S = v.1)

theorem repairedNormalPointsI'_def (I : CBPPInstance) :
    repairedNormalPointsI' I = insert (caSink I) (Finset.univ.filter fun v ↦
      ∃ S : Finset I.CopyItem, I.binLength S = v.1) := by rfl

/-- An `AF_ca` flow `x` is supported on vertex subset `V` if every positive-flow arc has both
endpoints in `V`. -/
def IsSupportedOnVertices (I : CBPPInstance) (V : Finset (CAVertex I))
    (x : TauCeti.Assignment (CAArc I) ℝ) : Prop :=
  ∀ i j (e : CAArc I i j), x e ≠ 0 → i ∈ V ∧ j ∈ V

theorem isSupportedOnVertices_def (I : CBPPInstance) (V : Finset (CAVertex I))
    (x : TauCeti.Assignment (CAArc I) ℝ) :
    IsSupportedOnVertices I V x ↔ ∀ i j (e : CAArc I i j), x e ≠ 0 → i ∈ V ∧ j ∈ V := by rfl

/-- Concrete valid CBPP instance for Erratum 5: `L = 6`, `Q = 2`, `m = 2`, item 0 has
`(len = 2, demand = 2, color = 0)` and item 1 has `(len = 1, demand = 1, color = 1)`. -/
@[expose]
def erratum5Inst : CBPPInstance where
  L := 6
  L_pos := by decide
  Q := 2
  Q_ge_two := by decide
  m := 2
  len := ![2, 1]
  len_pos := by intro u; fin_cases u <;> decide
  demand := ![2, 1]
  demand_pos := by intro u; fin_cases u <;> decide
  color := ![0, 1]
  unique_len_color := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem erratum5Inst_L : erratum5Inst.L = 6 := rfl
theorem erratum5Inst_Q : erratum5Inst.Q = 2 := rfl
theorem erratum5Inst_m : erratum5Inst.m = 2 := rfl

private def e5c00 : erratum5Inst.CopyItem := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private def e5c01 : erratum5Inst.CopyItem := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
private def e5c10 : erratum5Inst.CopyItem := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

private theorem e5_copy_cases (x : erratum5Inst.CopyItem) :
    x = e5c00 ∨ x = e5c01 ∨ x = e5c10 := by
  rcases x with ⟨⟨u, hu⟩, ⟨k, hk⟩⟩; have hu2 : u < 2 := hu
  interval_cases u
  · have hk2 : k < 2 := hk; interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have hk1 : k < 1 := hk; interval_cases k; exact Or.inr (Or.inr rfl)

/-- Non-vacuity witness for Erratum 5: `erratum5Inst` admits a valid 1-bin CBPP solution
`[item0_copy0, item1_copy0, item0_copy1]` of total length `5 ≤ 6`. -/
theorem erratum5_one_bin_exists :
    ∃ sol : CBPPPartitionSolution erratum5Inst, sol.numBins = 1 := by
  let pat : CBPPPatternSolution erratum5Inst := {
    patterns := [[e5c00, e5c10, e5c01]]
    valid := by
      intro P hP; simp only [List.mem_singleton] at hP; subst hP
      rw [CBPPInstance.isPackingPattern_def]; refine ⟨by decide, ?_, ?_⟩
      · simp [CBPPInstance.copyLen_def, e5c00, e5c01, e5c10, erratum5Inst]
      · rw [CBPPInstance.isColorAlternating_cons_cons, CBPPInstance.isColorAlternating_cons_cons]
        exact ⟨by simp [e5c00, e5c10, erratum5Inst], by simp [e5c10, e5c01, erratum5Inst],
          CBPPInstance.isColorAlternating_singleton _ _⟩
    covers_once := fun x ↦ by rcases e5_copy_cases x with rfl | rfl | rfl <;> decide
    nonempty_patterns := fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; simp
  }
  obtain ⟨sol, hbins⟩ := CBPPInstance.CBPPPatternSolution.exists_partitionSolution pat
  exact ⟨sol, hbins⟩

private theorem literalNormalPointsI_erratum5_cases {v : CAVertex erratum5Inst}
    (hv : v ∈ literalNormalPointsI erratum5Inst) : v.1 ≤ 3 ∨ v.1 = 6 := by
  rw [literalNormalPointsI_def, Finset.mem_insert, Finset.mem_filter] at hv
  rcases hv with rfl | ⟨_, S, hS⟩
  · exact Or.inr (caSink_val erratum5Inst)
  · left
    have hle : ∑ u ∈ S, erratum5Inst.len u ≤ ∑ u : Fin erratum5Inst.m, erratum5Inst.len u :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have htot : (∑ u : Fin erratum5Inst.m, erratum5Inst.len u) = 3 := by decide
    omega

private theorem ca_potential_sum {I : CBPPInstance} (x : TauCeti.Assignment (CAArc I) ℝ)
    (f : CAVertex I → ℝ) :
    (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, (f j - f i) * x e) =
      ∑ v : CAVertex I, f v * TauCeti.excessAt x v := by
  have h1 : (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, (f j - f i) * x e) =
      (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, f j * x e) -
      (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, f i * x e) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hin : (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, f j * x e) =
      ∑ j : CAVertex I, f j * caInSum I x j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [caInSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hout : (∑ i : CAVertex I, ∑ j : CAVertex I, ∑ e : CAArc I i j, f i * x e) =
      ∑ i : CAVertex I, f i * caOutSum I x i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [caOutSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, hin, hout, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [ca_excessAt_eq]; ring

/-- Erratum 5a (`tex/pseudo.tex:304`): restricting `AF_ca` to the literal normal points over `I`
forces every LP-relaxation feasible flow to satisfy `3 * z ≥ 5` (hence `z ≥ 5/3 > 1`). -/
theorem erratum_normalPatterns_I_lp_lb {x : TauCeti.Assignment (CAArc erratum5Inst) ℝ} {z : ℝ}
    (hfeas : IsCAAFLPRelaxFeasible erratum5Inst x z)
    (hsupp : IsSupportedOnVertices erratum5Inst (literalNormalPointsI erratum5Inst) x) :
    5 ≤ 3 * z := by
  rcases (isCAAFLPRelaxFeasible_def _ _ _).1 hfeas with ⟨hcore, hdem⟩
  rcases (isCAAFCore_def _ _ _).1 hcore with ⟨hnonneg, _, _, hint, hsink, _⟩
  let f : CAVertex erratum5Inst → ℝ := fun v ↦ (min v.1 3 : ℕ)
  have hrhs : (∑ v : CAVertex erratum5Inst, f v * TauCeti.excessAt x v) = 3 * z := by
    rw [Finset.sum_eq_single_of_mem (caSink erratum5Inst) (Finset.mem_univ _)]
    · have hf_sink : f (caSink erratum5Inst) = 3 := by
        dsimp only [f]; rw [caSink_val, erratum5Inst_L]; norm_num
      rw [hsink, hf_sink]
    · intro v _ hne; by_cases hv0 : v.1 = 0
      · rw [show f v = 0 by simp [f, hv0], zero_mul]
      · rw [hint v hv0 fun hL ↦ hne (Fin.ext (hL.trans (caSink_val _).symm)), mul_zero]
  have hpw : ∀ (i j : CAVertex erratum5Inst) (e : CAArc erratum5Inst i j),
      (∑ u : Fin erratum5Inst.m,
        if j.1 - i.1 = erratum5Inst.len u ∧ e.color = (erratum5Inst.color u).castSucc then
          (erratum5Inst.len u : ℝ) * x e else 0) ≤ (f j - f i) * x e := fun i j e ↦ by
    have hxe : 0 ≤ x e := hnonneg i j e
    by_cases hzero : x e = 0
    · simp only [hzero, mul_zero, ite_self, Finset.sum_const_zero, le_rfl]
    · obtain ⟨hiV, hjV⟩ := (isSupportedOnVertices_def _ _ _).1 hsupp i j e hzero
      cases e with
      | lossArc hpos hlt =>
        have hsum0 : (∑ u : Fin erratum5Inst.m,
            if (⟨erratum5Inst.L, Nat.lt_succ_self erratum5Inst.L⟩ : CAVertex erratum5Inst).1 - i.1 =
                erratum5Inst.len u ∧
              (CAArc.lossArc i hpos hlt).color = (erratum5Inst.color u).castSucc then
              (erratum5Inst.len u : ℝ) * x (CAArc.lossArc i hpos hlt) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            rw [CAArc.color_lossArc]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm (Fin.castSucc_ne_last _)
        rw [hsum0]
        refine mul_nonneg (sub_nonneg.2 ?_) hxe
        dsimp only [f]; exact_mod_cast min_le_min_right 3 (le_of_lt hlt)
      | itemArc _ q hlt hex =>
        obtain ⟨u₀, hu₀_len, hu₀_col⟩ := hex
        have hu₀_le2 : erratum5Inst.len u₀ ≤ 2 := by fin_cases u₀ <;> decide
        have hj3 : j.1 ≤ 3 := by
          rcases literalNormalPointsI_erratum5_cases hjV with hj3 | hj6
          · exact hj3
          · rcases literalNormalPointsI_erratum5_cases hiV with hi3 | hi6 <;> omega
        have hdiff : f j - f i = (erratum5Inst.len u₀ : ℝ) := by
          dsimp only [f]
          rw [Nat.min_eq_left hj3, Nat.min_eq_left (le_trans (le_of_lt hlt) hj3),
            ← Nat.cast_sub (le_of_lt hlt), ← hu₀_len]
        rw [hdiff, Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
        · simp [hu₀_len, hu₀_col]
        · intro u _ hne; refine ite_eq_right_iff.mpr fun ⟨hl, hc⟩ ↦ False.elim (hne ?_)
          rw [CAArc.color_itemArc] at hc
          exact erratum5Inst.unique_len_color
            (Prod.ext (hl.symm.trans hu₀_len.symm)
              ((Fin.castSucc_injective _ hc).symm.trans hu₀_col.symm))
  have hsum_le : (∑ u : Fin erratum5Inst.m,
      (erratum5Inst.len u : ℝ) * caDemandSum erratum5Inst x u) ≤ 3 * z := by
    rw [← hrhs, ← ca_potential_sum x f]
    have hswap : (∑ u : Fin erratum5Inst.m,
        (erratum5Inst.len u : ℝ) * caDemandSum erratum5Inst x u) =
        ∑ i : CAVertex erratum5Inst, ∑ j : CAVertex erratum5Inst, ∑ e : CAArc erratum5Inst i j,
          ∑ u : Fin erratum5Inst.m,
            if j.1 - i.1 = erratum5Inst.len u ∧ e.color = (erratum5Inst.color u).castSucc then
              (erratum5Inst.len u : ℝ) * x e else 0 := by
      simp_rw [caDemandSum_def, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    rw [hswap]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun e _ ↦ hpw i j e
  have h5 : (∑ u : Fin erratum5Inst.m,
      (erratum5Inst.len u : ℝ) * caDemandSum erratum5Inst x u) = 5 := by
    simp_rw [hdem]
    change (∑ u : Fin 2, (erratum5Inst.len u : ℝ) * (erratum5Inst.demand u : ℝ)) = 5
    rw [Fin.sum_univ_two]
    have hl0 : erratum5Inst.len ⟨0, by decide⟩ = 2 := rfl
    have hl1 : erratum5Inst.len ⟨1, by decide⟩ = 1 := rfl
    have hd0 : erratum5Inst.demand ⟨0, by decide⟩ = 2 := rfl
    have hd1 : erratum5Inst.demand ⟨1, by decide⟩ = 1 := rfl
    change (erratum5Inst.len ⟨0, by decide⟩ : ℝ) * (erratum5Inst.demand ⟨0, by decide⟩ : ℝ) +
        (erratum5Inst.len ⟨1, by decide⟩ : ℝ) * (erratum5Inst.demand ⟨1, by decide⟩ : ℝ) = 5
    rw [hl0, hl1, hd0, hd1]; norm_num
  linarith

/-- Erratum 5b (`tex/pseudo.tex:304`): every integer feasible `AF_ca` solution supported on the
literal normal points over `I` requires at least `2` bins (losing the true 1-bin optimum). -/
theorem erratum_normalPatterns_I_milp_ge_two {x : TauCeti.Assignment (CAArc erratum5Inst) ℝ}
    {zn : ℕ} (hfeas : IsCAAFFeasible erratum5Inst x (zn : ℝ))
    (hsupp : IsSupportedOnVertices erratum5Inst (literalNormalPointsI erratum5Inst) x) :
    2 ≤ zn := by
  have hlb := erratum_normalPatterns_I_lp_lb ((isCAAFFeasible_def _ _ _).1 hfeas).1 hsupp
  have hnat : 5 ≤ 3 * zn := by exact_mod_cast hlb
  omega

/-- Repaired counterpart for Erratum 5: under normal patterns over the expanded copy set `I'`,
vertex `5` is included and `erratum5Inst` admits a 1-bin integer feasible `AF_ca` solution
supported strictly on `repairedNormalPointsI' erratum5Inst`. -/
theorem erratum_normalPatterns_I'_one_bin_feasible :
    (5 : CAVertex erratum5Inst) ∈ repairedNormalPointsI' erratum5Inst ∧
    ∃ x : TauCeti.Assignment (CAArc erratum5Inst) ℝ,
      IsCAAFFeasible erratum5Inst x 1 ∧
      IsSupportedOnVertices erratum5Inst (repairedNormalPointsI' erratum5Inst) x := by
  have hv5 : (5 : CAVertex erratum5Inst) ∈ repairedNormalPointsI' erratum5Inst := by
    rw [repairedNormalPointsI'_def, Finset.mem_insert, Finset.mem_filter]
    refine Or.inr ⟨Finset.mem_univ _, Finset.univ, ?_⟩; rw [CBPPInstance.binLength_def]
    have huniv : (Finset.univ : Finset erratum5Inst.CopyItem) = {e5c00, e5c01, e5c10} := by
      ext x; rcases e5_copy_cases x with rfl | rfl | rfl <;> simp
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [CBPPInstance.copyLen_def, e5c00, e5c01, e5c10, erratum5Inst]
  have hv0 : (0 : CAVertex erratum5Inst) ∈ repairedNormalPointsI' erratum5Inst := by
    rw [repairedNormalPointsI'_def, Finset.mem_insert, Finset.mem_filter]
    exact Or.inr ⟨Finset.mem_univ _, ∅, by simp [CBPPInstance.binLength_def]⟩
  have hv2 : (2 : CAVertex erratum5Inst) ∈ repairedNormalPointsI' erratum5Inst := by
    rw [repairedNormalPointsI'_def, Finset.mem_insert, Finset.mem_filter]
    exact Or.inr ⟨Finset.mem_univ _, {e5c00}, by
      rw [CBPPInstance.binLength_def, Finset.sum_singleton]
      simp [CBPPInstance.copyLen_def, e5c00, erratum5Inst]⟩
  have hv3 : (3 : CAVertex erratum5Inst) ∈ repairedNormalPointsI' erratum5Inst := by
    rw [repairedNormalPointsI'_def, Finset.mem_insert, Finset.mem_filter]
    refine Or.inr ⟨Finset.mem_univ _, {e5c00, e5c10}, ?_⟩
    rw [CBPPInstance.binLength_def, Finset.sum_pair (by decide)]
    simp [CBPPInstance.copyLen_def, e5c00, e5c10, erratum5Inst]
  have hv6 : caSink erratum5Inst ∈ repairedNormalPointsI' erratum5Inst := by
    rw [repairedNormalPointsI'_def]; exact Finset.mem_insert_self _ _
  let a1 : CAArc erratum5Inst 0 2 :=
    CAArc.itemArc 0 2 0 (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩
  let a2 : CAArc erratum5Inst 2 3 :=
    CAArc.itemArc 2 3 1 (by decide) ⟨⟨1, by decide⟩, by decide, by decide⟩
  let a3 : CAArc erratum5Inst 3 5 :=
    CAArc.itemArc 3 5 0 (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩
  let a4 : CAArc erratum5Inst 5 (caSink erratum5Inst) :=
    (caSink_def erratum5Inst).symm ▸ CAArc.lossArc 5 (by decide) (by decide)
  let w : TauCeti.ArrowWalk (CAArc erratum5Inst) 0 (caSink erratum5Inst) :=
    ((((TauCeti.ArrowWalk.nil 0).cons a1).cons a2).cons a3).cons a4
  have hw_arrows : w.arrows =
      [⟨0, 2, a1⟩, ⟨2, 3, a2⟩, ⟨3, 5, a3⟩, ⟨5, caSink erratum5Inst, a4⟩] := by simp [w]
  have ha4_col : a4.color = Fin.last erratum5Inst.Q := by
    have h : ∀ (t : CAVertex erratum5Inst) (ht : t = ⟨erratum5Inst.L, Nat.lt_succ_self _⟩),
        (ht.symm ▸ CAArc.lossArc 5 (by decide) (by decide) :
          CAArc erratum5Inst 5 t).color = Fin.last erratum5Inst.Q := by
      rintro _ rfl; exact CAArc.color_lossArc _ _ _
    exact h (caSink erratum5Inst) (caSink_def erratum5Inst)
  have halt : IsColorAlternatingCAArcWalk erratum5Inst w := by
    rw [isColorAlternatingCAArcWalk_def, hw_arrows]
    simp only [List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton,
      and_true, a1, a2, a3, CAArc.color_itemArc, ha4_col]
    exact ⟨by decide, by decide, Fin.castSucc_ne_last _⟩
  refine ⟨hv5, TauCeti.walkAssignment w 1, ?_, ?_⟩
  · have hcore : IsCAAFCore erratum5Inst (TauCeti.walkAssignment w 1) 1 :=
      ca_isCAAFCore_walkAssignment_one halt
    have hdem : ∀ u : Fin erratum5Inst.m,
        caDemandSum erratum5Inst (TauCeti.walkAssignment w 1) u = (erratum5Inst.demand u : ℝ) := by
      intro u; dsimp only [w]
      rw [TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons, TauCeti.walkAssignment_cons,
        TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil,
        caDemandSum_add, caDemandSum_add, caDemandSum_add, caDemandSum_add, caDemandSum_zero,
        zero_add, caDemandSum_single_item, caDemandSum_single_item, caDemandSum_single_item,
        caDemandSum_single_item, ha4_col]
      have hc1 : a1.color = (0 : Fin erratum5Inst.Q).castSucc := CAArc.color_itemArc _ _ _ _ _
      have hc2 : a2.color = (1 : Fin erratum5Inst.Q).castSucc := CAArc.color_itemArc _ _ _ _ _
      have hc3 : a3.color = (0 : Fin erratum5Inst.Q).castSucc := CAArc.color_itemArc _ _ _ _ _
      have hne01 : (0 : Fin erratum5Inst.Q).castSucc ≠ (1 : Fin erratum5Inst.Q).castSucc :=
        fun h ↦ absurd (congrArg Fin.val (Fin.castSucc_injective _ h)) (by decide)
      have hne_l0 : Fin.last erratum5Inst.Q ≠ (0 : Fin erratum5Inst.Q).castSucc :=
        (Fin.castSucc_ne_last _).symm
      have hne_l1 : Fin.last erratum5Inst.Q ≠ (1 : Fin erratum5Inst.Q).castSucc :=
        (Fin.castSucc_ne_last _).symm
      have hd1 : (2 : CAVertex erratum5Inst).1 - (0 : CAVertex erratum5Inst).1 = 2 := rfl
      have hd2 : (3 : CAVertex erratum5Inst).1 - (2 : CAVertex erratum5Inst).1 = 1 := rfl
      have hd3 : (5 : CAVertex erratum5Inst).1 - (3 : CAVertex erratum5Inst).1 = 2 := rfl
      rw [hc1, hc2, hc3, hd1, hd2, hd3]; rcases u with ⟨u, hu⟩; have hu2 : u < 2 := hu
      interval_cases u
      · have hl : erratum5Inst.len ⟨0, hu⟩ = 2 := rfl
        have hc : erratum5Inst.color ⟨0, hu⟩ = 0 := rfl
        have hd : erratum5Inst.demand ⟨0, hu⟩ = 2 := rfl
        simp only [hl, hc, hd, hne01.symm, hne_l0, and_self, and_false, ↓reduceIte, add_zero]
        norm_num
      · have hl : erratum5Inst.len ⟨1, hu⟩ = 1 := rfl
        have hc : erratum5Inst.color ⟨1, hu⟩ = 1 := rfl
        have hd : erratum5Inst.demand ⟨1, hu⟩ = 1 := rfl
        simp only [hl, hc, hd, hne01, hne_l1, and_self, and_false, ↓reduceIte, add_zero, zero_add]
        norm_num
    have hint : IsCAIntegral erratum5Inst (TauCeti.walkAssignment w 1) 1 :=
      (isCAIntegral_def _ _ _).2 ⟨⟨1, by norm_num⟩, fun _ _ e ↦ walkAssignment_one_int w e⟩
    exact (isCAAFFeasible_def _ _ _).2 ⟨(isCAAFLPRelaxFeasible_def _ _ _).2 ⟨hcore, hdem⟩, hint⟩
  · rw [isSupportedOnVertices_def]; intro i j e hne
    have hmem : ⟨i, j, e⟩ ∈ w.arrows := by
      by_contra hnot; exact hne (TauCeti.walkAssignment_eq_zero_of_notMem w 1 hnot)
    rw [hw_arrows] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · cases h; exact ⟨hv0, hv2⟩
    · cases h; exact ⟨hv2, hv3⟩
    · cases h; exact ⟨hv3, hv5⟩
    · cases h; exact ⟨hv5, hv6⟩

end Papers.arxiv_2305_15291
