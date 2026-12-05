module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04090.Defs
public import Papers.arxiv_2301_04090.InapproxAbstract
public import Papers.arxiv_2301_04090.W1Hard
import Papers.arxiv_2301_04090.SpecialCases

/-!
# General-Network ILP, Connectedness, Greedy Framework, and Non-Vacuity Witnesses (Section 5.2)

This module formalizes Section 5.2 (`main.tex:647-747`) and provides concrete non-degenerate
joint-hypothesis witnesses for all main constructions:
- **ILP formulation** (`ilp_min`, `main.tex:651-665`): `ilpDelta`, `IsILPFeasible`, `IsILPOptimal`,
  `ilp_feasible_iff_nontrivialFixedPoint`, and `ilp_optimal_iff_nontrivialMinFixedPoint`.
- **Connectedness of nontrivial minimum fixed points** (`main.tex:709`):
  `nontrivialMinFixedPoint_induced_connected` under `∀ v, 1 ≤ S.threshold v`.
- **Greedy heuristic framework** (`main.tex:693-747`, Algorithms 3 & 4): `residualThreshold`,
  `totalResidual`, `IsPassivelyClosed`, `passiveClosure`, the **Proposition**
  (`fixedPoint_iff_totalResidual_eq_zero`, `main.tex:702-704`), the residual update recurrence
  (`totalResidual_step_eq`, `main.tex:699`), the three objective functions (`objGreedyFull`,
  `objGreedyNP`, `objGreedyThresh`), and correctness of `greedySeeded` / `greedyNM1FPE`.
- **Joint-hypothesis non-vacuity witnesses**: explicit finite non-degenerate instances verifying
  joint satisfiability of the hypotheses across all main theorems.
-/

public section

namespace Papers.arxiv_2301_04090

/-! ### Section 5.2: Integer Linear Programming Formulation (`ilp_min`, `main.tex:651-665`) -/

section ILP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Constant `Δ = max_deg(G) + 2` in ILP constraint (5d) (`main.tex:650`). -/
@[expose]
def ilpDelta (S : ThreshSyDS V) [DecidableRel S.graph.Adj] : ℕ :=
  (Finset.univ.sup fun v => S.graph.degree v) + 2

/-- Closed-neighborhood cardinality is strictly below `ilpDelta S`. -/
theorem card_closedNbhd_lt_ilpDelta (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (v : V) :
    (S.closedNbhd v).card < ilpDelta S := by
  have hcard : (S.closedNbhd v).card = S.graph.degree v + 1 := ThreshSyDS.card_closedNbhd S v
  have hsup : S.graph.degree v ≤ Finset.univ.sup fun u => S.graph.degree u :=
    Finset.le_sup (f := fun u => S.graph.degree u) (Finset.mem_univ v)
  unfold ilpDelta
  omega

/-- Objective function `∑_{v ∈ V} x_v` of ILP (5a) (`main.tex:654`). -/
@[expose]
def ilpObjective (x : V → ℕ) : ℕ :=
  ∑ v : V, x v

/-- Feasibility predicate for ILP (5b)–(5e) (`ilp_min`, `main.tex:655-658`). -/
@[expose]
def IsILPFeasible (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (x : V → ℕ) : Prop :=
  (∀ v, S.threshold v * x v ≤ ∑ u ∈ S.closedNbhd v, x u) ∧
  (1 ≤ ∑ v : V, x v) ∧
  (∀ v, ∑ u ∈ S.closedNbhd v, x u + 1 ≤ ilpDelta S * x v + S.threshold v) ∧
  (∀ v, x v = 0 ∨ x v = 1)

/-- Optimality predicate for ILP (5a)–(5e) (`main.tex:651-660`). -/
@[expose]
def IsILPOptimal (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (x : V → ℕ) : Prop :=
  IsILPFeasible S x ∧ ∀ y, IsILPFeasible S y → ilpObjective x ≤ ilpObjective y

/-- Binary indicator `0/1` encoding of a Boolean configuration `C`. -/
@[expose]
def ilpOfConfig (C : V → Bool) : V → ℕ :=
  fun v => if C v = true then 1 else 0

/-- Boolean configuration decoded from a `0/1` vector `x`. -/
@[expose]
def configOfILP (x : V → ℕ) : V → Bool :=
  fun v => decide (x v = 1)

private theorem sum_closedNbhd_eq_activeCount (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    {x : V → ℕ} (hbin : ∀ v, x v = 0 ∨ x v = 1) (v : V) :
    ∑ u ∈ S.closedNbhd v, x u = S.activeCount (configOfILP x) v := by
  rw [ThreshSyDS.activeCount_eq_card_filter]
  unfold configOfILP
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases hbin u with h0 | h1
  · simp [h0]
  · simp [h1]

omit [DecidableEq V] in
private theorem ilpObjective_eq_hammingWeight {x : V → ℕ} (hbin : ∀ v, x v = 0 ∨ x v = 1) :
    ilpObjective x = hammingWeight (configOfILP x) := by
  rw [hammingWeight_eq_card_filter]
  unfold ilpObjective configOfILP
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases hbin v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **ILP Feasibility Equivalence (`main.tex:662-665`)**: a vector `x : V → ℕ` is feasible for
ILP (5b)–(5e) iff `x` is binary (`{0, 1}`) and `configOfILP x` is a nontrivial fixed point of
`S`. -/
theorem ilp_feasible_iff_nontrivialFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (x : V → ℕ) :
    IsILPFeasible S x ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧ S.IsNontrivialFixedPoint (configOfILP x) := by
  constructor
  · rintro ⟨hc2, hc3, hc4, hbin⟩
    refine ⟨hbin, ?_, ?_⟩
    · rw [ThreshSyDS.isFixedPoint_iff]
      intro v
      have hsum := sum_closedNbhd_eq_activeCount S hbin v
      rcases hbin v with h0 | h1
      · have hlt := hc4 v
        rw [h0, mul_zero, zero_add, hsum] at hlt
        simp only [configOfILP, h0, zero_ne_one, decide_false, Bool.false_eq_true, false_iff,
          not_le]
        omega
      · have hge := hc2 v
        rw [h1, mul_one, hsum] at hge
        simp [configOfILP, h1, hge]
    · rw [isNontrivial_iff_one_le, ← ilpObjective_eq_hammingWeight hbin]
      exact hc3
  · rintro ⟨hbin, hfp, hnt⟩
    have hfp' := (ThreshSyDS.isFixedPoint_iff S (configOfILP x)).1 hfp
    refine ⟨?_, ?_, ?_, hbin⟩
    · intro v
      rw [sum_closedNbhd_eq_activeCount S hbin v]
      rcases hbin v with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        exact (hfp' v).1 (by simp [configOfILP, h1])
    · rw [show ∑ v : V, x v = ilpObjective x from rfl, ilpObjective_eq_hammingWeight hbin]
      exact hnt
    · intro v
      rw [sum_closedNbhd_eq_activeCount S hbin v]
      rcases hbin v with h0 | h1
      · rw [h0, mul_zero, zero_add]
        have hnot : ¬S.threshold v ≤ S.activeCount (configOfILP x) v := by
          intro hle
          have := (hfp' v).2 hle
          simp [configOfILP, h0] at this
        omega
      · rw [h1, mul_one]
        have h1' : S.activeCount (configOfILP x) v ≤ (S.closedNbhd v).card :=
          Finset.card_filter_le _ _
        have h2' := card_closedNbhd_lt_ilpDelta S v
        omega

/-- **ILP Optimality Equivalence (`main.tex:651-665`)**: a vector `x : V → ℕ` is an optimal
solution to ILP (5a)–(5e) iff `x` is binary and `configOfILP x` is a nontrivial minimum fixed point
of `S`. -/
theorem ilp_optimal_iff_nontrivialMinFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (x : V → ℕ) :
    IsILPOptimal S x ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧ S.IsNontrivialMinFixedPoint (configOfILP x) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨hbin, hnt⟩ := (ilp_feasible_iff_nontrivialFixedPoint S x).1 hfeas
    refine ⟨hbin, hnt, fun C hC => ?_⟩
    have hy_bin : ∀ v, ilpOfConfig C v = 0 ∨ ilpOfConfig C v = 1 := fun v => by
      dsimp only [ilpOfConfig]; split_ifs <;> simp
    have hy_cfg : configOfILP (ilpOfConfig C) = C := by
      funext v; dsimp only [configOfILP, ilpOfConfig]
      rcases Bool.eq_false_or_eq_true (C v) with h | h <;> simp [h]
    have hy_feas : IsILPFeasible S (ilpOfConfig C) :=
      (ilp_feasible_iff_nontrivialFixedPoint S (ilpOfConfig C)).2 ⟨hy_bin, hy_cfg.symm ▸ hC⟩
    have hle := hopt (ilpOfConfig C) hy_feas
    rw [ilpObjective_eq_hammingWeight hbin, ilpObjective_eq_hammingWeight hy_bin, hy_cfg] at hle
    exact hle
  · rintro ⟨hbin, hnt, hmin⟩
    refine ⟨(ilp_feasible_iff_nontrivialFixedPoint S x).2 ⟨hbin, hnt⟩, fun y hy => ?_⟩
    obtain ⟨hy_bin, hy_nt⟩ := (ilp_feasible_iff_nontrivialFixedPoint S y).1 hy
    rw [ilpObjective_eq_hammingWeight hbin, ilpObjective_eq_hammingWeight hy_bin]
    exact hmin (configOfILP y) hy_nt

end ILP

/-! ### Connectedness of Nontrivial Minimum Fixed Points (`main.tex:709`) -/

section Connectedness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Connectedness Observation (`main.tex:709`)**: assuming no zero-threshold (constant-`1`)
vertices (`∀ v, 1 ≤ S.threshold v`), the subgraph induced by the state-`1` vertices of any
nontrivial minimum fixed point `C` is connected. -/
theorem nontrivialMinFixedPoint_induced_connected (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hpos : ∀ v, 1 ≤ S.threshold v) {C : V → Bool} (hmin : S.IsNontrivialMinFixedPoint C) :
    (S.graph.induce {v : V | C v = true}).Connected := by
  classical
  let G_C := S.graph.induce {v : V | C v = true}
  obtain ⟨v₀, hv₀⟩ := (isNontrivial_iff_exists C).1 hmin.1.2
  let C₁ : V → Bool := fun v =>
    if h : C v = true then decide (G_C.Reachable ⟨v₀, hv₀⟩ ⟨v, h⟩) else false
  have hC₁_le : C₁ ≤ C := by
    intro v
    dsimp only [C₁]
    split_ifs with h
    · rw [h]; exact Bool.le_true _
    · exact Bool.false_le _
  have hC₁_fp : S.IsFixedPoint C₁ := by
    rw [ThreshSyDS.isFixedPoint_iff]
    intro u
    by_cases huC : C u = true
    · by_cases hreach : G_C.Reachable ⟨v₀, hv₀⟩ ⟨u, huC⟩
      · have hC₁u : C₁ u = true := by simp [C₁, huC, hreach]
        have hact_eq : S.activeCount C₁ u = S.activeCount C u := by
          rw [ThreshSyDS.activeCount_eq_card_filter, ThreshSyDS.activeCount_eq_card_filter]
          congr 1
          ext w
          simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd]
          constructor
          · exact fun ⟨hnb, hw⟩ => ⟨hnb, Bool.eq_true_of_true_le (hw ▸ hC₁_le w)⟩
          · rintro ⟨hnb, hwC⟩
            refine ⟨hnb, ?_⟩
            have hreach_w : G_C.Reachable ⟨v₀, hv₀⟩ ⟨w, hwC⟩ := by
              rcases hnb with rfl | hadj
              · exact hreach
              · exact hreach.trans (SimpleGraph.Adj.reachable hadj.symm)
            simp [C₁, hwC, hreach_w]
        rw [hC₁u, hact_eq]
        simp only [true_iff]
        exact ((ThreshSyDS.isFixedPoint_iff S C).1 hmin.1.1 u).1 huC
      · have hC₁u : C₁ u = false := by simp [C₁, huC, hreach]
        have hact_zero : S.activeCount C₁ u = 0 := by
          rw [ThreshSyDS.activeCount_eq_card_filter, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hw' := Finset.mem_filter.1 hw
          have hnb := (ThreshSyDS.mem_closedNbhd S).1 hw'.1
          have h2 := hw'.2
          dsimp only [C₁] at h2
          split_ifs at h2 with hwC
          have hreach_w : G_C.Reachable ⟨v₀, hv₀⟩ ⟨w, hwC⟩ := of_decide_eq_true h2
          rcases hnb with rfl | hadj
          · exact hreach hreach_w
          · exact hreach (hreach_w.trans (SimpleGraph.Adj.reachable hadj))
        rw [hC₁u, hact_zero]
        have := hpos u
        simp only [Bool.false_eq_true, false_iff, not_le]
        omega
    · have huF : C u = false := Bool.eq_false_iff.2 huC
      have hC₁u : C₁ u = false := by simp [C₁, huC]
      have hlt : S.activeCount C u < S.threshold u := by
        by_contra hge
        push Not at hge
        have := ((ThreshSyDS.isFixedPoint_iff S C).1 hmin.1.1 u).2 hge
        exact huC this
      have hmono : S.activeCount C₁ u ≤ S.activeCount C u :=
        ThreshSyDS.activeCount_mono S hC₁_le u
      rw [hC₁u]
      simp only [Bool.false_eq_true, false_iff, not_le]
      omega
  have hC₁_v₀ : C₁ v₀ = true := by
    simp [C₁, hv₀]
  have hC₁_nt : S.IsNontrivialFixedPoint C₁ :=
    ⟨hC₁_fp, (isNontrivial_iff_exists C₁).2 ⟨v₀, hC₁_v₀⟩⟩
  have hcard_le : hammingWeight C ≤ hammingWeight C₁ := hmin.2 C₁ hC₁_nt
  have hsub : (Finset.univ.filter fun v => C₁ v = true) ⊆
      (Finset.univ.filter fun v => C v = true) := fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact Bool.eq_true_of_true_le (hv ▸ hC₁_le v)
  have heq_set : (Finset.univ.filter fun v => C₁ v = true) =
      (Finset.univ.filter fun v => C v = true) :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hall_reach : ∀ w : {v : V // C v = true}, G_C.Reachable ⟨v₀, hv₀⟩ w := by
    intro ⟨w, hw⟩
    have hw_mem : w ∈ Finset.univ.filter (fun v => C₁ v = true) := by
      rw [heq_set]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩
    have hC₁w : C₁ w = true := (Finset.mem_filter.1 hw_mem).2
    simpa [C₁, hw] using hC₁w
  have : Nonempty {v : V // C v = true} := ⟨⟨v₀, hv₀⟩⟩
  exact ⟨fun a b => (hall_reach a).symm.trans (hall_reach b)⟩

end Connectedness

/-! ### Section 5.2: Greedy Heuristic Framework (`main.tex:667-747`, Algorithms 3–4) -/

section GreedyFramework

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Configuration activating exactly the vertices in `A : Finset V`. -/
@[expose]
def configOfFinset (A : Finset V) : V → Bool :=
  fun v => decide (v ∈ A)

/-- Active neighbor count of `configOfFinset A` at `v` equals `(A ∩ S.closedNbhd v).card`. -/
theorem activeCount_configOfFinset (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (A : Finset V) (v : V) :
    S.activeCount (configOfFinset A) v = (A ∩ S.closedNbhd v).card := by
  rw [ThreshSyDS.activeCount_eq_card_filter]
  unfold configOfFinset
  congr 1
  ext u
  simp [and_comm]

/-- Residual threshold `τ̃_v = max{0, τ_v - |A ∩ N(v)|}` of vertex `v` under active set `A`
(`main.tex:696`). -/
@[expose]
def residualThreshold (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℕ :=
  S.threshold v - (A ∩ S.closedNbhd v).card

/-- Total residual threshold `δ = ∑_{v ∈ A} τ̃_v` (`main.tex:696`). -/
@[expose]
def totalResidual (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : ℕ :=
  ∑ v ∈ A, residualThreshold S A v

/-- A set `A` is *passively closed* when no vertex outside `A` already has its threshold satisfied
by `A` (condition (ii) of `main.tex:693`). -/
@[expose]
def IsPassivelyClosed (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : Prop :=
  ∀ v ∉ A, (A ∩ S.closedNbhd v).card < S.threshold v

/-- **Proposition (`main.tex:702-704`)**: for any passively closed active set `A`, the fixed point
condition holds for `configOfFinset A` if and only if `totalResidual S A = 0`. -/
theorem fixedPoint_iff_totalResidual_eq_zero (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    {A : Finset V} (hclosed : IsPassivelyClosed S A) :
    S.IsFixedPoint (configOfFinset A) ↔ totalResidual S A = 0 := by
  rw [ThreshSyDS.isFixedPoint_iff]
  unfold totalResidual
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro hfp v hvA
    have hact := (hfp v).1 (by simp [configOfFinset, hvA])
    rw [activeCount_configOfFinset] at hact
    unfold residualThreshold
    omega
  · intro hzero v
    rw [activeCount_configOfFinset]
    by_cases hvA : v ∈ A
    · have h0 := hzero v hvA
      unfold residualThreshold at h0
      simp only [configOfFinset, hvA, decide_true, true_iff]
      omega
    · have hlt := hclosed v hvA
      simp only [configOfFinset, hvA, decide_false, Bool.false_eq_true, false_iff, not_le]
      exact hlt

/-- One synchronous passive-activation step: add all vertices whose threshold is already satisfied
by `A`. -/
@[expose]
def passiveStep (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter fun v => S.threshold v ≤ (A ∩ S.closedNbhd v).card

/-- Full passive closure `A ∪ A'` obtained by iterating `passiveStep` `|V|` times
(`main.tex:699, 719, 735`). -/
@[expose]
def passiveClosure (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : Finset V :=
  (passiveStep S)^[Fintype.card V] A

private theorem subset_passiveStep (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) :
    A ⊆ passiveStep S A := Finset.subset_union_left

private theorem passiveStep_mono (S : ThreshSyDS V) [DecidableRel S.graph.Adj] :
    Monotone (passiveStep S) := by
  intro A B hAB v hv
  simp only [passiveStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hA | hsat
  · exact Or.inl (hAB hA)
  · right
    exact hsat.trans (Finset.card_le_card (Finset.inter_subset_inter_right hAB))

/-- `A` is always a subset of `passiveClosure S A`. -/
theorem subset_passiveClosure (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) :
    A ⊆ passiveClosure S A := by
  unfold passiveClosure
  generalize Fintype.card V = k
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_passiveStep S _)

/-- `passiveClosure S A` is a fixed point of `passiveStep S`. -/
theorem passiveStep_passiveClosure (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) :
    passiveStep S (passiveClosure S A) = passiveClosure S A := by
  have hstep_le : ∀ k, (passiveStep S)^[k] A ⊆ (passiveStep S)^[k + 1] A := fun k => by
    rw [Function.iterate_succ_apply']
    exact subset_passiveStep S _
  have hfix : ∃ k ≤ Fintype.card V, (passiveStep S)^[k + 1] A = (passiveStep S)^[k] A := by
    by_contra hne
    push Not at hne
    have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ ((passiveStep S)^[k] A).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have hlt : ((passiveStep S)^[k] A).card < ((passiveStep S)^[k + 1] A).card :=
          Finset.card_lt_card ⟨hstep_le k, fun hsub =>
            hne k (by omega) (Finset.Subset.antisymm hsub (hstep_le k))⟩
        have := ih (by omega)
        omega
    have h1 := hcard (Fintype.card V + 1) le_rfl
    have h2 : ((passiveStep S)^[Fintype.card V + 1] A).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hfixed⟩ := hfix
  have hconst : ∀ m, (passiveStep S)^[k + m] A = (passiveStep S)^[k] A := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' (passiveStep S) k A, hfixed]
  unfold passiveClosure
  have hsplit : Fintype.card V = k + (Fintype.card V - k) := by omega
  rw [hsplit, ← Function.iterate_succ_apply' (passiveStep S) (k + (Fintype.card V - k)) A,
    show (k + (Fintype.card V - k)).succ = k + (Fintype.card V - k + 1) by omega,
    hconst (Fintype.card V - k + 1), hconst (Fintype.card V - k)]

/-- `passiveClosure S A` is always passively closed (`main.tex:699`). -/
theorem passiveClosure_isPassivelyClosed (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (A : Finset V) : IsPassivelyClosed S (passiveClosure S A) := by
  intro v hv
  by_contra hge
  push Not at hge
  have hmem : v ∈ passiveStep S (passiveClosure S A) :=
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hge⟩)
  rw [passiveStep_passiveClosure] at hmem
  exact hv hmem

/-- Every passively added vertex `w ∈ passiveClosure S B \ B` has residual threshold `0` in
`passiveClosure S B`. -/
theorem residualThreshold_passive_eq_zero (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (B : Finset V) {w : V} (hw : w ∈ passiveClosure S B) (hwB : w ∉ B) :
    residualThreshold S (passiveClosure S B) w = 0 := by
  have hiter : ∀ k, ∀ u ∈ (passiveStep S)^[k] B, u ∉ B →
      S.threshold u ≤ ((passiveStep S)^[k] B ∩ S.closedNbhd u).card := by
    intro k
    induction k with
    | zero => intro u hu hnot; exact absurd hu hnot
    | succ k ih =>
      intro u hu hnot
      rw [Function.iterate_succ_apply'] at hu
      simp only [passiveStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hsub : (passiveStep S)^[k] B ⊆ (passiveStep S)^[k + 1] B := by
        rw [Function.iterate_succ_apply']; exact subset_passiveStep S _
      rcases hu with hu_prev | hsat
      · exact (ih u hu_prev hnot).trans (Finset.card_le_card (Finset.inter_subset_inter_right hsub))
      · exact hsat.trans (Finset.card_le_card (Finset.inter_subset_inter_right hsub))
  have hsat := hiter (Fintype.card V) w hw hwB
  unfold residualThreshold passiveClosure
  omega

/-- Decrease `ε_v` in total residual threshold when adding vertex `v` and its passive closure `A'`
to `A` (`main.tex:699`). -/
@[expose]
def deltaDecrease (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℕ :=
  let A_next := passiveClosure S (insert v A)
  (∑ w ∈ A, (residualThreshold S A w - residualThreshold S A_next w)) +
    (residualThreshold S A v - residualThreshold S A_next v)

/-- **Residual threshold update recurrence (`main.tex:699`)**: for `v ∉ A`, letting
`A_next = passiveClosure S (insert v A)`, we have
`δ(A_next) = δ(A) + τ̃_v(A) - ε_v`. -/
theorem totalResidual_step_eq (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    {A : Finset V} {v : V} (hv : v ∉ A) :
    totalResidual S (passiveClosure S (insert v A)) =
      totalResidual S A + residualThreshold S A v - deltaDecrease S A v := by
  let A_next := passiveClosure S (insert v A)
  have hsub_ins : insert v A ⊆ A_next := subset_passiveClosure S (insert v A)
  have hsub_A : A ⊆ A_next := (Finset.subset_insert v A).trans hsub_ins
  have hres_mono : ∀ w, residualThreshold S A_next w ≤ residualThreshold S A w := fun w => by
    unfold residualThreshold
    have hcard : (A ∩ S.closedNbhd w).card ≤ (A_next ∩ S.closedNbhd w).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hsub_A)
    omega
  have hsplit : A_next = insert v A ∪ (A_next \ insert v A) :=
    (Finset.union_sdiff_of_subset hsub_ins).symm
  have hdisj : Disjoint (insert v A) (A_next \ insert v A) := Finset.disjoint_sdiff
  have hsum_next : totalResidual S A_next =
      (∑ w ∈ A, residualThreshold S A_next w) + residualThreshold S A_next v := by
    unfold totalResidual
    rw [show ∑ w ∈ A_next, residualThreshold S A_next w =
      ∑ w ∈ insert v A ∪ (A_next \ insert v A), residualThreshold S A_next w from by rw [← hsplit]]
    rw [Finset.sum_union hdisj, Finset.sum_insert hv]
    have hpass_zero : ∑ w ∈ A_next \ insert v A, residualThreshold S A_next w = 0 :=
      Finset.sum_eq_zero fun w hw =>
        residualThreshold_passive_eq_zero S (insert v A)
          (Finset.mem_sdiff.1 hw).1 (Finset.mem_sdiff.1 hw).2
    rw [hpass_zero, add_zero, add_comm]
  have hsum_A : (∑ w ∈ A, residualThreshold S A_next w) +
      (∑ w ∈ A, (residualThreshold S A w - residualThreshold S A_next w)) =
      ∑ w ∈ A, residualThreshold S A w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := hres_mono w
    omega
  have hv_le := hres_mono v
  change totalResidual S A_next = totalResidual S A + residualThreshold S A v - deltaDecrease S A v
  dsimp only [deltaDecrease]
  change totalResidual S A_next =
    (∑ w ∈ A, residualThreshold S A w) + residualThreshold S A v -
      ((∑ w ∈ A, (residualThreshold S A w - residualThreshold S A_next w)) +
        (residualThreshold S A v - residualThreshold S A_next v))
  omega

/-- Number `ρ_v` of unselected vertices passively activated after selecting `v` (`main.tex:709`). -/
@[expose]
def passiveCount (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℕ :=
  (passiveClosure S (insert v A) \ insert v A).card

/-- Objective `obj_1(v) = τ̃_v + ρ_v - ε_v` for **`GreedyFull`** (`main.tex:709`). -/
@[expose]
def objGreedyFull (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℤ :=
  (residualThreshold S A v : ℤ) + (passiveCount S A v : ℤ) - (deltaDecrease S A v : ℤ)

/-- Objective `obj_2(v) = τ̃_v - ε_v` for **`GreedyNP`** (`main.tex:709`). -/
@[expose]
def objGreedyNP (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℤ :=
  (residualThreshold S A v : ℤ) - (deltaDecrease S A v : ℤ)

/-- Objective `obj_3(v) = τ̃_v` for **`GreedyThresh`** (`main.tex:709`). -/
@[expose]
def objGreedyThresh (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) (v : V) : ℤ :=
  (residualThreshold S A v : ℤ)

/-- Unsatisfied vertices `D = {v ∈ A : τ̃_v ≠ 0}` (`main.tex:725`). -/
@[expose]
def unsatisfiedSet (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => residualThreshold S A v ≠ 0

/-- Candidate vertices `B`: unselected neighbors of unsatisfied vertices (`main.tex:709, 723`). -/
@[expose]
def candidateSet (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter fun u => u ∉ A ∧ ∃ v ∈ unsatisfiedSet S A, S.graph.Adj v u

/-- Whenever every vertex threshold is achievable (`τ_v ≤ deg(v) + 1`) and `totalResidual S A > 0`,
the candidate set `B` is nonempty. -/
theorem candidateSet_nonempty_of_totalResidual_pos (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hach : ∀ v, S.threshold v ≤ S.graph.degree v + 1) {A : Finset V}
    (hpos : 0 < totalResidual S A) :
    (candidateSet S A).Nonempty := by
  have hex : ∃ v ∈ A, residualThreshold S A v ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : totalResidual S A = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨v, hvA, hv_ne⟩ := hex
  have hv_unsat : v ∈ unsatisfiedSet S A := Finset.mem_filter.2 ⟨hvA, hv_ne⟩
  have hlt : (A ∩ S.closedNbhd v).card < S.threshold v := by
    unfold residualThreshold at hv_ne; omega
  have hnbhd_card : (S.closedNbhd v).card = S.graph.degree v + 1 := ThreshSyDS.card_closedNbhd S v
  have hstrict : (A ∩ S.closedNbhd v).card < (S.closedNbhd v).card := by
    have := hach v; omega
  have hdiff : (S.closedNbhd v \ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hsub : S.closedNbhd v ⊆ A ∩ S.closedNbhd v := Finset.subset_inter hemp Finset.Subset.rfl
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hdiff
  have hu_nbhd : u ∈ S.closedNbhd v := (Finset.mem_sdiff.1 hu).1
  have hu_notA : u ∉ A := (Finset.mem_sdiff.1 hu).2
  have huv : S.graph.Adj v u := by
    rcases (ThreshSyDS.mem_closedNbhd S).1 hu_nbhd with rfl | hadj
    · exact absurd hvA hu_notA
    · exact hadj.symm
  exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu_notA, v, hv_unsat, huv⟩⟩

/-- Fuel-bounded greedy loop implementing Algorithm 4 (`Greedy_Seeded_NM1FPE`, `alg:sub`,
`main.tex:711-747`): repeatedly selects a candidate `v* ∈ candidateSet S A` minimizing `obj A`
and updates `A ← passiveClosure S (insert v* A)` until `totalResidual S A = 0`. -/
noncomputable def greedySeededLoop (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (obj : Finset V → V → ℤ) : ℕ → Finset V → Finset V
  | 0, A => A
  | k + 1, A =>
    if totalResidual S A = 0 then
      A
    else if hb : (candidateSet S A).Nonempty then
      let v_star := Classical.choose (Finset.exists_min_image (candidateSet S A) (obj A) hb)
      greedySeededLoop S obj k (passiveClosure S (insert v_star A))
    else
      A

/-- Algorithm 4 (`Greedy_Seeded_NM1FPE`, `alg:sub`, `main.tex:711-747`): constructs a fixed point
seeded at vertex `u` using greedy objective `obj`. -/
noncomputable def greedySeeded (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (obj : Finset V → V → ℤ) (u : V) : V → Bool :=
  configOfFinset (greedySeededLoop S obj (Fintype.card V) (passiveClosure S {u}))

private theorem greedySeededLoop_spec (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hach : ∀ v, S.threshold v ≤ S.graph.degree v + 1) (obj : Finset V → V → ℤ) :
    ∀ (k : ℕ) (A : Finset V),
      IsPassivelyClosed S A → Fintype.card V - A.card ≤ k →
      A ⊆ greedySeededLoop S obj k A ∧
      IsPassivelyClosed S (greedySeededLoop S obj k A) ∧
      totalResidual S (greedySeededLoop S obj k A) = 0 := by
  intro k
  induction k with
  | zero =>
    intro A hclosed hfuel
    have hcard_eq : A.card = Fintype.card V := by
      have := Finset.card_le_univ A; omega
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A hcard_eq
    have hzero : totalResidual S A = 0 := by
      unfold totalResidual
      refine Finset.sum_eq_zero fun v _ => ?_
      unfold residualThreshold
      have hinter : A ∩ S.closedNbhd v = S.closedNbhd v := by rw [hA_univ, Finset.univ_inter]
      have hnbhd : (S.closedNbhd v).card = S.graph.degree v + 1 := ThreshSyDS.card_closedNbhd S v
      have := hach v
      rw [hinter, hnbhd]; omega
    exact ⟨Finset.Subset.rfl, hclosed, hzero⟩
  | succ k ih =>
    intro A hclosed hfuel
    unfold greedySeededLoop
    by_cases h0 : totalResidual S A = 0
    · have hEq :
          (if totalResidual S A = 0 then A
            else if hb : (candidateSet S A).Nonempty then
              let v_star :=
                Classical.choose (Finset.exists_min_image (candidateSet S A) (obj A) hb)
              greedySeededLoop S obj k (passiveClosure S (insert v_star A))
            else A) = A := by simp [h0]
      rw [hEq]
      exact ⟨Finset.Subset.rfl, hclosed, h0⟩
    · have hb : (candidateSet S A).Nonempty :=
        candidateSet_nonempty_of_totalResidual_pos S hach (Nat.pos_of_ne_zero h0)
      simp only [h0, hb, ↓reduceIte, ↓reduceDIte]
      set v_star := Classical.choose (Finset.exists_min_image (candidateSet S A) (obj A) hb)
      have hv_mem : v_star ∈ candidateSet S A :=
        (Classical.choose_spec (Finset.exists_min_image (candidateSet S A) (obj A) hb)).1
      have hv_notA : v_star ∉ A := (Finset.mem_filter.1 hv_mem).2.1
      let A_next := passiveClosure S (insert v_star A)
      have hsub_ins : insert v_star A ⊆ A_next := subset_passiveClosure S _
      have hsub_A : A ⊆ A_next := (Finset.subset_insert v_star A).trans hsub_ins
      have hcard_lt : A.card < A_next.card := by
        calc A.card < (insert v_star A).card := by
              rw [Finset.card_insert_of_notMem hv_notA]; omega
          _ ≤ A_next.card := Finset.card_le_card hsub_ins
      have hrec := ih A_next (passiveClosure_isPassivelyClosed S _) (by omega)
      exact ⟨hsub_A.trans hrec.1, hrec.2.1, hrec.2.2⟩

/-- **Correctness of Algorithm 4 (`Greedy_Seeded_NM1FPE`, `main.tex:707, 711-747`)**: if every
vertex threshold is achievable (`∀ v, τ_v ≤ deg(v) + 1`), then `greedySeeded S obj u` terminates
with a valid nontrivial fixed point of `S` in which `u` is in state `1`. -/
theorem greedySeeded_isNontrivialFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hach : ∀ v, S.threshold v ≤ S.graph.degree v + 1) (obj : Finset V → V → ℤ) (u : V) :
    S.IsNontrivialFixedPoint (greedySeeded S obj u) ∧ greedySeeded S obj u u = true := by
  have hspec := greedySeededLoop_spec S hach obj (Fintype.card V) (passiveClosure S {u})
    (passiveClosure_isPassivelyClosed S {u}) (by omega)
  have hu_mem : u ∈ greedySeededLoop S obj (Fintype.card V) (passiveClosure S {u}) :=
    hspec.1 (subset_passiveClosure S {u} (Finset.mem_singleton_self u))
  have hfp : S.IsFixedPoint (greedySeeded S obj u) :=
    (fixedPoint_iff_totalResidual_eq_zero S hspec.2.1).2 hspec.2.2
  have hu_true : greedySeeded S obj u u = true := by
    simp [greedySeeded, configOfFinset, hu_mem]
  exact ⟨⟨hfp, (isNontrivial_iff_exists _).2 ⟨u, hu_true⟩⟩, hu_true⟩

/-- Algorithm 3 (`NM1FPE`, `alg:main`, `main.tex:669-691`): runs `greedySeeded` from every vertex
`u ∈ V` and returns a seeded fixed point of minimum Hamming weight. -/
noncomputable def greedyNM1FPE (S : ThreshSyDS V) [DecidableRel S.graph.Adj] [Nonempty V]
    (obj : Finset V → V → ℤ) : V → Bool :=
  let u_star := Classical.choose
    (Finset.exists_min_image Finset.univ (fun u => hammingWeight (greedySeeded S obj u))
      Finset.univ_nonempty)
  greedySeeded S obj u_star

/-- **Correctness of Algorithm 3 (`NM1FPE`, `main.tex:669-691`)**: on any nonempty graph with
achievable thresholds, `greedyNM1FPE S obj` returns a valid nontrivial fixed point whose Hamming
weight is at most `H(greedySeeded S obj u)` for every seed `u`. -/
theorem greedyNM1FPE_spec (S : ThreshSyDS V) [DecidableRel S.graph.Adj] [Nonempty V]
    (hach : ∀ v, S.threshold v ≤ S.graph.degree v + 1) (obj : Finset V → V → ℤ) :
    S.IsNontrivialFixedPoint (greedyNM1FPE S obj) ∧
    ∀ u : V, hammingWeight (greedyNM1FPE S obj) ≤ hammingWeight (greedySeeded S obj u) := by
  unfold greedyNM1FPE
  set u_star := Classical.choose
    (Finset.exists_min_image Finset.univ (fun u => hammingWeight (greedySeeded S obj u))
      Finset.univ_nonempty)
  have hmin := (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun u => hammingWeight (greedySeeded S obj u))
      Finset.univ_nonempty)).2
  exact ⟨(greedySeeded_isNontrivialFixedPoint S hach obj u_star).1,
    fun u => hmin u (Finset.mem_univ u)⟩

end GreedyFramework

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Concrete 5-vertex connected graph: triangle `{0, 1, 2}` joined to path `2 - 3 - 4`. -/
@[expose]
def fiveVertexGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4)

/-- Concrete 5-vertex connected `(Bool, Thresh)`-SyDS with thresholds `(2, 2, 3, 1, 1)`. -/
@[expose]
def fiveVertexSyDS : ThreshSyDS (Fin 5) where
  graph := fiveVertexGraph
  threshold
    | 0 => 2
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | 4 => 1

/-- Decidability of adjacency in `fiveVertexSyDS`. -/
instance instDecidableRelFiveVertexSyDS : DecidableRel fiveVertexSyDS.graph.Adj := fun a b => by
  dsimp only [fiveVertexSyDS, fiveVertexGraph, SimpleGraph.fromRel]
  infer_instance

/-- Concrete 3-vertex directed acyclic path `0 → 1 → 2` with thresholds `(1, 2, 2)`. -/
@[expose]
def threeVertexDagSyDS : DirThreshSyDS (Fin 3) where
  digraph := { Adj := fun a b => a.1 + 1 = b.1 }
  threshold := fun a => if a = 0 then 1 else 2

/-- Decidability of arcs in `threeVertexDagSyDS`. -/
instance instDecidableRelThreeVertexDagSyDS : DecidableRel threeVertexDagSyDS.digraph.Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 + 1 = b.1))

/-- Concrete 4-vertex complete-graph SyDS `K_4` with thresholds `(2, 2, 3, 4)`. -/
@[expose]
def fourVertexCompleteSyDS : ThreshSyDS (Fin 4) where
  graph := ⊤
  threshold
    | 0 => 2
    | 1 => 2
    | 2 => 3
    | 3 => 4

/-- Decidability of adjacency in `fourVertexCompleteSyDS`. -/
instance instDecidableRelFourVertexCompleteSyDS :
    DecidableRel fourVertexCompleteSyDS.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b))

/-- **Joint witness (ILP, connectedness, greedy, FPT)**: on the 5-vertex connected SyDS
`fiveVertexSyDS`, all thresholds satisfy `1 ≤ τ_v ≤ deg(v) + 1`, the configuration activating
`{3, 4}` is a nontrivial minimum fixed point of weight `2`, its induced subgraph is connected, and
its `0/1` indicator is ILP-optimal. -/
theorem witness_fiveVertex_nontrivialMinFixedPoint :
    let C : Fin 5 → Bool := fun v => decide (v = 3 ∨ v = 4)
    (∀ v, 1 ≤ fiveVertexSyDS.threshold v) ∧
    fiveVertexSyDS.IsNontrivialMinFixedPoint C ∧
    hammingWeight C = 2 ∧
    (fiveVertexSyDS.graph.induce {v | C v = true}).Connected ∧
    IsILPOptimal fiveVertexSyDS (ilpOfConfig C) := by
  intro C
  have hpos : ∀ v, 1 ≤ fiveVertexSyDS.threshold v := by decide
  have hfp : fiveVertexSyDS.IsFixedPoint C := by
    rw [ThreshSyDS.isFixedPoint_iff]
    decide
  have hhw : hammingWeight C = 2 := by decide
  have hnt : fiveVertexSyDS.IsNontrivialFixedPoint C :=
    ⟨hfp, by rw [isNontrivial_iff_one_le, hhw]; omega⟩
  have hmin : fiveVertexSyDS.IsNontrivialMinFixedPoint C := by
    refine ⟨hnt, fun D hD => ?_⟩
    rw [hhw]
    by_contra hlt
    have hD1 : hammingWeight D = 1 := by
      have := (isNontrivial_iff_one_le D).1 hD.2; omega
    obtain ⟨v, hv⟩ := (isNontrivial_iff_exists D).1 hD.2
    have hDeq : D = fun u => decide (u = v) := by
      have hsub : ({v} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun u => D u = true) := by
        intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; simp [hv]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hD1.le)
      funext u
      have : u ∈ Finset.univ.filter (fun w => D w = true) ↔ u ∈ ({v} : Finset (Fin 5)) := by
        rw [← heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      cases hDu : D u with
      | true => simp [this.1 hDu]
      | false =>
        by_cases huv : u = v
        · exact absurd (this.2 huv) (by simp [hDu])
        · simp [huv]
    have hfp' := (ThreshSyDS.isFixedPoint_iff fiveVertexSyDS D).1 hD.1
    rw [hDeq] at hfp'
    fin_cases v
    · have := (hfp' 0).1 (by decide); revert this; decide
    · have := (hfp' 1).1 (by decide); revert this; decide
    · have := (hfp' 2).1 (by decide); revert this; decide
    · have := (hfp' 4).2 (by decide); revert this; decide
    · have := (hfp' 3).2 (by decide); revert this; decide
  have hconn := nontrivialMinFixedPoint_induced_connected fiveVertexSyDS hpos hmin
  have hilp : IsILPOptimal fiveVertexSyDS (ilpOfConfig C) := by
    rw [ilp_optimal_iff_nontrivialMinFixedPoint]
    refine ⟨fun v => by dsimp only [ilpOfConfig]; split_ifs <;> simp, ?_⟩
    have hcfg : configOfILP (ilpOfConfig C) = C := by
      funext v; dsimp only [configOfILP, ilpOfConfig]
      rcases Bool.eq_false_or_eq_true (C v) with h | h <;> simp [h]
    rwa [hcfg]
  exact ⟨hpos, hmin, hhw, hconn, hilp⟩

/-- **Joint witness (Theorem 4.1 abstract reduction)**: on `K_3` (`Fin 3`, connected, `3` edges,
minimum vertex cover size `2`) with `β = 8`, `inapproxGraph` is bipartite, `k = 2` yields a
nontrivial fixed point of weight `3 + 2 + 1 = 6 < 8`, while `k = 1` admits no vertex cover so
Claim 3.1.2 forces every nontrivial fixed point to have weight `≥ 8`. -/
theorem witness_inapprox_k3 :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧
    Nonempty {e // e ∈ G.edgeFinset} ∧
    (inapproxGraph G 8).IsBipartite ∧
    (∃ C, (inapproxSyDS G 8 2).IsNontrivialFixedPoint C ∧ hammingWeight C = 6) ∧
    (∀ C, (inapproxSyDS G 8 1).IsNontrivialFixedPoint C → 8 ≤ hammingWeight C) := by
  intro G
  have hconn : G.Connected :=
    ⟨fun a b => by
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl a
      · exact SimpleGraph.Adj.reachable hab⟩
  have hedge : Nonempty {e // e ∈ G.edgeFinset} :=
    ⟨⟨s((0 : Fin 3), (1 : Fin 3)), SimpleGraph.mem_edgeFinset.2 (by decide)⟩⟩
  have hbip : (inapproxGraph G 8).IsBipartite := inapproxGraph_isBipartite G 8
  have hcardE : G.edgeFinset.card = 3 := by decide
  have hvc2 : G.IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  obtain ⟨C, hCfp, hChw⟩ :=
    inapproxSyDS_has_small_fp_of_vc G 8 hvc2 (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2)
  rw [hcardE] at hChw
  have hnovc1 : ∀ S : Finset (Fin 3), G.IsVertexCover (S : Set (Fin 3)) → 1 < S.card := by
    intro S hS
    by_contra hle
    by_cases h0 : (0 : Fin 3) ∈ S
    · have h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := hS (by decide : G.Adj 1 2)
      rcases h12 with h1 | h2
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; simp at this; omega
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; simp at this; omega
    · have h1 : (1 : Fin 3) ∈ S := (hS (by decide : G.Adj 0 1)).resolve_left h0
      have h2 : (2 : Fin 3) ∈ S := (hS (by decide : G.Adj 0 2)).resolve_left h0
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; simp at this; omega
  exact ⟨hconn, hedge, hbip, ⟨C, hCfp, by simpa using hChw⟩,
    fun D hD => (claim_3_1_2 G 8 hconn hedge hnovc1 hD).2⟩

/-- **Joint witness (Theorem 4.2, Claim 3.2.1)**: on `K_3` with `k = 3`, `subdivSyDS K_3 3` is
bipartite and achieves the Claim 3.2.1 lower bound `3 * 4 / 2 = 6` with equality. -/
theorem witness_subdiv_k3 :
    let G : SimpleGraph (Fin 3) := ⊤
    (subdivGraph G).IsBipartite ∧
    (∃ C, (subdivSyDS G 3).IsNontrivialFixedPoint C ∧ hammingWeight C = 6) ∧
    (∀ C, (subdivSyDS G 3).IsNontrivialFixedPoint C → 6 ≤ hammingWeight C) := by
  intro G
  have hcl : G.IsNClique 3 Finset.univ := ⟨fun a _ b _ hab => hab, by decide⟩
  obtain ⟨C, hC, hW⟩ := subdivSyDS_has_fp_of_isNClique G (by omega : 1 ≤ 3) hcl
  exact ⟨subdivGraph_isBipartite G, ⟨C, hC, hW⟩,
    fun D hD => claim_3_2_1 G (by omega : 1 ≤ 3) hD⟩

/-- **Joint witness (Theorem 5.1, Cases 3 & 4)**: the non-degenerate 3-vertex DAG `0 → 1 → 2`
with thresholds `(1, 2, 2)` and the 4-vertex complete graph `K_4` with thresholds `(2, 2, 3, 4)`. -/
theorem witness_dag_and_complete :
    ((∃ rank : Fin 3 → ℕ, ∀ u v, threeVertexDagSyDS.digraph.Adj u v → rank u < rank v) ∧
      (∀ v, 1 ≤ threeVertexDagSyDS.threshold v) ∧
      ∃ C, threeVertexDagSyDS.IsNontrivialFixedPoint C ∧ hammingWeight C = 3) ∧
    (fourVertexCompleteSyDS.graph = ⊤ ∧
      ∃ C, fourVertexCompleteSyDS.IsNontrivialMinFixedPoint C ∧ hammingWeight C = 2) := by
  constructor
  · refine ⟨⟨fun a => a.1, fun _ _ h => by dsimp only [threeVertexDagSyDS] at h ⊢; omega⟩,
      by decide, fun _ => true, ⟨?_, ?_⟩, by decide⟩
    · rw [DirThreshSyDS.isFixedPoint_iff]
      decide
    · rw [isNontrivial_iff_one_le]; decide
  · have hsat : fourVertexCompleteSyDS.threshold 0 ≤
        (levelSet fourVertexCompleteSyDS (fourVertexCompleteSyDS.threshold 0)).card := by decide
    have hmin : ∀ v : Fin 4,
        fourVertexCompleteSyDS.threshold v ≤
          (levelSet fourVertexCompleteSyDS (fourVertexCompleteSyDS.threshold v)).card →
        fourVertexCompleteSyDS.threshold 0 ≤ fourVertexCompleteSyDS.threshold v := by decide
    obtain ⟨_, _, hopt⟩ := complete_alg2_optimal fourVertexCompleteSyDS rfl hsat hmin
    exact ⟨rfl, _, hopt, by decide⟩

end Witnesses

end Papers.arxiv_2301_04090
