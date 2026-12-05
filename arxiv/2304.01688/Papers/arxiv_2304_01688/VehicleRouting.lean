module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2304_01688.DeadlineExamples
public import Papers.arxiv_2304_01688.MotivatingModels

import Mathlib.Tactic.FinCases

/-!
# Vehicle Routing with Soft Time Windows under Uncertainty

Formalization of the vehicle routing problem with general soft time windows (VRPGTW) under due-date
interval uncertainty (`Applications_OR.tex`, lines 5--27 of `arXiv:2304.01688v1`):

1. **Extended customer-depot digraph (`Applications_OR.tex`, lines 5--8)**:
   `VRPVertex`, `vrpStartDepot`, `vrpCustomer`, `vrpEndDepot`, complete loopless customer digraph
   `vrpCustomerDigraph N = (⊤ : SimpleGraph N).toDigraph`, and extended digraph `vrpExtDigraph N`
   with arc set $\bar{A} = A \cup \{(0, j) : j \in N\} \cup \{(i, n + 1) : i \in N \cup \{0\}\}$.
2. **VRPGTW constraints, discrepancy analysis, and flow conservation (`\label{Prob:VRPTSW}`,
   `\label{Const:VehR1}`--`\label{Const:Time_Non_Negative}`)**:
   `vrpCompiledFeasible`, `vrpRepairedFeasible`, emptiness of the literal compiled formulation for
   all `1 ≤ K` (`erratum_vrp_compiled_empty`), fractional depot-arc example when `Const:Binary` is
   restricted to `A` (`erratum_vrp_binary_A_fractional`), and flow conservation
   (`vrpRepairedFeasible_sum_in_customer`, `vrpRepairedFeasible_sum_in_endDepot`).
3. **Bridge to the repaired deadline $\Gamma$-counterpart**:
   `vrpArrivalSet`, `vrpNominalCounterpart`, `vrpGammaCounterpart`,
   `vrpGammaCounterpart_eq_deadlineRepairedCounterpart`, and
   `sInf_vrpGammaCounterpart_eq_deadlineRepaired`.

## Formalization Notes

- **`\label{Const:VehR4}` (`Applications_OR.tex`, line 16 of `arXiv:2304.01688v1`)**:
  the constraint prints $\sum_{(i, n+1) \in \delta^{\mathrm{in}}(0)} x_{i, 0}^k = 1$ for every
  $k \in [K]$ rather than $\sum_{(i, n+1) \in \delta^{\mathrm{in}}(n+1)} x_{i, n+1}^k = 1$. Since no
  arc enters the start depot $0$, `(vrpExtDigraph N).inNeighborSet vrpStartDepot = ∅`, rendering
  `vrpCompiledFeasible K s t = ∅` for every `1 ≤ K` (`erratum_vrp_compiled_empty`).
- **`\label{Const:Binary}` (`Applications_OR.tex`, line 18 of `arXiv:2304.01688v1`)**:
  the binary constraint quantifies `(i, j) ∈ A` instead of `(i, j) ∈ \bar{A}` (as introduced on
  line 9), which allows fractional depot flow `x_{0,j} = 1/2` when only `Const:VehR4` is repaired
  (`erratum_vrp_binary_A_fractional`, witnessed with `N = Fin 2, K = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Section 1: Extended customer-depot digraph (`Applications_OR.tex`, lines 5--8) -/

section ExtendedDigraph

/-- Extended vertex type $V = \{0\} \sqcup N \sqcup \{n + 1\}$ consisting of a start depot, customer
nodes `N`, and a copy of the depot as end node. -/
abbrev VRPVertex (N : Type*) : Type _ := Unit ⊕ N ⊕ Unit

/-- Start depot vertex $0 \in V$. -/
def vrpStartDepot {N : Type*} : VRPVertex N := Sum.inl ()

/-- Customer vertex $i \in N \subseteq V$. -/
def vrpCustomer {N : Type*} (i : N) : VRPVertex N := Sum.inr (Sum.inl i)

/-- End depot copy vertex $n + 1 \in V$. -/
def vrpEndDepot {N : Type*} : VRPVertex N := Sum.inr (Sum.inr ())

@[simp] lemma vrpStartDepot_ne_vrpCustomer {N : Type*} (i : N) :
    (vrpStartDepot : VRPVertex N) ≠ vrpCustomer i := by simp [vrpStartDepot, vrpCustomer]

@[simp] lemma vrpStartDepot_ne_vrpEndDepot {N : Type*} :
    (vrpStartDepot : VRPVertex N) ≠ vrpEndDepot := by simp [vrpStartDepot, vrpEndDepot]

@[simp] lemma vrpCustomer_ne_vrpEndDepot {N : Type*} (i : N) :
    vrpCustomer i ≠ (vrpEndDepot : VRPVertex N) := by simp [vrpCustomer, vrpEndDepot]

@[simp] lemma vrpCustomer_inj {N : Type*} {i j : N} :
    vrpCustomer i = vrpCustomer j ↔ i = j := by
  simp [vrpCustomer]

@[simp] lemma vrpCustomer_ne_vrpStartDepot {N : Type*} (i : N) :
    vrpCustomer i ≠ (vrpStartDepot : VRPVertex N) := (vrpStartDepot_ne_vrpCustomer i).symm

@[simp] lemma vrpEndDepot_ne_vrpStartDepot {N : Type*} :
    (vrpEndDepot : VRPVertex N) ≠ vrpStartDepot := vrpStartDepot_ne_vrpEndDepot.symm

@[simp] lemma vrpEndDepot_ne_vrpCustomer {N : Type*} (i : N) :
    (vrpEndDepot : VRPVertex N) ≠ vrpCustomer i := (vrpCustomer_ne_vrpEndDepot i).symm

/-- Case exhaustion for `VRPVertex N`: every vertex is `vrpStartDepot`, `vrpCustomer i`, or
`vrpEndDepot`. -/
lemma vrpVertex_eq_or {N : Type*} (v : VRPVertex N) :
    v = vrpStartDepot ∨ (∃ i : N, v = vrpCustomer i) ∨ v = vrpEndDepot := by
  rcases v with ⟨⟩ | (i | ⟨⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- Case-split map out of `VRPVertex N`. -/
def vrpVertexElim {N α : Type*} (aStart : α) (fCust : N → α) (aEnd : α) : VRPVertex N → α
  | .inl () => aStart
  | .inr (.inl i) => fCust i
  | .inr (.inr ()) => aEnd

@[simp, grind =] lemma vrpVertexElim_start {N α : Type*} (aStart : α) (fCust : N → α)
    (aEnd : α) : vrpVertexElim aStart fCust aEnd vrpStartDepot = aStart := rfl

@[simp, grind =] lemma vrpVertexElim_customer {N α : Type*} (aStart : α) (fCust : N → α)
    (aEnd : α) (i : N) : vrpVertexElim aStart fCust aEnd (vrpCustomer i) = fCust i := rfl

@[simp, grind =] lemma vrpVertexElim_end {N α : Type*} (aStart : α) (fCust : N → α)
    (aEnd : α) : vrpVertexElim aStart fCust aEnd vrpEndDepot = aEnd := rfl

/-- Complete loopless customer digraph $D = (N, A)$, realized via `SimpleGraph.toDigraph` on `⊤`.
-/
def vrpCustomerDigraph (N : Type*) : Digraph N := (⊤ : SimpleGraph N).toDigraph

lemma vrpCustomerDigraph_def (N : Type*) :
    vrpCustomerDigraph N = (⊤ : SimpleGraph N).toDigraph := rfl

@[simp, grind =]
lemma vrpCustomerDigraph_adj {N : Type*} (i j : N) :
    (vrpCustomerDigraph N).Adj i j ↔ i ≠ j := Iff.rfl

theorem vrpCustomerDigraph_isLoopless (N : Type*) : (vrpCustomerDigraph N).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph (⊤ : SimpleGraph N)

/-- Extended VRPGTW digraph $\bar{D} = (V, \bar{A})$ with arc set
$\bar{A} = A \cup \{(0, j) : j \in N\} \cup \{(i, n + 1) : i \in N \cup \{0\}\}$. -/
def vrpExtDigraph (N : Type*) : Digraph (VRPVertex N) where
  Adj u v := match u, v with
    | .inr (.inl i), .inr (.inl j) => (vrpCustomerDigraph N).Adj i j
    | .inl (), .inr (.inl _) => True
    | .inl (), .inr (.inr ()) => True
    | .inr (.inl _), .inr (.inr ()) => True
    | _, _ => False

@[simp, grind =]
lemma vrpExtDigraph_adj_customer_customer {N : Type*} (i j : N) :
    (vrpExtDigraph N).Adj (vrpCustomer i) (vrpCustomer j) ↔ i ≠ j := Iff.rfl

@[simp]
lemma vrpExtDigraph_adj_start_customer {N : Type*} (j : N) :
    (vrpExtDigraph N).Adj vrpStartDepot (vrpCustomer j) := trivial

@[simp]
lemma vrpExtDigraph_adj_start_end {N : Type*} :
    (vrpExtDigraph N).Adj (vrpStartDepot : VRPVertex N) vrpEndDepot := trivial

@[simp]
lemma vrpExtDigraph_adj_customer_end {N : Type*} (i : N) :
    (vrpExtDigraph N).Adj (vrpCustomer i) vrpEndDepot := trivial

@[simp]
lemma not_vrpExtDigraph_adj_to_start {N : Type*} (u : VRPVertex N) :
    ¬ (vrpExtDigraph N).Adj u vrpStartDepot := by
  rcases u with ⟨⟩ | (i | ⟨⟩) <;> simp [vrpExtDigraph, vrpStartDepot]

@[simp]
lemma not_vrpExtDigraph_adj_from_end {N : Type*} (v : VRPVertex N) :
    ¬ (vrpExtDigraph N).Adj vrpEndDepot v := by
  rcases v with ⟨⟩ | (j | ⟨⟩) <;> simp [vrpExtDigraph, vrpEndDepot]

/-- The extended VRPGTW digraph `vrpExtDigraph N` is loopless. -/
theorem vrpExtDigraph_isLoopless (N : Type*) : (vrpExtDigraph N).IsLoopless := by
  intro v
  rcases v with ⟨⟩ | (i | ⟨⟩) <;> simp [vrpExtDigraph]

/-- No arc of `vrpExtDigraph N` enters the start depot `vrpStartDepot`. -/
@[simp]
theorem inNeighborSet_vrpStartDepot_eq_empty (N : Type*) :
    (vrpExtDigraph N).inNeighborSet vrpStartDepot = ∅ := by
  ext u
  simp [Digraph.mem_inNeighborSet_iff]

/-- No arc of `vrpExtDigraph N` leaves the end depot `vrpEndDepot`. -/
@[simp]
theorem outNeighborSet_vrpEndDepot_eq_empty (N : Type*) :
    (vrpExtDigraph N).outNeighborSet vrpEndDepot = ∅ := by
  ext v
  simp [Digraph.mem_outNeighborSet_iff]

/-- Incoming neighborhood sum $\sum_{(u, v) \in \delta^{\mathrm{in}}(v)} y_{u, v}$ in
`vrpExtDigraph N`. -/
noncomputable def vrpInSum {N : Type*} [Fintype N] (v : VRPVertex N)
    (y : VRPVertex N → VRPVertex N → ℝ) : ℝ := by
  classical exact ∑ u ∈ Finset.univ.filter (· ∈ (vrpExtDigraph N).inNeighborSet v), y u v

/-- Outgoing neighborhood sum $\sum_{(v, w) \in \delta^{\mathrm{out}}(v)} y_{v, w}$ in
`vrpExtDigraph N`. -/
noncomputable def vrpOutSum {N : Type*} [Fintype N] (v : VRPVertex N)
    (y : VRPVertex N → VRPVertex N → ℝ) : ℝ := by
  classical exact ∑ w ∈ Finset.univ.filter (· ∈ (vrpExtDigraph N).outNeighborSet v), y v w

lemma vrpInSum_vrpStartDepot {N : Type*} [Fintype N]
    (y : VRPVertex N → VRPVertex N → ℝ) : vrpInSum vrpStartDepot y = 0 := by
  classical
  simp [vrpInSum]

lemma vrpOutSum_vrpStartDepot {N : Type*} [Fintype N]
    (y : VRPVertex N → VRPVertex N → ℝ) :
    vrpOutSum vrpStartDepot y =
      y vrpStartDepot vrpEndDepot + ∑ j : N, y vrpStartDepot (vrpCustomer j) := by
  classical
  rw [vrpOutSum]
  have hf : Finset.univ.filter (· ∈ (vrpExtDigraph N).outNeighborSet vrpStartDepot) =
      insert vrpEndDepot (Finset.univ.image vrpCustomer) := by
    ext v
    rcases v with ⟨⟩ | (j | ⟨⟩)
    · simp [vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outNeighborSet_iff,
        Finset.mem_insert, Finset.mem_image, vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
      exact ⟨fun _ ↦ Or.inr ⟨j, rfl⟩, fun _ ↦ trivial⟩
    · simp [vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
  have hnot : (vrpEndDepot : VRPVertex N) ∉ Finset.univ.image vrpCustomer := by
    simp [vrpEndDepot, vrpCustomer]
  rw [hf, Finset.sum_insert hnot, Finset.sum_image]
  intro a _ b _ hab
  exact vrpCustomer_inj.mp hab

lemma vrpInSum_vrpEndDepot {N : Type*} [Fintype N]
    (y : VRPVertex N → VRPVertex N → ℝ) :
    vrpInSum vrpEndDepot y =
      y vrpStartDepot vrpEndDepot + ∑ i : N, y (vrpCustomer i) vrpEndDepot := by
  classical
  rw [vrpInSum]
  have hf : Finset.univ.filter (· ∈ (vrpExtDigraph N).inNeighborSet vrpEndDepot) =
      insert vrpStartDepot (Finset.univ.image vrpCustomer) := by
    ext u
    rcases u with ⟨⟩ | (i | ⟨⟩)
    · simp [vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_inNeighborSet_iff,
        Finset.mem_insert, Finset.mem_image, vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
      exact ⟨fun _ ↦ Or.inr ⟨i, rfl⟩, fun _ ↦ trivial⟩
    · simp [vrpStartDepot, vrpCustomer, vrpEndDepot, vrpExtDigraph]
  have hnot : (vrpStartDepot : VRPVertex N) ∉ Finset.univ.image vrpCustomer := by
    simp [vrpStartDepot, vrpCustomer]
  rw [hf, Finset.sum_insert hnot, Finset.sum_image]
  intro a _ b _ hab
  exact vrpCustomer_inj.mp hab

lemma vrpOutSum_vrpCustomer {N : Type*} [Fintype N] [DecidableEq N] (i : N)
    (y : VRPVertex N → VRPVertex N → ℝ) :
    vrpOutSum (vrpCustomer i) y =
      y (vrpCustomer i) vrpEndDepot +
        ∑ j ∈ Finset.univ.erase i, y (vrpCustomer i) (vrpCustomer j) := by
  classical
  rw [vrpOutSum]
  have hf : Finset.univ.filter (· ∈ (vrpExtDigraph N).outNeighborSet (vrpCustomer i)) =
      insert vrpEndDepot ((Finset.univ.erase i).image vrpCustomer) := by
    ext v
    rcases v with ⟨⟩ | (j | ⟨⟩)
    · simp [vrpCustomer, vrpEndDepot, vrpExtDigraph]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outNeighborSet_iff,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, vrpCustomer, vrpEndDepot,
        vrpExtDigraph, vrpCustomerDigraph_adj]
      constructor
      · intro hij
        exact Or.inr ⟨j, ⟨hij.symm, trivial⟩, rfl⟩
      · rintro (h | ⟨k, ⟨hki, _⟩, hk⟩)
        · cases h
        · rcases Sum.inr.inj hk with hk'
          rcases Sum.inl.inj hk' with rfl
          exact Ne.symm hki
    · simp [vrpCustomer, vrpEndDepot, vrpExtDigraph]
  have hnot : (vrpEndDepot : VRPVertex N) ∉ (Finset.univ.erase i).image vrpCustomer := by
    simp [vrpEndDepot, vrpCustomer]
  rw [hf, Finset.sum_insert hnot, Finset.sum_image]
  intro a _ b _ hab
  exact vrpCustomer_inj.mp hab

lemma vrpInSum_vrpCustomer {N : Type*} [Fintype N] [DecidableEq N] (j : N)
    (y : VRPVertex N → VRPVertex N → ℝ) :
    vrpInSum (vrpCustomer j) y =
      y vrpStartDepot (vrpCustomer j) +
        ∑ i ∈ Finset.univ.erase j, y (vrpCustomer i) (vrpCustomer j) := by
  classical
  rw [vrpInSum]
  have hf : Finset.univ.filter (· ∈ (vrpExtDigraph N).inNeighborSet (vrpCustomer j)) =
      insert vrpStartDepot ((Finset.univ.erase j).image vrpCustomer) := by
    ext u
    rcases u with ⟨⟩ | (i | ⟨⟩)
    · simp [vrpStartDepot, vrpCustomer, vrpExtDigraph]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_inNeighborSet_iff,
        Finset.mem_insert, Finset.mem_image, Finset.mem_erase, vrpStartDepot, vrpCustomer,
        vrpExtDigraph, vrpCustomerDigraph_adj]
      constructor
      · intro hij
        exact Or.inr ⟨i, ⟨hij, trivial⟩, rfl⟩
      · rintro (h | ⟨k, ⟨hkj, _⟩, hk⟩)
        · cases h
        · rcases Sum.inr.inj hk with hk'
          rcases Sum.inl.inj hk' with rfl
          exact hkj
    · simp [vrpStartDepot, vrpCustomer, vrpExtDigraph]
  have hnot : (vrpStartDepot : VRPVertex N) ∉ (Finset.univ.erase j).image vrpCustomer := by
    simp [vrpStartDepot, vrpCustomer]
  rw [hf, Finset.sum_insert hnot, Finset.sum_image]
  intro a _ b _ hab
  exact vrpCustomer_inj.mp hab

end ExtendedDigraph

/-! ### Section 2: VRPGTW feasible sets, discrepancy analysis, and flow identities -/

section VRPFeasible

/-- Literal compiled feasible set of `\label{Prob:VRPTSW}` (`\label{Const:VehR1}`--
`\label{Const:Time_Non_Negative}`, `Applications_OR.tex`, lines 11--20), using the printed
`\label{Const:VehR4}` sum over `(vrpExtDigraph N).inNeighborSet vrpStartDepot` and
`\label{Const:Binary}` restricted to `(vrpCustomerDigraph N).Adj i j`. -/
def vrpCompiledFeasible {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) :
    Set ((Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ)) :=
  {p |
    (∀ i : N, (∑ k : Fin K, vrpOutSum (vrpCustomer i) (p.1 k)) = 1) ∧
    (∀ k : Fin K, vrpOutSum vrpStartDepot (p.1 k) = 1) ∧
    (∀ k : Fin K, ∀ j : N,
      vrpInSum (vrpCustomer j) (p.1 k) - vrpOutSum (vrpCustomer j) (p.1 k) = 0) ∧
    (∀ k : Fin K, vrpInSum vrpStartDepot (p.1 k) = 1) ∧
    (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
      p.1 k (vrpCustomer i) (vrpCustomer j) *
        (p.2 (vrpCustomer i) + s i + t (vrpCustomer i) (vrpCustomer j) -
          p.2 (vrpCustomer j)) ≤ 0) ∧
    (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
      Optimization.IsBinary (p.1 k (vrpCustomer i) (vrpCustomer j))) ∧
    (∀ v : VRPVertex N, 0 ≤ p.2 v)}

/-- **Counterexample (`Applications_OR.tex`, line 16)**: because
`(vrpExtDigraph N).inNeighborSet vrpStartDepot = ∅`, `vrpInSum vrpStartDepot (p.1 k) = 0 ≠ 1`, so
`vrpCompiledFeasible K s t = ∅` whenever `1 ≤ K`. -/
theorem erratum_vrp_compiled_empty {N : Type*} [Fintype N] {K : ℕ} (hK : 1 ≤ K) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) :
    vrpCompiledFeasible (N := N) K s t = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have h1 := hp.2.2.2.1 ⟨0, hK⟩
  rw [vrpInSum_vrpStartDepot] at h1
  norm_num at h1

/-- **Counterexample (`Applications_OR.tex`, line 18)**: even after
repairing `\label{Const:VehR4}` to `vrpInSum vrpEndDepot (p.1 k) = 1`, keeping
`\label{Const:Binary}` restricted to customer arcs `A` permits fractional flows `x_{0,j} = 1/2`
on depot arcs `\bar{A} \setminus A` (`N = Fin 2`, `K = 2`, with nonempty customer arc set `A`). -/
theorem erratum_vrp_binary_A_fractional :
    let N := Fin 2
    let K := 2
    let x : Fin K → VRPVertex N → VRPVertex N → ℝ := fun _ u v ↦
      if (u = vrpStartDepot ∧ (v = vrpCustomer 0 ∨ v = vrpCustomer 1)) ∨
          ((u = vrpCustomer 0 ∨ u = vrpCustomer 1) ∧ v = vrpEndDepot) then 1 / 2
      else 0
    let T : VRPVertex N → ℝ := fun _ ↦ 0
    (vrpCustomerDigraph N).Adj 0 1 ∧
      (∀ i : N, (∑ k : Fin K, vrpOutSum (vrpCustomer i) (x k)) = 1) ∧
      (∀ k : Fin K, vrpOutSum vrpStartDepot (x k) = 1) ∧
      (∀ k : Fin K, ∀ j : N,
        vrpInSum (vrpCustomer j) (x k) - vrpOutSum (vrpCustomer j) (x k) = 0) ∧
      (∀ k : Fin K, vrpInSum vrpEndDepot (x k) = 1) ∧
      (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
        x k (vrpCustomer i) (vrpCustomer j) *
          (T (vrpCustomer i) + 1 + 1 - T (vrpCustomer j)) ≤ 0) ∧
      (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
        Optimization.IsBinary (x k (vrpCustomer i) (vrpCustomer j))) ∧
      (∀ v : VRPVertex N, 0 ≤ T v) ∧
      ¬ Optimization.IsBinary (x 0 vrpStartDepot (vrpCustomer 0)) := by
  intro N K x T
  have hadj : (vrpCustomerDigraph N).Adj 0 1 := by simp
  have h1 : ∀ i : N, (∑ k : Fin K, vrpOutSum (vrpCustomer i) (x k)) = 1 := fun i ↦ by
    fin_cases i
    · rw [Fin.sum_univ_two, vrpOutSum_vrpCustomer]
      simp [x]
      norm_num
    · rw [Fin.sum_univ_two, vrpOutSum_vrpCustomer]
      simp [x]
      norm_num
  have h2 : ∀ k : Fin K, vrpOutSum vrpStartDepot (x k) = 1 := fun k ↦ by
    rw [vrpOutSum_vrpStartDepot, Fin.sum_univ_two]
    simp [x]
    norm_num
  have h3 : ∀ k : Fin K, ∀ j : N,
      vrpInSum (vrpCustomer j) (x k) - vrpOutSum (vrpCustomer j) (x k) = 0 := fun k j ↦ by
    fin_cases j
    · rw [vrpInSum_vrpCustomer, vrpOutSum_vrpCustomer]
      simp [x]
    · rw [vrpInSum_vrpCustomer, vrpOutSum_vrpCustomer]
      simp [x]
  have h4 : ∀ k : Fin K, vrpInSum vrpEndDepot (x k) = 1 := fun k ↦ by
    rw [vrpInSum_vrpEndDepot, Fin.sum_univ_two]
    simp [x]
    norm_num
  have h5 : ∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
      x k (vrpCustomer i) (vrpCustomer j) *
        (T (vrpCustomer i) + 1 + 1 - T (vrpCustomer j)) ≤ 0 := fun _ i j _ ↦ by
    simp [x]
  have h6 : ∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
      Optimization.IsBinary (x k (vrpCustomer i) (vrpCustomer j)) := fun _ i j _ ↦ by
    rw [Optimization.isBinary_iff]
    simp [x]
  have h7 : ∀ v : VRPVertex N, 0 ≤ T v := fun _ ↦ le_rfl
  have hnb : ¬ Optimization.IsBinary (x 0 vrpStartDepot (vrpCustomer 0)) := by
    rw [Optimization.isBinary_iff]
    simp [x]
  exact ⟨hadj, h1, h2, h3, h4, h5, h6, h7, hnb⟩

/-- Repaired VRPGTW feasible set for `\label{Prob:VRPTSW}`, pairing `\label{Const:VehR4}` on
`(vrpExtDigraph N).inNeighborSet vrpEndDepot` with `\label{Const:Binary}` over all arcs
`(u, v)` of `vrpExtDigraph N`. -/
def vrpRepairedFeasible {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) :
    Set ((Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ)) :=
  {p |
    (∀ i : N, (∑ k : Fin K, vrpOutSum (vrpCustomer i) (p.1 k)) = 1) ∧
    (∀ k : Fin K, vrpOutSum vrpStartDepot (p.1 k) = 1) ∧
    (∀ k : Fin K, ∀ j : N,
      vrpInSum (vrpCustomer j) (p.1 k) - vrpOutSum (vrpCustomer j) (p.1 k) = 0) ∧
    (∀ k : Fin K, vrpInSum vrpEndDepot (p.1 k) = 1) ∧
    (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
      p.1 k (vrpCustomer i) (vrpCustomer j) *
        (p.2 (vrpCustomer i) + s i + t (vrpCustomer i) (vrpCustomer j) -
          p.2 (vrpCustomer j)) ≤ 0) ∧
    (∀ k : Fin K, ∀ u v : VRPVertex N, (vrpExtDigraph N).Adj u v →
      Optimization.IsBinary (p.1 k u v)) ∧
    (∀ v : VRPVertex N, 0 ≤ p.2 v)}

@[simp, grind =]
lemma mem_vrpRepairedFeasible_iff {N : Type*} [Fintype N] {K : ℕ} {s : N → ℝ}
    {t : VRPVertex N → VRPVertex N → ℝ}
    {p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ)} :
    p ∈ vrpRepairedFeasible K s t ↔
      (∀ i : N, (∑ k : Fin K, vrpOutSum (vrpCustomer i) (p.1 k)) = 1) ∧
      (∀ k : Fin K, vrpOutSum vrpStartDepot (p.1 k) = 1) ∧
      (∀ k : Fin K, ∀ j : N,
        vrpInSum (vrpCustomer j) (p.1 k) - vrpOutSum (vrpCustomer j) (p.1 k) = 0) ∧
      (∀ k : Fin K, vrpInSum vrpEndDepot (p.1 k) = 1) ∧
      (∀ k : Fin K, ∀ i j : N, (vrpCustomerDigraph N).Adj i j →
        p.1 k (vrpCustomer i) (vrpCustomer j) *
          (p.2 (vrpCustomer i) + s i + t (vrpCustomer i) (vrpCustomer j) -
            p.2 (vrpCustomer j)) ≤ 0) ∧
      (∀ k : Fin K, ∀ u v : VRPVertex N, (vrpExtDigraph N).Adj u v →
        Optimization.IsBinary (p.1 k u v)) ∧
      (∀ v : VRPVertex N, 0 ≤ p.2 v) := Iff.rfl

/-- By flow conservation (`\label{Const:VehR1}` and `\label{Const:VehR3}`), each customer
`j : N` has total incoming vehicle flow `1` across the fleet in `vrpRepairedFeasible`. -/
theorem vrpRepairedFeasible_sum_in_customer {N : Type*} [Fintype N] {K : ℕ} {s : N → ℝ}
    {t : VRPVertex N → VRPVertex N → ℝ}
    {p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ)}
    (hp : p ∈ vrpRepairedFeasible K s t) (j : N) :
    (∑ k : Fin K, vrpInSum (vrpCustomer j) (p.1 k)) = 1 := by
  have hin : ∀ k : Fin K, vrpInSum (vrpCustomer j) (p.1 k) = vrpOutSum (vrpCustomer j) (p.1 k) :=
    fun k ↦ sub_eq_zero.mp (hp.2.2.1 k j)
  simp_rw [hin]
  exact hp.1 j

/-- Total incoming vehicle flow into `vrpEndDepot` equals the fleet size `K`. -/
theorem vrpRepairedFeasible_sum_in_endDepot {N : Type*} [Fintype N] {K : ℕ} {s : N → ℝ}
    {t : VRPVertex N → VRPVertex N → ℝ}
    {p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ)}
    (hp : p ∈ vrpRepairedFeasible K s t) :
    (∑ k : Fin K, vrpInSum vrpEndDepot (p.1 k)) = K := by
  have heq : ∀ k : Fin K, vrpInSum vrpEndDepot (p.1 k) = 1 := hp.2.2.2.1
  simp [heq]

end VRPFeasible

/-! ### Section 3: Deadline $\Gamma$-counterpart bridge -/

section VRPDeadlineBridge

/-- Projected customer arrival-time feasible set $X_T \subseteq \mathbb{R}^N$ induced by
`vrpRepairedFeasible K s t`. -/
def vrpArrivalSet {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) : Set (N → ℝ) :=
  (fun p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ) ↦
    fun i : N ↦ p.2 (vrpCustomer i)) '' vrpRepairedFeasible K s t

@[simp, grind =]
lemma mem_vrpArrivalSet_iff {N : Type*} [Fintype N] {K : ℕ} {s : N → ℝ}
    {t : VRPVertex N → VRPVertex N → ℝ} {a : N → ℝ} :
    a ∈ vrpArrivalSet K s t ↔
      ∃ p ∈ vrpRepairedFeasible K s t, (fun i : N ↦ p.2 (vrpCustomer i)) = a := Iff.rfl

/-- Nominal VRPGTW total soft-time-window tardiness optimal value. -/
noncomputable def vrpNominalCounterpart {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (b : N → ℝ) : EReal :=
  ⨅ p ∈ vrpRepairedFeasible K s t,
    ((∑ i : N, Scheduling.tardiness (b i) (p.2 (vrpCustomer i)) : ℝ) : EReal)

lemma vrpNominalCounterpart_def {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) :
    vrpNominalCounterpart K s t = fun (b : N → ℝ) ↦
      ⨅ p ∈ vrpRepairedFeasible K s t,
        ((∑ i : N, Scheduling.tardiness (b i) (p.2 (vrpCustomer i)) : ℝ) : EReal) := rfl

@[grind =]
lemma vrpNominalCounterpart_apply {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (b : N → ℝ) :
    vrpNominalCounterpart K s t b =
      ⨅ p ∈ vrpRepairedFeasible K s t,
        ((∑ i : N, Scheduling.tardiness (b i) (p.2 (vrpCustomer i)) : ℝ) : EReal) := rfl

/-- Robust VRPGTW $\Gamma$-counterpart under due-date interval uncertainty
`b_i ∈ [bBar i - Δb i, bBar i]`, expressed with `Scheduling.tardiness`. -/
noncomputable def vrpGammaCounterpart {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (bBar Δb : N → ℝ) (Γ : ℕ) : EReal :=
  gammaCounterpart (vrpRepairedFeasible K s t)
    (fun i p u ↦ Scheduling.tardiness u (p.2 (vrpCustomer i)))
    (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ

lemma vrpGammaCounterpart_def {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (bBar Δb : N → ℝ) :
    vrpGammaCounterpart K s t bBar Δb = fun (Γ : ℕ) ↦
      gammaCounterpart (vrpRepairedFeasible K s t)
        (fun i p u ↦ Scheduling.tardiness u (p.2 (vrpCustomer i)))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ := rfl

@[grind =]
lemma vrpGammaCounterpart_apply {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (bBar Δb : N → ℝ) (Γ : ℕ) :
    vrpGammaCounterpart K s t bBar Δb Γ =
      gammaCounterpart (vrpRepairedFeasible K s t)
        (fun i p u ↦ Scheduling.tardiness u (p.2 (vrpCustomer i)))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ := rfl

lemma vrpGammaCounterpart_eq_projected {N : Type*} [Fintype N] (K : ℕ) (s : N → ℝ)
    (t : VRPVertex N → VRPVertex N → ℝ) (bBar Δb : N → ℝ) (Γ : ℕ) :
    vrpGammaCounterpart K s t bBar Δb Γ =
      gammaCounterpart (vrpArrivalSet K s t)
        (fun i (a : N → ℝ) u ↦ max 0 (a i - u))
        (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ := by
  classical
  rw [vrpGammaCounterpart, gammaCounterpart_apply, gammaCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun a ha ↦ ?_
    obtain ⟨p, hp, rfl⟩ := ha
    exact iInf₂_le p hp
  · refine le_iInf₂ fun p hp ↦ ?_
    exact iInf₂_le (fun i : N ↦ p.2 (vrpCustomer i)) ⟨p, hp, rfl⟩

/-- **VRPGTW $\Gamma$-counterpart equivalence with the repaired deadline reformulation**: for
`0 ≤ Δb i` and `1 ≤ Γ`, `vrpGammaCounterpart` equals
`deadlineRepairedCounterpart (vrpArrivalSet K s t) bBar Δb Γ` in `EReal`. -/
theorem vrpGammaCounterpart_eq_deadlineRepairedCounterpart {N : Type*} [Fintype N]
    (K : ℕ) (s : N → ℝ) (t : VRPVertex N → VRPVertex N → ℝ)
    (bBar : N → ℝ) {Δb : N → ℝ} (hΔb : ∀ i, 0 ≤ Δb i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    vrpGammaCounterpart K s t bBar Δb Γ =
      deadlineRepairedCounterpart (vrpArrivalSet K s t) bBar Δb Γ :=
  (vrpGammaCounterpart_eq_projected K s t bBar Δb Γ).trans
    (gammaCounterpart_deadline_eq_repaired (vrpArrivalSet K s t) bBar hΔb hΓ)

/-- **Real-valued `sInf` corollary for `vrpGammaCounterpart`** when `vrpRepairedFeasible K s t` is
nonempty and `0 ≤ Δb i`. -/
theorem sInf_vrpGammaCounterpart_eq_deadlineRepaired {N : Type*} [Fintype N]
    {K : ℕ} {s : N → ℝ} {t : VRPVertex N → VRPVertex N → ℝ}
    (hne : (vrpRepairedFeasible K s t).Nonempty)
    (bBar : N → ℝ) {Δb : N → ℝ} (hΔb : ∀ i, 0 ≤ Δb i) (Γ : ℕ) :
    sInf ((fun p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ) ↦
        (∑ i : N, max 0 (p.2 (vrpCustomer i) - bBar i)) +
          Optimization.discreteBudgetMax Γ (fun i : N ↦
            max 0 (p.2 (vrpCustomer i) - bBar i + Δb i) -
              max 0 (p.2 (vrpCustomer i) - bBar i))) ''
        vrpRepairedFeasible K s t) =
      ⨅ idx : {idx : Option (N ⊕ N) //
          (deadlineRepairedSet (vrpArrivalSet K s t) bBar Δb idx).Nonempty},
        sInf (deadlineRepairedObj bBar Δb Γ idx.1 ''
          deadlineRepairedSet (vrpArrivalSet K s t) bBar Δb idx.1) := by
  classical
  have hXne : (vrpArrivalSet K s t).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨fun i : N ↦ p.2 (vrpCustomer i), p, hp, rfl⟩
  let g : (N → ℝ) → ℝ := fun a ↦ (∑ i : N, max 0 (a i - bBar i)) +
    Optimization.discreteBudgetMax Γ (fun i : N ↦
      max 0 (a i - bBar i + Δb i) - max 0 (a i - bBar i))
  have himg : (fun p : (Fin K → VRPVertex N → VRPVertex N → ℝ) × (VRPVertex N → ℝ) ↦
      g (fun i : N ↦ p.2 (vrpCustomer i))) '' vrpRepairedFeasible K s t =
      g '' vrpArrivalSet K s t := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨fun i ↦ p.2 (vrpCustomer i), ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  change sInf ((fun p ↦ g (fun i ↦ p.2 (vrpCustomer i))) '' vrpRepairedFeasible K s t) = _
  rw [himg, sInf_gammaCounterpart_deadline_eq_repaired hXne bBar hΔb Γ]

end VRPDeadlineBridge

end Papers.arxiv_2304_01688
