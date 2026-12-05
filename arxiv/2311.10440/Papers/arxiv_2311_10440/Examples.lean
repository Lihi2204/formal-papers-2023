module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Oswald, Brandon Rozek, "Parallel
   Verification of Natural Deduction Proof Graphs", arXiv:2311.10440,
   https://arxiv.org/abs/2311.10440, DOI: https://doi.org/10.4204/EPTCS.396.4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10440.Topologies

/-!
# Concrete Proof-Graph Witnesses and Negative Counter-Witnesses

Formalizes every concrete proof-graph example and verification walkthrough in Oswald and Rozek
(`arXiv:2311.10440`), together with shared-subproof and negative invalid-graph witnesses:
1. **Figure 2 & Section 3.1 Walkthrough (`figure2ProofGraph`, `main.tex:209-225, 284, 409-428`)**:
   9-node HyperSlate proof of `{A ∨ B, ¬A} ⊢ B` with purple-box node IDs `1..9`, exact 5-layer
   partition, canonical assumptions at every step, and acceptance by Algorithms 1–4.
2. **Figure 4 Left (`figure4ProofGraph`, `main.tex:270-280`)**:
   4-node Lazyslate proof of `{¬(p ∨ q)} ⊢ ¬p` verified across Algorithms 1–4.
3. **Figure 5 & Section 3.2 Walkthrough (`figure5ProofGraph`, `main.tex:458-483, 516-568`)**:
   26-node proof of logical `∨`-over-`∧` distributivity `(P ∨ (Q ∧ R)) ↔ ((P ∨ Q) ∧ (P ∨ R))`
   with exact 6-layer table `L(0)..L(5)`, thread load counts, `aIds` assignments at nodes `3` and
   `11`, empty root assumption set `∅` (tautology), and acceptance by Algorithms 1–4.
4. **Shared-Subproof Witness (`sharedSubproofGraph`, `main.tex:288`)**:
   4-node DAG proof graph with a node carrying multiple outgoing hyperedges.
5. **Negative Invalid-Graph Witnesses (`invalidSyntaxGraph`, `invalidAssumptionGraph`,
   `main.tex:314-318, 662-666, 709-715`)**:
   Acyclic graphs separating syntactic rejection (caught in Phase 1 of Algorithm 4) from
   assumption-constraint rejection (passing `verifySyntaxAll` yet rejected by all four verifiers).
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

/-! ### Kernel-Reducible Reflection Helpers for Concrete Proof Graphs -/

/-- If a computable rank `L : V → ℕ` satisfies the Equation (1) recurrence on `p.nodeList`, then
`p.layer hAcyc` agrees with `L` on every node in `p.nodeList`. -/
theorem layer_eq_of_fixedPoint {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (L : V → ℕ)
    (hFix : ∀ n ∈ p.nodeList,
      L n = if p.just n == .assume then 0 else 1 + ProofGraph.listMax ((p.parents n).map L)) :
    ∀ n ∈ p.nodeList, p.layer hAcyc n = L n := by
  intro n
  refine @WellFounded.induction V p.EdgeRel hAcyc
    (fun u => u ∈ p.nodeList → p.layer hAcyc u = L u) n ?_
  intro u ih hu
  rw [p.layer_eq_listMax hAcyc u, hFix u hu]
  split_ifs
  · rfl
  · congr 2
    apply List.map_congr_left
    intro m hm
    exact ih m hm (p.parents_mem u hu m hm)

/-- Computes `p.layerMap hAcyc` from any fixed-point rank `L : V → ℕ` without unfolding
`WellFounded.fix`. -/
theorem layerMap_eq_of_fixedPoint {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (L : V → ℕ)
    (hCheck : (p.nodeList.all (fun n =>
      L n == (if p.just n == .assume then 0 else 1 + ProofGraph.listMax ((p.parents n).map L)))) =
      true) :
    p.layerMap hAcyc =
      (List.range (if p.nodeList.isEmpty then 0 else 1 + ProofGraph.listMax (p.nodeList.map L))).map
        (fun k => p.nodeList.filter (fun n => L n == k)) := by
  have hFix : ∀ n ∈ p.nodeList,
      L n = if p.just n == .assume then 0 else 1 + ProofGraph.listMax ((p.parents n).map L) := by
    intro n hn
    exact beq_iff_eq.mp ((List.all_eq_true.mp hCheck) n hn)
  have hLay := layer_eq_of_fixedPoint p hAcyc L hFix
  have hNum : p.numLayers hAcyc =
      if p.nodeList.isEmpty then 0 else 1 + ProofGraph.listMax (p.nodeList.map L) := by
    rw [ProofGraph.numLayers_def]
    split_ifs
    · rfl
    · congr 2
      apply List.map_congr_left
      intro n hn
      exact hLay n hn
  rw [ProofGraph.layerMap_def, hNum]
  apply List.map_congr_left
  intro k _
  rw [ProofGraph.layerNodesList_def]
  apply List.filter_congr
  intro n hn
  rw [hLay n hn]

/-- Computable list-based erasure removing all occurrences of `φ`. -/
def eraseFormulaList {α : Type*} [DecidableEq α] (xs : List (Formula α)) (φ : Formula α) :
    List (Formula α) :=
  xs.filter (fun ψ => !(ψ == φ))

private theorem decide_mem_toFinset_eq_any {β : Type*} [DecidableEq β] (x : β) (xs : List β) :
    decide (x ∈ xs.toFinset) = xs.any (· == x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_toFinset, List.any_eq_true, beq_iff_eq]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, hy, hEq⟩ => hEq ▸ hy⟩

private theorem toFinset_eraseFormulaList {α : Type*} [DecidableEq α] (xs : List (Formula α))
    (φ : Formula α) :
    (eraseFormulaList xs φ).toFinset = xs.toFinset.erase φ := by
  ext x
  simp [eraseFormulaList, Finset.mem_erase, and_comm]

private theorem option_or_map {α β : Type*} (o₁ o₂ : Option α) (f : α → β) :
    (o₁.map f).or (o₂.map f) = (o₁.or o₂).map f := by
  cases o₁
  · rfl
  · rfl

/-- List-backed counterpart of `ProofGraph.evalDisjElimTriple` for kernel-reducible evaluation. -/
def evalDisjElimTripleList {α : Type*} [DecidableEq α] (target : Formula α)
    (d c₁ c₂ : Formula α × List (Formula α)) : Option (List (Formula α)) :=
  match d.1 with
  | .disj ψ φ =>
      if c₁.1 == target && c₂.1 == target && c₁.2.any (· == ψ) && c₂.2.any (· == φ) then
        some (d.2 ++ eraseFormulaList c₁.2 ψ ++ eraseFormulaList c₂.2 φ)
      else
        none
  | _ => none

private theorem evalDisjElimTriple_map_toFinset {α : Type*} [DecidableEq α] (target : Formula α)
    (d c₁ c₂ : Formula α × List (Formula α)) :
    ProofGraph.evalDisjElimTriple target
        (d.1, d.2.toFinset) (c₁.1, c₁.2.toFinset) (c₂.1, c₂.2.toFinset) =
      (evalDisjElimTripleList target d c₁ c₂).map List.toFinset := by
  rw [ProofGraph.evalDisjElimTriple_def]
  unfold evalDisjElimTripleList
  dsimp only
  cases d.1 with
  | disj ψ φ =>
      dsimp only
      rw [decide_mem_toFinset_eq_any ψ c₁.2, decide_mem_toFinset_eq_any φ c₂.2]
      split_ifs
      · simp [List.toFinset_append, toFinset_eraseFormulaList]
      · rfl
  | _ => rfl

/-- List-backed counterpart of `ProofGraph.evalStep` for kernel-reducible evaluation on concrete
proof graphs without `Quot.lift`. -/
def evalStepList {α : Type*} [DecidableEq α] (r : NDRule) (target : Formula α)
    (ruleInfo : List (Formula α × List (Formula α))) : Option (List (Formula α)) :=
  match r with
  | .assume =>
      match ruleInfo with
      | [] => some [target]
      | _ => none
  | .conjIntro =>
      match target, ruleInfo with
      | .conj φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if (f₁ == φ && f₂ == ψ) || (f₁ == ψ && f₂ == φ) then some (A₁ ++ A₂) else none
      | _, _ => none
  | .conjElimLeft =>
      match ruleInfo with
      | [(.conj φ _, A)] => if φ == target then some A else none
      | _ => none
  | .conjElimRight =>
      match ruleInfo with
      | [(.conj _ ψ, A)] => if ψ == target then some A else none
      | _ => none
  | .disjIntroLeft =>
      match target, ruleInfo with
      | .disj _ φ, [(f, A)] => if f == φ then some A else none
      | _, _ => none
  | .disjIntroRight =>
      match target, ruleInfo with
      | .disj φ _, [(f, A)] => if f == φ then some A else none
      | _, _ => none
  | .disjElim =>
      match ruleInfo with
      | [r₀, r₁, r₂] =>
          (evalDisjElimTripleList target r₀ r₁ r₂).or
            ((evalDisjElimTripleList target r₀ r₂ r₁).or
              ((evalDisjElimTripleList target r₁ r₀ r₂).or
                ((evalDisjElimTripleList target r₁ r₂ r₀).or
                  ((evalDisjElimTripleList target r₂ r₀ r₁).or
                    (evalDisjElimTripleList target r₂ r₁ r₀)))))
      | _ => none
  | .impIntro =>
      match target, ruleInfo with
      | .imp φ ψ, [(f, A)] =>
          if f == ψ && A.any (· == φ) then some (eraseFormulaList A φ) else none
      | _, _ => none
  | .impElim =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .imp φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .imp φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ++ A₂) else none
      | _ => none
  | .negIntro =>
      match target, ruleInfo with
      | .neg φ, [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && (A₁ ++ A₂).any (· == φ) then
            some (eraseFormulaList (A₁ ++ A₂) φ)
          else
            none
      | _, _ => none
  | .negElim =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          if ((f₂ == .neg f₁) || (f₁ == .neg f₂)) && (A₁ ++ A₂).any (· == .neg target) then
            some (eraseFormulaList (A₁ ++ A₂) (.neg target))
          else
            none
      | _ => none
  | .iffIntro =>
      match target, ruleInfo with
      | .iff φ ψ, [(f₁, A₁), (f₂, A₂)] =>
          if f₁ == ψ && f₂ == φ && A₁.any (· == φ) && A₂.any (· == ψ) then
            some (eraseFormulaList A₁ φ ++ eraseFormulaList A₂ ψ)
          else if f₁ == φ && f₂ == ψ && A₂.any (· == φ) && A₁.any (· == ψ) then
            some (eraseFormulaList A₂ φ ++ eraseFormulaList A₁ ψ)
          else
            none
      | _, _ => none
  | .iffElimLeft =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == φ && ψ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == φ && ψ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ++ A₂) else none
      | _ => none
  | .iffElimRight =>
      match ruleInfo with
      | [(f₁, A₁), (f₂, A₂)] =>
          let ok₁ := match f₂ with | .iff φ ψ => f₁ == ψ && φ == target | _ => false
          let ok₂ := match f₁ with | .iff φ ψ => f₂ == ψ && φ == target | _ => false
          if ok₁ || ok₂ then some (A₁ ++ A₂) else none
      | _ => none

/-- Exact correspondence between `ProofGraph.evalStep` and `evalStepList`. -/
theorem evalStep_map_toFinset {α : Type*} [DecidableEq α] (r : NDRule) (target : Formula α)
    (info : List (Formula α × List (Formula α))) :
    ProofGraph.evalStep r target (info.map (fun q => (q.1, q.2.toFinset))) =
      (evalStepList r target info).map List.toFinset := by
  cases r with
  | assume =>
      cases info with
      | nil => simp [evalStepList]
      | cons _ _ => simp [evalStepList]
  | conjIntro =>
      cases target with
      | conj φ ψ =>
          rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · rfl
          · rfl
          · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_conjIntro, evalStepList]
            split_ifs
            · simp [List.toFinset_append]
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | conjElimLeft =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · rfl
      · cases f₁ with
        | conj φ ψ =>
            simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_conjElimLeft, evalStepList]
            split_ifs
            · rfl
            · rfl
        | _ => rfl
      · cases f₁ with
        | conj _ _ => rfl
        | _ => rfl
  | conjElimRight =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | _⟩
      · rfl
      · cases f₁ with
        | conj φ ψ =>
            simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_conjElimRight, evalStepList]
            split_ifs
            · rfl
            · rfl
        | _ => rfl
      · cases f₁ with
        | conj _ _ => rfl
        | _ => rfl
  | disjIntroLeft =>
      cases target with
      | disj ψ φ =>
          rcases info with _ | ⟨⟨f, A⟩, _ | _⟩
          · rfl
          · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_disjIntroLeft, evalStepList]
            split_ifs
            · rfl
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | disjIntroRight =>
      cases target with
      | disj φ ψ =>
          rcases info with _ | ⟨⟨f, A⟩, _ | _⟩
          · rfl
          · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_disjIntroRight,
              evalStepList]
            split_ifs
            · rfl
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | disjElim =>
      rcases info with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, _ | _⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_disjElim, evalStepList,
          evalDisjElimTriple_map_toFinset, option_or_map]
      · rfl
  | impIntro =>
      cases target with
      | imp φ ψ =>
          rcases info with _ | ⟨⟨f, A⟩, _ | _⟩
          · rfl
          · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_impIntro, evalStepList,
              decide_mem_toFinset_eq_any]
            split_ifs
            · simp [toFinset_eraseFormulaList]
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | impElim =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · rfl
      · rfl
      · let b := ((match f₂ with | .imp φ ψ => f₁ == φ && ψ == target | _ => false) ||
          (match f₁ with | .imp φ ψ => f₂ == φ && ψ == target | _ => false))
        change (if b then some (A₁.toFinset ∪ A₂.toFinset) else none) =
          Option.map List.toFinset (if b then some (A₁ ++ A₂) else none)
        cases b
        · rfl
        · simp [List.toFinset_append]
      · rfl
  | negIntro =>
      cases target with
      | neg φ =>
          rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · rfl
          · rfl
          · have hMem : decide (φ ∈ A₁.toFinset ∪ A₂.toFinset) = (A₁ ++ A₂).any (· == φ) := by
              rw [← List.toFinset_append, decide_mem_toFinset_eq_any]
            simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_negIntro, evalStepList,
              hMem]
            split_ifs
            · simp [toFinset_eraseFormulaList, List.toFinset_append]
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | negElim =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · rfl
      · rfl
      · have hMem : decide (Formula.neg target ∈ A₁.toFinset ∪ A₂.toFinset) =
            (A₁ ++ A₂).any (· == .neg target) := by
          rw [← List.toFinset_append, decide_mem_toFinset_eq_any]
        simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_negElim, evalStepList, hMem]
        split_ifs
        · simp [toFinset_eraseFormulaList, List.toFinset_append]
        · rfl
      · rfl
  | iffIntro =>
      cases target with
      | iff φ ψ =>
          rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
          · rfl
          · rfl
          · simp only [List.map_cons, List.map_nil, ProofGraph.evalStep_iffIntro, evalStepList,
              decide_mem_toFinset_eq_any]
            split_ifs
            · simp [List.toFinset_append, toFinset_eraseFormulaList]
            · simp [List.toFinset_append, toFinset_eraseFormulaList]
            · rfl
          · rfl
      | _ => simp [evalStepList]
  | iffElimLeft =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · rfl
      · rfl
      · let b := ((match f₂ with | .iff φ ψ => f₁ == φ && ψ == target | _ => false) ||
          (match f₁ with | .iff φ ψ => f₂ == φ && ψ == target | _ => false))
        change (if b then some (A₁.toFinset ∪ A₂.toFinset) else none) =
          Option.map List.toFinset (if b then some (A₁ ++ A₂) else none)
        cases b
        · rfl
        · simp [List.toFinset_append]
      · rfl
  | iffElimRight =>
      rcases info with _ | ⟨⟨f₁, A₁⟩, _ | ⟨⟨f₂, A₂⟩, _ | _⟩⟩
      · rfl
      · rfl
      · let b := ((match f₂ with | .iff φ ψ => f₁ == ψ && φ == target | _ => false) ||
          (match f₁ with | .iff φ ψ => f₂ == ψ && φ == target | _ => false))
        change (if b then some (A₁.toFinset ∪ A₂.toFinset) else none) =
          Option.map List.toFinset (if b then some (A₁ ++ A₂) else none)
        cases b
        · rfl
        · simp [List.toFinset_append]
      · rfl

/-- Computes list-represented assumption sets along a topological node order `order`. -/
def computeAssumpList {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (order : List V) : V → List (Formula α) :=
  order.foldl
    (fun γ n =>
      let out := (evalStepList (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, γ m)))).getD []
      Function.update γ n out)
    (fun _ => [])

/-- Certifies `p.IsValidProofGraph` and computes `p.canonicalAssumptions hAcyc` from a pure Boolean
list-evaluation check. -/
theorem valid_and_canonical_of_assumpList {α V : Type*} [DecidableEq α]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (γ : V → List (Formula α))
    (hCheck : (p.nodeList.all (fun n =>
      evalStepList (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, γ m))) == some (γ n))) = true) :
    p.IsValidProofGraph ∧
      ∀ n ∈ p.nodeList, p.canonicalAssumptions hAcyc n = (γ n).toFinset := by
  have hStep : ∀ n ∈ p.nodeList,
      ProofGraph.evalStep (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, (γ m).toFinset))) =
        some (γ n).toFinset := by
    intro n hn
    have hEq := beq_iff_eq.mp ((List.all_eq_true.mp hCheck) n hn)
    have hMap : (p.parents n).map (fun m => (p.formula m, (γ m).toFinset)) =
        ((p.parents n).map (fun m => (p.formula m, γ m))).map
          (fun q => (q.1, q.2.toFinset)) := by
      simp [List.map_map]
    rw [hMap, evalStep_map_toFinset, hEq]
    rfl
  refine ⟨⟨fun v => (γ v).toFinset, hStep⟩, ?_⟩
  intro n hn
  exact (p.assumptions_eq_canonicalAssumptions hAcyc hStep n hn).symm

/-- Certifies acyclicity of any proof graph on `ℕ` whose nodes lie in `List.range B` and strictly
increase a computable rank `R : ℕ → ℕ` along incoming hyperedges. -/
theorem isAcyclic_of_nat_rank {α : Type*} (p : ProofGraph α ℕ) (B : ℕ) (R : ℕ → ℕ)
    (hBound : (p.nodeList.all (fun n => decide (n < B))) = true)
    (hRank : ((List.range B).all (fun n =>
      (p.parents n).all (fun m => decide (R m < R n)))) = true) :
    p.IsAcyclic := by
  have hSub : Subrelation p.EdgeRel (InvImage (· < ·) R) := by
    intro m n hmn
    have hnMem : n ∈ p.nodeList := (p.mem_nodeList_of_edgeRel hmn).2
    have hnLt : n < B := of_decide_eq_true ((List.all_eq_true.mp hBound) n hnMem)
    have hAllN := (List.all_eq_true.mp hRank) n (List.mem_range.mpr hnLt)
    change R m < R n
    exact of_decide_eq_true ((List.all_eq_true.mp hAllN) m hmn)
  exact Subrelation.wf hSub (InvImage.wf R wellFounded_lt)

/-! ### 1. Figure 2 & Section 3.1 Walkthrough (`{A ∨ B, ¬A} ⊢ B`, `main.tex:209-225, 409-428`) -/

/-- Atomic propositions `A, B` used in Figure 2 (`main.tex:209-225`). -/
inductive Fig2Atom : Type
  | A
  | B
  deriving DecidableEq

/-- Formula map for the 9 nodes `1..9` of Figure 2 / Figure 4 (Right) (`main.tex:415-428`). -/
def fig2Formula : ℕ → Formula Fig2Atom
  | 1 => .neg (.atom .A)
  | 2 => .neg (.atom .B)
  | 3 => .conj (.neg (.atom .A)) (.neg (.atom .B))
  | 4 => .neg (.atom .A)
  | 5 => .atom .A
  | 6 => .atom .B
  | 7 => .atom .B
  | 8 => .disj (.atom .A) (.atom .B)
  | 9 => .atom .B
  | _ => .atom .A

/-- Rule justifications for nodes `1..9` of Figure 2 (`main.tex:210-222, 415-428`). -/
def fig2Just : ℕ → NDRule
  | 3 => .conjIntro
  | 4 => .conjElimLeft
  | 6 => .negElim
  | 9 => .disjElim
  | _ => .assume

/-- Incoming parent lists for nodes `1..9` of Figure 2 (`main.tex:210-222, 415-428`). -/
def fig2Parents : ℕ → List ℕ
  | 3 => [1, 2]
  | 4 => [3]
  | 6 => [4, 5]
  | 9 => [8, 6, 7]
  | _ => []

/-- Strict topological rank witnessing acyclicity and Equation (1) layers of `figure2ProofGraph`. -/
def fig2Rank : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 6 => 3
  | 9 => 4
  | _ => 0

/-- 9-node proof graph of `{A ∨ B, ¬A} ⊢ B` from Figure 2 and Figure 4 (Right)
(`main.tex:209-225, 282-284, 409-428`), using the paper's exact purple-box IDs `1..9`. -/
def figure2ProofGraph : ProofGraph Fig2Atom ℕ where
  nodeList := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  nodeList_nodup := by decide
  formula := fig2Formula
  just := fig2Just
  parents := fig2Parents
  parents_mem := by decide
  parents_outside := by
    intro n hn
    have hNotRange : n = 0 ∨ 10 ≤ n := by
      by_contra hMid
      have hPos : n ≠ 0 := fun h0 => hMid (Or.inl h0)
      have hLt10 : n < 10 := Nat.lt_of_not_ge (fun hGe => hMid (Or.inr hGe))
      have hAll : ∀ m ∈ List.range 10, m = 0 ∨ m ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
      rcases hAll n (List.mem_range.mpr hLt10) with h0 | hIn
      · exact hPos h0
      · exact hn hIn
    rcases hNotRange with rfl | hGe
    · rfl
    · match n, hGe with
      | _ + 10, _ => rfl

/-- `figure2ProofGraph` is acyclic. -/
theorem figure2ProofGraph_isAcyclic : figure2ProofGraph.IsAcyclic :=
  isAcyclic_of_nat_rank figure2ProofGraph 10 fig2Rank (by decide) (by decide)

/-- Exact 5-layer `layerMap` of `figure2ProofGraph` matching the Section 3.1 trace
(`main.tex:415-428`): `[[1, 2, 5, 7, 8], [3], [4], [6], [9]]`. -/
theorem figure2ProofGraph_layerMap :
    figure2ProofGraph.layerMap figure2ProofGraph_isAcyclic =
      [[1, 2, 5, 7, 8], [3], [4], [6], [9]] := by
  rw [layerMap_eq_of_fixedPoint figure2ProofGraph figure2ProofGraph_isAcyclic fig2Rank (by decide)]
  decide

/-- Computable assumption-list table for `figure2ProofGraph`. -/
def fig2AssumpList : ℕ → List (Formula Fig2Atom) :=
  computeAssumpList figure2ProofGraph [1, 2, 5, 7, 8, 3, 4, 6, 9]

/-- Canonical assumption sets at nodes `3, 4, 6, 9` of `figure2ProofGraph` matching
`main.tex:421-428`, culminating in `{¬A, A ∨ B} ⊢ B` at root `9`. -/
theorem figure2ProofGraph_canonicalAssumptions :
    figure2ProofGraph.canonicalAssumptions figure2ProofGraph_isAcyclic 3 =
        {.neg (.atom .A), .neg (.atom .B)} ∧
      figure2ProofGraph.canonicalAssumptions figure2ProofGraph_isAcyclic 4 =
        {.neg (.atom .A), .neg (.atom .B)} ∧
      figure2ProofGraph.canonicalAssumptions figure2ProofGraph_isAcyclic 6 =
        {.neg (.atom .A), .atom .A} ∧
      figure2ProofGraph.canonicalAssumptions figure2ProofGraph_isAcyclic 9 =
        {.disj (.atom .A) (.atom .B), .neg (.atom .A)} := by
  have hCanon := (valid_and_canonical_of_assumpList figure2ProofGraph
    figure2ProofGraph_isAcyclic fig2AssumpList (by decide)).2
  have h3 : fig2AssumpList 3 = [.neg (.atom .A), .neg (.atom .B)] := rfl
  have h4 : fig2AssumpList 4 = [.neg (.atom .A), .neg (.atom .B)] := rfl
  have h6 : fig2AssumpList 6 = [.neg (.atom .A), .atom .A] := rfl
  have h9 : fig2AssumpList 9 = [.disj (.atom .A) (.atom .B), .neg (.atom .A)] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCanon 3 (by decide), h3]
    ext x
    simp
  · rw [hCanon 4 (by decide), h4]
    ext x
    simp
  · rw [hCanon 6 (by decide), h6]
    ext x
    simp
  · rw [hCanon 9 (by decide), h9]
    ext x
    simp

/-- Non-vacuous joint verification witness for Figure 2: `figure2ProofGraph` is valid and accepted
by all four verification algorithms (`Algorithms 1–4`). -/
theorem figure2ProofGraph_verified :
    figure2ProofGraph.IsValidProofGraph ∧
      verifySingle figure2ProofGraph figure2ProofGraph_isAcyclic = true ∧
      verifyParallel 3 figure2ProofGraph figure2ProofGraph_isAcyclic = true ∧
      verifyLoadBalance 3 figure2ProofGraph figure2ProofGraph_isAcyclic = true ∧
      verifySyntaxFirst 3 figure2ProofGraph figure2ProofGraph_isAcyclic = true := by
  have hV : figure2ProofGraph.IsValidProofGraph :=
    (valid_and_canonical_of_assumpList figure2ProofGraph figure2ProofGraph_isAcyclic
      fig2AssumpList (by decide)).1
  exact ⟨hV,
    (verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct 3 _ _).mpr hV,
    (verifyLoadBalance_correct 3 _ _).mpr hV,
    (verifySyntaxFirst_correct 3 _ _).mpr hV⟩

/-! ### 2. Figure 4 Left (`{¬(p ∨ q)} ⊢ ¬p` in Lazyslate, `main.tex:270-280`) -/

/-- Atomic propositions `p, q` used in Figure 4 (Left) (`main.tex:270-277`). -/
inductive Fig4Atom : Type
  | p
  | q
  deriving DecidableEq

/-- Layer rank for `figure4ProofGraph`. -/
def fig4Rank : ℕ → ℕ
  | 1 => 1
  | 3 => 2
  | _ => 0

/-- 4-node Lazyslate proof graph of `{¬(p ∨ q)} ⊢ ¬p` from Figure 4 (Left) (`main.tex:270-280`). -/
def figure4ProofGraph : ProofGraph Fig4Atom ℕ where
  nodeList := [0, 1, 2, 3]
  nodeList_nodup := by decide
  formula := fun
    | 0 => .atom .p
    | 1 => .disj (.atom .p) (.atom .q)
    | 2 => .neg (.disj (.atom .p) (.atom .q))
    | 3 => .neg (.atom .p)
    | _ => .atom .p
  just := fun
    | 1 => .disjIntroRight
    | 3 => .negIntro
    | _ => .assume
  parents := fun
    | 1 => [0]
    | 3 => [1, 2]
    | _ => []
  parents_mem := by decide
  parents_outside := by
    intro n hn
    match n with
    | 0 => exact False.elim (hn (by decide))
    | 1 => exact False.elim (hn (by decide))
    | 2 => exact False.elim (hn (by decide))
    | 3 => exact False.elim (hn (by decide))
    | _ + 4 => rfl

/-- `figure4ProofGraph` is acyclic. -/
theorem figure4ProofGraph_isAcyclic : figure4ProofGraph.IsAcyclic :=
  isAcyclic_of_nat_rank figure4ProofGraph 4 fig4Rank (by decide) (by decide)

/-- Computable assumption-list table for `figure4ProofGraph`. -/
def fig4AssumpList : ℕ → List (Formula Fig4Atom) :=
  computeAssumpList figure4ProofGraph [0, 2, 1, 3]

/-- Verification and root conclusion `{¬(p ∨ q)} ⊢ ¬p` of `figure4ProofGraph`. -/
theorem figure4ProofGraph_verified :
    figure4ProofGraph.IsValidProofGraph ∧
      figure4ProofGraph.layerMap figure4ProofGraph_isAcyclic = [[0, 2], [1], [3]] ∧
      figure4ProofGraph.canonicalAssumptions figure4ProofGraph_isAcyclic 3 =
        {.neg (.disj (.atom .p) (.atom .q))} ∧
      verifySingle figure4ProofGraph figure4ProofGraph_isAcyclic = true ∧
      verifyParallel 2 figure4ProofGraph figure4ProofGraph_isAcyclic = true ∧
      verifyLoadBalance 2 figure4ProofGraph figure4ProofGraph_isAcyclic = true ∧
      verifySyntaxFirst 2 figure4ProofGraph figure4ProofGraph_isAcyclic = true := by
  have hVC := valid_and_canonical_of_assumpList figure4ProofGraph
    figure4ProofGraph_isAcyclic fig4AssumpList (by decide)
  have hV := hVC.1
  have hLayMap : figure4ProofGraph.layerMap figure4ProofGraph_isAcyclic = [[0, 2], [1], [3]] := by
    rw [layerMap_eq_of_fixedPoint figure4ProofGraph figure4ProofGraph_isAcyclic fig4Rank
      (by decide)]
    decide
  have h3List : fig4AssumpList 3 = [.neg (.disj (.atom .p) (.atom .q))] := rfl
  have h3Canon : figure4ProofGraph.canonicalAssumptions figure4ProofGraph_isAcyclic 3 =
      {.neg (.disj (.atom .p) (.atom .q))} := by
    rw [hVC.2 3 (by decide), h3List]
    ext x
    simp
  exact ⟨hV, hLayMap, h3Canon,
    (verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct 2 _ _).mpr hV,
    (verifyLoadBalance_correct 2 _ _).mpr hV,
    (verifySyntaxFirst_correct 2 _ _).mpr hV⟩

/-! ### 3. Figure 5 (`(P ∨ (Q ∧ R)) ↔ ((P ∨ Q) ∧ (P ∨ R))`, `main.tex:458-483, 516-568`) -/

/-- Atomic propositions `P, Q, R` in Figure 5 (`main.tex:458-483`). -/
inductive Fig5Atom : Type
  | P
  | Q
  | R
  deriving DecidableEq

/-- Formula labels for the 26-node distributivity proof of Figure 5. -/
def fig5Formula : ℕ → Formula Fig5Atom
  | 0 => .iff (.disj (.atom .P) (.conj (.atom .Q) (.atom .R)))
      (.conj (.disj (.atom .P) (.atom .Q)) (.disj (.atom .P) (.atom .R)))
  | 1 => .conj (.disj (.atom .P) (.atom .Q)) (.disj (.atom .P) (.atom .R))
  | 2 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 3 => .conj (.disj (.atom .P) (.atom .Q)) (.disj (.atom .P) (.atom .R))
  | 4 => .atom .P
  | 5 => .disj (.atom .P) (.atom .Q)
  | 6 => .disj (.atom .P) (.atom .R)
  | 7 => .conj (.atom .Q) (.atom .R)
  | 8 => .atom .Q
  | 9 => .atom .R
  | 10 => .disj (.atom .P) (.atom .R)
  | 11 => .disj (.atom .P) (.atom .Q)
  | 12 => .conj (.disj (.atom .P) (.atom .Q)) (.disj (.atom .P) (.atom .R))
  | 13 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 14 => .disj (.atom .P) (.atom .R)
  | 15 => .disj (.atom .P) (.atom .Q)
  | 16 => .conj (.disj (.atom .P) (.atom .Q)) (.disj (.atom .P) (.atom .R))
  | 17 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 18 => .atom .P
  | 19 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 20 => .atom .Q
  | 21 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 22 => .disj (.atom .P) (.conj (.atom .Q) (.atom .R))
  | 23 => .atom .P
  | 24 => .atom .R
  | 25 => .conj (.atom .Q) (.atom .R)
  | _ => .atom .P

/-- Rule justifications for the 26 nodes `0..25` of Figure 5 (`main.tex:458-483, 526-560`). -/
def fig5Just : ℕ → NDRule
  | 0 => .iffIntro
  | 1 => .disjElim
  | 3 => .conjIntro
  | 5 => .disjIntroRight
  | 6 => .disjIntroRight
  | 8 => .conjElimLeft
  | 9 => .conjElimRight
  | 10 => .disjIntroLeft
  | 11 => .disjIntroLeft
  | 12 => .conjIntro
  | 13 => .disjElim
  | 14 => .conjElimRight
  | 15 => .conjElimLeft
  | 17 => .disjIntroRight
  | 19 => .disjElim
  | 21 => .disjIntroRight
  | 22 => .disjIntroLeft
  | 25 => .conjIntro
  | _ => .assume

/-- Incoming parents for the 26 nodes `0..25` of Figure 5 (`main.tex:458-483, 526-560`). -/
def fig5Parents : ℕ → List ℕ
  | 0 => [1, 13]
  | 1 => [2, 3, 12]
  | 3 => [5, 6]
  | 5 => [4]
  | 6 => [4]
  | 8 => [7]
  | 9 => [7]
  | 10 => [9]
  | 11 => [8]
  | 12 => [11, 10]
  | 13 => [15, 17, 19]
  | 14 => [16]
  | 15 => [16]
  | 17 => [18]
  | 19 => [14, 21, 22]
  | 21 => [23]
  | 22 => [25]
  | 25 => [20, 24]
  | _ => []

/-- Layer-aligned rank function for `figure5ProofGraph`. -/
def fig5Rank : ℕ → ℕ
  | 5 | 6 | 8 | 9 | 15 | 14 | 21 | 25 | 17 => 1
  | 3 | 11 | 10 | 22 => 2
  | 12 | 19 => 3
  | 1 | 13 => 4
  | 0 => 5
  | _ => 0

/-- 26-node proof graph of logical `∨`-over-`∧` distributivity from Figure 5
(`main.tex:458-483, 516-568`). -/
def figure5ProofGraph : ProofGraph Fig5Atom ℕ where
  nodeList :=
    [2, 4, 7, 16, 23, 20, 24, 18, 5, 6, 8, 9, 15, 14, 21, 25, 17, 3, 11, 10, 22, 12, 19, 1, 13, 0]
  nodeList_nodup := by decide
  formula := fig5Formula
  just := fig5Just
  parents := fig5Parents
  parents_mem := by decide
  parents_outside := by
    intro n hn
    have hGe : 26 ≤ n := by
      by_contra hLt
      have hAll : ∀ m ∈ List.range 26,
          m ∈ [2, 4, 7, 16, 23, 20, 24, 18, 5, 6, 8, 9, 15, 14, 21, 25, 17,
               3, 11, 10, 22, 12, 19, 1, 13, 0] := by
        decide
      exact hn (hAll n (List.mem_range.mpr (Nat.lt_of_not_ge hLt)))
    match n, hGe with
    | _ + 26, _ => rfl

/-- `figure5ProofGraph` is acyclic. -/
theorem figure5ProofGraph_isAcyclic : figure5ProofGraph.IsAcyclic :=
  isAcyclic_of_nat_rank figure5ProofGraph 26 fig5Rank (by decide) (by decide)

/-- Exact 6-layer table of Figure 5 (`main.tex:468-479, 526-528, 547-548`):
Layer 0 `[2, 4, 7, 16, 23, 20, 24, 18]`, Layer 1 `[5, 6, 8, 9, 15, 14, 21, 25, 17]`,
Layer 2 `[3, 11, 10, 22]`, Layer 3 `[12, 19]`, Layer 4 `[1, 13]`, Layer 5 `[0]`. -/
theorem figure5ProofGraph_layerMap :
    figure5ProofGraph.layerMap figure5ProofGraph_isAcyclic =
      [[2, 4, 7, 16, 23, 20, 24, 18],
       [5, 6, 8, 9, 15, 14, 21, 25, 17],
       [3, 11, 10, 22],
       [12, 19],
       [1, 13],
       [0]] := by
  rw [layerMap_eq_of_fixedPoint figure5ProofGraph figure5ProofGraph_isAcyclic fig5Rank (by decide)]
  decide

/-- 3-thread load distribution on Layer 1 (`9` nodes → `3, 3, 3`) and Layer 2 (`4` nodes →
`2, 1, 1`) of Figure 5 (`main.tex:529-534, 549-552`). -/
theorem figure5_three_thread_counts :
    threadNodeCount 9 3 0 = 3 ∧ threadNodeCount 9 3 1 = 3 ∧ threadNodeCount 9 3 2 = 3 ∧
      threadNodeCount 4 3 0 = 2 ∧ threadNodeCount 4 3 1 = 1 ∧ threadNodeCount 4 3 2 = 1 := by
  decide

/-- Computable assumption-list table for all 26 nodes of `figure5ProofGraph`. -/
def fig5AssumpList : ℕ → List (Formula Fig5Atom) :=
  computeAssumpList figure5ProofGraph figure5ProofGraph.nodeList

/-- Non-vacuous verification of `figure5ProofGraph` across all four algorithms (`Algorithms 1–4`),
with empty root assumption set `∅` witnessing that `(P ∨ (Q ∧ R)) ↔ ((P ∨ Q) ∧ (P ∨ R))` is a
tautology (`main.tex:205-206, 481`). -/
theorem figure5ProofGraph_verified :
    figure5ProofGraph.IsValidProofGraph ∧
      figure5ProofGraph.canonicalAssumptions figure5ProofGraph_isAcyclic 0 = ∅ ∧
      verifySingle figure5ProofGraph figure5ProofGraph_isAcyclic = true ∧
      verifyParallel 3 figure5ProofGraph figure5ProofGraph_isAcyclic = true ∧
      verifyLoadBalance 3 figure5ProofGraph figure5ProofGraph_isAcyclic = true ∧
      verifySyntaxFirst 3 figure5ProofGraph figure5ProofGraph_isAcyclic = true ∧
      IsSemanticTautology (figure5ProofGraph.formula 0) := by
  have hVC := valid_and_canonical_of_assumpList figure5ProofGraph
    figure5ProofGraph_isAcyclic fig5AssumpList (by decide)
  have hV := hVC.1
  have h0List : fig5AssumpList 0 = [] := rfl
  have hEmpty : figure5ProofGraph.canonicalAssumptions figure5ProofGraph_isAcyclic 0 = ∅ := by
    rw [hVC.2 0 (by decide), h0List]
    rfl
  have hRootMem : (0 : ℕ) ∈ figure5ProofGraph.nodeList := by decide
  have hDer : NDDerivable ∅ (figure5ProofGraph.formula 0) := by
    rw [← hEmpty]
    exact hV.ndDerivable figure5ProofGraph_isAcyclic hRootMem
  exact ⟨hV, hEmpty,
    (verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct 3 _ _).mpr hV,
    (verifyLoadBalance_correct 3 _ _).mpr hV,
    (verifySyntaxFirst_correct 3 _ _).mpr hV,
    (ndDerivable_empty_iff_isSemanticTautology _).mp hDer⟩

/-- Explicit `aIds` update equations on Layer 2 (`[3, 11, 10, 22]`) of `figure5ProofGraph`,
matching `aIds(3) = assumptions(5) ∪ assumptions(6)` and `aIds(11) = assumptions(8)` in
`main.tex:557-558`. -/
theorem figure5_layer2_aIds_equations :
    let canon := figure5ProofGraph.canonicalAssumptions figure5ProofGraph_isAcyclic
    let assumpAfterL1 : AssumpMap Fig5Atom ℕ := fun u =>
      if figure5ProofGraph.layer figure5ProofGraph_isAcyclic u < 2 then some (canon u) else none
    let aIdsL2 := computeLayerAIds figure5ProofGraph assumpAfterL1 [3, 11, 10, 22]
    aIdsL2[0]? = some (some (canon 5 ∪ canon 6)) ∧
      aIdsL2[1]? = some (some (canon 8)) := by
  intro canon assumpAfterL1 aIdsL2
  have hLay := layer_eq_of_fixedPoint figure5ProofGraph figure5ProofGraph_isAcyclic fig5Rank
    (fun n hn => beq_iff_eq.mp ((List.all_eq_true.mp (by decide :
      (figure5ProofGraph.nodeList.all (fun u =>
        fig5Rank u == (if figure5ProofGraph.just u == .assume then 0
          else 1 + ProofGraph.listMax ((figure5ProofGraph.parents u).map fig5Rank)))) = true))
      n hn))
  have hL5 : figure5ProofGraph.layer figure5ProofGraph_isAcyclic 5 < 2 := by
    rw [hLay 5 (by decide)]
    decide
  have hL6 : figure5ProofGraph.layer figure5ProofGraph_isAcyclic 6 < 2 := by
    rw [hLay 6 (by decide)]
    decide
  have hL8 : figure5ProofGraph.layer figure5ProofGraph_isAcyclic 8 < 2 := by
    rw [hLay 8 (by decide)]
    decide
  refine ⟨?_, ?_⟩
  · change some (evalNodeReadOnly figure5ProofGraph assumpAfterL1 3) =
      some (some (canon 5 ∪ canon 6))
    congr 1
    have hP3 : figure5ProofGraph.parents 3 = [5, 6] := rfl
    rw [evalNodeReadOnly_def, hP3]
    simp only [lookupParents_cons, lookupParents_nil, assumpAfterL1, hL5, hL6, ↓reduceIte]
    simp [figure5ProofGraph, fig5Just, fig5Formula]
  · change some (evalNodeReadOnly figure5ProofGraph assumpAfterL1 11) =
      some (some (canon 8))
    congr 1
    have hP11 : figure5ProofGraph.parents 11 = [8] := rfl
    rw [evalNodeReadOnly_def, hP11]
    simp only [lookupParents_cons, lookupParents_nil, assumpAfterL1, hL8, ↓reduceIte]
    simp [figure5ProofGraph, fig5Just, fig5Formula]

/-! ### 4. Shared-Subproof DAG Witness (`main.tex:288`) -/

/-- 4-node DAG proof graph illustrating node reuse across multiple outgoing hyperedges
(`main.tex:288`): node `1` (`p ∧ p`) is a parent of both node `2` (`(p ∧ p) ∨ p`) and node `3`
(`((p ∧ p) ∨ p) ∧ (p ∧ p)`). -/
def sharedSubproofGraph : ProofGraph Unit ℕ where
  nodeList := [0, 1, 2, 3]
  nodeList_nodup := by decide
  formula := fun
    | 0 => .atom ()
    | 1 => .conj (.atom ()) (.atom ())
    | 2 => .disj (.conj (.atom ()) (.atom ())) (.atom ())
    | 3 => .conj (.disj (.conj (.atom ()) (.atom ())) (.atom ())) (.conj (.atom ()) (.atom ()))
    | _ => .atom ()
  just := fun
    | 1 => .conjIntro
    | 2 => .disjIntroRight
    | 3 => .conjIntro
    | _ => .assume
  parents := fun
    | 1 => [0, 0]
    | 2 => [1]
    | 3 => [2, 1]
    | _ => []
  parents_mem := by decide
  parents_outside := by
    intro n hn
    match n with
    | 0 => exact False.elim (hn (by decide))
    | 1 => exact False.elim (hn (by decide))
    | 2 => exact False.elim (hn (by decide))
    | 3 => exact False.elim (hn (by decide))
    | _ + 4 => rfl

/-- `sharedSubproofGraph` is acyclic. -/
theorem sharedSubproofGraph_isAcyclic : sharedSubproofGraph.IsAcyclic :=
  isAcyclic_of_nat_rank sharedSubproofGraph 4 id (by decide) (by decide)

/-- `sharedSubproofGraph` is valid, accepted by `verifySingle`, and reuses node `1` across two
distinct outgoing hyperedges (`2` and `3`). -/
theorem sharedSubproofGraph_verified :
    sharedSubproofGraph.IsValidProofGraph ∧
      1 ∈ sharedSubproofGraph.parents 2 ∧
      1 ∈ sharedSubproofGraph.parents 3 ∧
      verifySingle sharedSubproofGraph sharedSubproofGraph_isAcyclic = true := by
  have hV : sharedSubproofGraph.IsValidProofGraph :=
    (valid_and_canonical_of_assumpList sharedSubproofGraph sharedSubproofGraph_isAcyclic
      (computeAssumpList sharedSubproofGraph [0, 1, 2, 3]) (by decide)).1
  exact ⟨hV, by decide, by decide, (verifySingle_correct _ _).mpr hV⟩

/-! ### 5. Negative Invalid Proof-Graph Witnesses (`main.tex:314-318, 662-666, 709-715`) -/

/-- Syntactically invalid 2-node acyclic graph: node `1` claims `conjIntro` (`A ∧ B`) from only
one parent `[0]` instead of two (`main.tex:316, 714-715`). -/
def invalidSyntaxGraph : ProofGraph Fig2Atom ℕ where
  nodeList := [0, 1]
  nodeList_nodup := by decide
  formula := fun
    | 0 => .atom .A
    | _ => .conj (.atom .A) (.atom .B)
  just := fun
    | 0 => .assume
    | _ => .conjIntro
  parents := fun
    | 1 => [0]
    | _ => []
  parents_mem := by decide
  parents_outside := by
    intro n hn
    match n with
    | 0 => exact False.elim (hn (by decide))
    | 1 => exact False.elim (hn (by decide))
    | _ + 2 => rfl

/-- `invalidSyntaxGraph` is acyclic. -/
theorem invalidSyntaxGraph_isAcyclic : invalidSyntaxGraph.IsAcyclic :=
  isAcyclic_of_nat_rank invalidSyntaxGraph 2 id (by decide) (by decide)

/-- `invalidSyntaxGraph` fails Phase 1 (`verifySyntaxAll = false`), is rejected by all four
verifiers (`Algorithms 1–4`), and satisfies `¬ IsValidProofGraph`. -/
theorem invalidSyntaxGraph_rejected :
    verifySyntaxAll 2 invalidSyntaxGraph = false ∧
      verifySingle invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false ∧
      verifyParallel 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false ∧
      verifyLoadBalance 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false ∧
      verifySyntaxFirst 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false ∧
      ¬ invalidSyntaxGraph.IsValidProofGraph := by
  have hEarly := verifySyntaxFirst_early_exit 2 invalidSyntaxGraph
    invalidSyntaxGraph_isAcyclic (n := 1) (by decide) (by decide)
  have hNotValid : ¬ invalidSyntaxGraph.IsValidProofGraph := by
    intro hV
    have hT := (verifySyntaxFirst_correct 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic).mpr hV
    rw [hEarly.2] at hT
    cases hT
  have hSingle : verifySingle invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false := by
    rw [← verifySyntaxFirst_eq_verifySingle 2]
    exact hEarly.2
  have hPar : verifyParallel 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false := by
    rw [verifyParallel_eq_verifySingle, hSingle]
  have hLB : verifyLoadBalance 2 invalidSyntaxGraph invalidSyntaxGraph_isAcyclic = false := by
    rw [verifyLoadBalance_eq_verifySingle, hSingle]
  exact ⟨hEarly.1, hSingle, hPar, hLB, hEarly.2, hNotValid⟩

/-- Syntactically valid yet assumption-invalid 2-node acyclic graph (`main.tex:178, 316-318,
709-713`): node `0` assumes `B` (`{B} ⊢ B`), and node `1` attempts `impIntro` (`A → B`) from `[0]`
even though `A ∉ {B}` (violating Figure 1's `→I` premise constraint `Γ ∪ {A} ⊢ B`). -/
def invalidAssumptionGraph : ProofGraph Fig2Atom ℕ where
  nodeList := [0, 1]
  nodeList_nodup := by decide
  formula := fun
    | 0 => .atom .B
    | _ => .imp (.atom .A) (.atom .B)
  just := fun
    | 0 => .assume
    | _ => .impIntro
  parents := fun
    | 1 => [0]
    | _ => []
  parents_mem := by decide
  parents_outside := by
    intro n hn
    match n with
    | 0 => exact False.elim (hn (by decide))
    | 1 => exact False.elim (hn (by decide))
    | _ + 2 => rfl

/-- `invalidAssumptionGraph` is acyclic. -/
theorem invalidAssumptionGraph_isAcyclic : invalidAssumptionGraph.IsAcyclic :=
  isAcyclic_of_nat_rank invalidAssumptionGraph 2 id (by decide) (by decide)

/-- Separation between Phase 1 (`verifySyntaxAll`) and full validity: `invalidAssumptionGraph`
passes `verifySyntaxAll = true`, yet is rejected (`= false`) by all four verifiers (`Algorithms
1–4`) and satisfies `¬ IsValidProofGraph`. -/
theorem invalidAssumptionGraph_rejected :
    verifySyntaxAll 2 invalidAssumptionGraph = true ∧
      verifySingle invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false ∧
      verifyParallel 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false ∧
      verifyLoadBalance 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false ∧
      verifySyntaxFirst 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false ∧
      ¬ invalidAssumptionGraph.IsValidProofGraph := by
  have hSyn : verifySyntaxAll 2 invalidAssumptionGraph = true := by decide
  have hNotValid : ¬ invalidAssumptionGraph.IsValidProofGraph := by
    rintro ⟨Γ, hΓ⟩
    have h0 := hΓ 0 (by decide)
    have h1 := hΓ 1 (by decide)
    simp only [invalidAssumptionGraph, List.map_nil, ProofGraph.evalStep_assume,
      Option.some.injEq] at h0
    simp only [invalidAssumptionGraph, List.map_cons, List.map_nil] at h1
    rw [← h0] at h1
    simp at h1
  have hSingle : verifySingle invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false := by
    rw [Bool.eq_false_iff]
    intro hT
    exact hNotValid ((verifySingle_correct _ _).mp hT)
  have hPar : verifyParallel 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false := by
    rw [verifyParallel_eq_verifySingle, hSingle]
  have hLB :
      verifyLoadBalance 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false := by
    rw [verifyLoadBalance_eq_verifySingle, hSingle]
  have hSF :
      verifySyntaxFirst 2 invalidAssumptionGraph invalidAssumptionGraph_isAcyclic = false := by
    rw [verifySyntaxFirst_eq_verifySingle, hSingle]
  exact ⟨hSyn, hSingle, hPar, hLB, hSF, hNotValid⟩

end

end Papers.arxiv_2311_10440
