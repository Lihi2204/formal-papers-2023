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

public import Papers.arxiv_2311_10440.ProofGraph

/-!
# Proof-Graph Validity, Completeness, and Single-Threaded Verification (Theorem 1)

Formalizes declarative proof-graph validity, equivalence with sequential natural deduction (`\ND`),
Algorithm 1 (`verifySingle`), and **Theorem 1** (`verifySingle_correct`) of Oswald and Rozek
(`arXiv:2311.10440`, `main.tex:245-266, 373-455`):
- Declarative proof-graph validity (`ProofGraph.IsValidProofGraph`), canonical assumption
  propagation (`ProofGraph.canonicalAssumptions`), uniqueness of assumption assignments, and
  soundness to `\ND` and classical Boolean semantics.
- Constructive conversion of arbitrary sequential `NDProof Γ φ` trees into valid acyclic proof
  graphs (`NDProof.toValidRootedGraph`, `ndDerivable_iff_exists_validProofGraph`).
- Algorithm 1 (`verifySingle`, `main.tex:377-398`) and **Theorem 1** (`verifySingle_correct`,
  `main.tex:430-433`).
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

namespace ProofGraph

variable {α V : Type*}

/-- Declarative validity of a natural deduction proof graph (`main.tex:203-206, 257-265`): there
exists an assignment `Γ : V → Finset (Formula α)` of assumption sets to vertices such that every
step `n ∈ p.nodeList` satisfies both syntactic transformation and assumption constraints with
computed conclusion assumption set `Γ n`. -/
def IsValidProofGraph [DecidableEq α] (p : ProofGraph α V) : Prop :=
  ∃ Γ : V → Finset (Formula α),
    ∀ n ∈ p.nodeList,
      evalStep (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, Γ m))) = some (Γ n)

/-- Local step of canonical assumption propagation along incoming hyperedges. -/
def canonicalAssumptionsStep [DecidableEq α] (p : ProofGraph α V) (u : V)
    (rec : ∀ y, p.EdgeRel y u → Finset (Formula α)) : Finset (Formula α) :=
  nextAssumptions (p.just u) (p.formula u)
    ((p.parents u).attach.map (fun m => (p.formula m.1, rec m.1 m.2)))

/-- Unique canonical assumption set `Γ(n)` determined inductively by the rules on an acyclic proof
graph (`main.tex:262-265`). -/
def canonicalAssumptions [DecidableEq α] (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (n : V) :
    Finset (Formula α) :=
  WellFounded.fix hAcyc (canonicalAssumptionsStep p) n

/-- Unfolding equation for `canonicalAssumptions`. -/
theorem canonicalAssumptions_eq [DecidableEq α] (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (n : V) :
    p.canonicalAssumptions hAcyc n =
      nextAssumptions (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) := by
  have hFix : WellFounded.fix hAcyc (canonicalAssumptionsStep p) n =
      canonicalAssumptionsStep p n
        (fun y _ => WellFounded.fix hAcyc (canonicalAssumptionsStep p) y) :=
    WellFounded.fix_eq hAcyc (canonicalAssumptionsStep p) n
  change p.canonicalAssumptions hAcyc n = _
  unfold canonicalAssumptions
  rw [hFix]
  unfold canonicalAssumptionsStep
  congr 1
  simp

/-- Uniqueness of assumption assignments: any valid assumption map `Γ` on `p` coincides on
`p.nodeList` with `p.canonicalAssumptions hAcyc`. -/
theorem assumptions_eq_canonicalAssumptions [DecidableEq α] (p : ProofGraph α V)
    (hAcyc : p.IsAcyclic) {Γ : V → Finset (Formula α)}
    (hΓ : ∀ n ∈ p.nodeList,
      evalStep (p.just n) (p.formula n)
        ((p.parents n).map (fun m => (p.formula m, Γ m))) = some (Γ n)) :
    ∀ n ∈ p.nodeList, Γ n = p.canonicalAssumptions hAcyc n := by
  intro n
  refine @WellFounded.induction V p.EdgeRel hAcyc
    (fun u => u ∈ p.nodeList → Γ u = p.canonicalAssumptions hAcyc u) n ?_
  intro u ih hu
  have hMap :
      (p.parents u).map (fun m => (p.formula m, Γ m)) =
        (p.parents u).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m)) := by
    apply List.map_congr_left
    intro m hm
    rw [ih m hm (p.parents_mem u hu m hm)]
  have hEval := hΓ u hu
  rw [hMap] at hEval
  rw [p.canonicalAssumptions_eq hAcyc u, nextAssumptions_def, hEval]
  rfl

/-- Characterization of `IsValidProofGraph` on acyclic graphs via `stepValid` at
`canonicalAssumptions`. -/
theorem isValidProofGraph_iff_forall_stepValid [DecidableEq α] (p : ProofGraph α V)
    (hAcyc : p.IsAcyclic) :
    p.IsValidProofGraph ↔
      ∀ n ∈ p.nodeList,
        stepValid (p.just n) (p.formula n)
          ((p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true := by
  constructor
  · rintro ⟨Γ, hΓ⟩ n hn
    have hEq := p.assumptions_eq_canonicalAssumptions hAcyc hΓ
    have hMap :
        (p.parents n).map (fun m => (p.formula m, Γ m)) =
          (p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m)) := by
      apply List.map_congr_left
      intro m hm
      rw [hEq m (p.parents_mem n hn m hm)]
    rw [stepValid_def, ← hMap, hΓ n hn]
    rfl
  · intro hAll
    refine ⟨p.canonicalAssumptions hAcyc, ?_⟩
    intro n hn
    have hStep := hAll n hn
    rw [stepValid_def] at hStep
    rcases Option.isSome_iff_exists.mp hStep with ⟨Γn, hEval⟩
    have hCanonEq : p.canonicalAssumptions hAcyc n = Γn := by
      rw [p.canonicalAssumptions_eq hAcyc n, nextAssumptions_def, hEval]
      rfl
    rw [hCanonEq]
    exact hEval

/-- Every assumption node in a valid proof graph has 0 incoming parents (`parents n = []`). -/
theorem IsValidProofGraph.assume_parents_nil [DecidableEq α] {p : ProofGraph α V}
    (hValid : p.IsValidProofGraph) {n : V} (hn : n ∈ p.nodeList) (hAssm : p.just n = .assume) :
    p.parents n = [] := by
  rcases hValid with ⟨Γ, hΓ⟩
  have hEval := hΓ n hn
  rw [hAssm] at hEval
  cases hp : p.parents n with
  | nil => rfl
  | cons m ms =>
      rw [hp] at hEval
      simp at hEval

/-- Soundness of valid acyclic proof graphs with respect to sequential natural deduction (`\ND`):
every node `n ∈ p.nodeList` derives `p.canonicalAssumptions hAcyc n ⊢ p.formula n`. -/
theorem IsValidProofGraph.ndDerivable [DecidableEq α] {p : ProofGraph α V}
    (hValid : p.IsValidProofGraph) (hAcyc : p.IsAcyclic) {n : V} (hn : n ∈ p.nodeList) :
    NDDerivable (p.canonicalAssumptions hAcyc n) (p.formula n) := by
  rcases hValid with ⟨Γ, hΓ⟩
  have hEq := p.assumptions_eq_canonicalAssumptions hAcyc hΓ
  refine (@WellFounded.induction V p.EdgeRel hAcyc
    (fun u => u ∈ p.nodeList → NDDerivable (p.canonicalAssumptions hAcyc u) (p.formula u)) n ?_) hn
  intro u ih hu
  have hEval := hΓ u hu
  have hMap :
      (p.parents u).map (fun m => (p.formula m, Γ m)) =
        (p.parents u).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m)) := by
    apply List.map_congr_left
    intro m hm
    rw [hEq m (p.parents_mem u hu m hm)]
  rw [hMap, hEq u hu] at hEval
  apply ndDerivable_of_evalStep_eq_some hEval
  intro x hx
  rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
  exact ih m hm (p.parents_mem u hu m hm)

/-- Semantic soundness of valid acyclic proof graphs with respect to classical Boolean valuations
(`main.tex:94-95, 203-206`). -/
theorem IsValidProofGraph.entails [DecidableEq α] {p : ProofGraph α V}
    (hValid : p.IsValidProofGraph) (hAcyc : p.IsAcyclic) {n : V} (hn : n ∈ p.nodeList) :
    Entails (p.canonicalAssumptions hAcyc n) (p.formula n) :=
  (hValid.ndDerivable hAcyc hn).sound

end ProofGraph

/-! ### Completeness of Proof Graphs for Sequential `\ND` Proofs -/

/-- Bundled valid acyclic proof graph over tree addresses `List ℕ` rooted at `[]`, with increasing
address length along parent links (`m ∈ parents u → m.length = u.length + 1`). -/
structure ValidRootedGraph (α : Type*) [DecidableEq α]
    (Γ : Finset (Formula α)) (φ : Formula α) where
  /-- Underlying proof graph on tree addresses `List ℕ`. -/
  graph : ProofGraph α (List ℕ)
  /-- Root `[]` belongs to `graph.nodeList`. -/
  root_mem : [] ∈ graph.nodeList
  /-- Formula at root `[]` equals `φ`. -/
  root_formula : graph.formula [] = φ
  /-- Witnessing assumption map at each address. -/
  assump : List ℕ → Finset (Formula α)
  /-- Assumption set at root `[]` equals `Γ`. -/
  root_assump : assump [] = Γ
  /-- Every parent address has length strictly 1 greater than its target node's address. -/
  parent_len : ∀ u m, m ∈ graph.parents u → m.length = u.length + 1
  /-- Every step in `graph.nodeList` evaluates to `some (assump u)`. -/
  step_ok : ∀ u ∈ graph.nodeList,
    ProofGraph.evalStep (graph.just u) (graph.formula u)
      ((graph.parents u).map (fun m => (graph.formula m, assump m))) = some (assump u)

namespace ValidRootedGraph

variable {α : Type*} [DecidableEq α]

/-- Every `ValidRootedGraph` is acyclic because parent addresses strictly increase in length. -/
theorem isAcyclic {Γ : Finset (Formula α)} {φ : Formula α} (G : ValidRootedGraph α Γ φ) :
    G.graph.IsAcyclic := by
  rw [ProofGraph.isAcyclic_iff_hasNoCycle]
  intro v hCyc
  have hGrow : ∀ {u w : List ℕ}, Relation.TransGen G.graph.EdgeRel u w → w.length < u.length := by
    intro u w hTr
    induction hTr with
    | single hE =>
        have hEq := G.parent_len _ _ hE
        omega
    | tail _ hE ih =>
        have hEq := G.parent_len _ _ hE
        omega
  have hSelf := hGrow hCyc
  omega

/-- Every `ValidRootedGraph` satisfies `IsValidProofGraph` with canonical root assumptions `Γ`. -/
theorem isValid {Γ : Finset (Formula α)} {φ : Formula α} (G : ValidRootedGraph α Γ φ) :
    G.graph.IsValidProofGraph ∧
      G.graph.canonicalAssumptions G.isAcyclic [] = Γ := by
  refine ⟨⟨G.assump, G.step_ok⟩, ?_⟩
  have hEq := G.graph.assumptions_eq_canonicalAssumptions G.isAcyclic G.step_ok [] G.root_mem
  rw [← hEq, G.root_assump]

/-- Single-node assumption proof graph for `{φ} ⊢ φ`. -/
def ofAssume (φ : Formula α) : ValidRootedGraph α {φ} φ where
  graph := {
    nodeList := [[]]
    nodeList_nodup := by simp
    formula := fun _ => φ
    just := fun _ => .assume
    parents := fun _ => []
    parents_mem := by intro _ _ _ hm; cases hm
    parents_outside := by intro _ _; rfl
  }
  root_mem := List.mem_cons_self ..
  root_formula := rfl
  assump := fun _ => {φ}
  root_assump := rfl
  parent_len := by intro _ _ hm; cases hm
  step_ok := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    rfl

/-- Unary rule combinator grafting one child `ValidRootedGraph` under `[0]`. -/
def graftUnary {Γ₀ Γ : Finset (Formula α)} {φ₀ φ : Formula α}
    (r : NDRule) (G₀ : ValidRootedGraph α Γ₀ φ₀)
    (hRoot : ProofGraph.evalStep r φ [(φ₀, Γ₀)] = some Γ) :
    ValidRootedGraph α Γ φ where
  graph := {
    nodeList := [] :: G₀.graph.nodeList.map (0 :: ·)
    nodeList_nodup := by
      rw [List.nodup_cons]
      exact ⟨by simp, G₀.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)⟩
    formula := fun pos => match pos with | [] => φ | 0 :: rest => G₀.graph.formula rest | _ => φ
    just := fun pos => match pos with | [] => r | 0 :: rest => G₀.graph.just rest | _ => .assume
    parents := fun pos =>
      match pos with
      | [] => [[0]]
      | 0 :: rest => (G₀.graph.parents rest).map (0 :: ·)
      | _ => []
    parents_mem := by
      intro n hn m hm
      cases n with
      | nil =>
          simp only [List.mem_singleton] at hm
          subst hm
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem G₀.root_mem)
      | cons k rest =>
          rcases k with _ | k
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map] at hn
            rcases hn with ⟨a, ha, hEq⟩
            have hrest : rest ∈ G₀.graph.nodeList := (List.cons.inj hEq).2 ▸ ha
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _
              (List.mem_map_of_mem (G₀.graph.parents_mem rest hrest w hw))
          · cases hm
    parents_outside := by
      intro n hnOut
      cases n with
      | nil => exact False.elim (hnOut (List.mem_cons_self ..))
      | cons k rest =>
          rcases k with _ | k
          · have hrest : rest ∉ G₀.graph.nodeList :=
              fun hr => hnOut (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))
            simp [G₀.graph.parents_outside rest hrest]
          · rfl
  }
  root_mem := List.mem_cons_self ..
  root_formula := rfl
  assump := fun pos => match pos with | [] => Γ | 0 :: rest => G₀.assump rest | _ => ∅
  root_assump := rfl
  parent_len := by
    intro u m hm
    cases u with
    | nil =>
        simp only [List.mem_singleton] at hm
        subst hm
        rfl
    | cons k rest =>
        rcases k with _ | k
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₀.parent_len rest w hw
          simp [h]
        · cases hm
  step_ok := by
    intro u hu
    cases u with
    | nil =>
        simpa [G₀.root_formula, G₀.root_assump] using hRoot
    | cons k rest =>
        rcases k with _ | k
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map] at hu
          rcases hu with ⟨a, ha, hEq⟩
          have hrest : rest ∈ G₀.graph.nodeList := (List.cons.inj hEq).2 ▸ ha
          simpa [List.map_map, Function.comp_def] using G₀.step_ok rest hrest
        · simp at hu

/-- Binary rule combinator grafting two child `ValidRootedGraph`s under `[0]` and `[1]`. -/
def graftBinary {Γ₀ Γ₁ Γ : Finset (Formula α)} {φ₀ φ₁ φ : Formula α}
    (r : NDRule) (G₀ : ValidRootedGraph α Γ₀ φ₀) (G₁ : ValidRootedGraph α Γ₁ φ₁)
    (hRoot : ProofGraph.evalStep r φ [(φ₀, Γ₀), (φ₁, Γ₁)] = some Γ) :
    ValidRootedGraph α Γ φ where
  graph := {
    nodeList := [] :: (G₀.graph.nodeList.map (0 :: ·) ++ G₁.graph.nodeList.map (1 :: ·))
    nodeList_nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
      · exact G₀.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)
      · exact G₁.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)
      · intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        cases hxy
    formula := fun pos =>
      match pos with
      | [] => φ
      | 0 :: rest => G₀.graph.formula rest
      | 1 :: rest => G₁.graph.formula rest
      | _ => φ
    just := fun pos =>
      match pos with
      | [] => r
      | 0 :: rest => G₀.graph.just rest
      | 1 :: rest => G₁.graph.just rest
      | _ => .assume
    parents := fun pos =>
      match pos with
      | [] => [[0], [1]]
      | 0 :: rest => (G₀.graph.parents rest).map (0 :: ·)
      | 1 :: rest => (G₁.graph.parents rest).map (1 :: ·)
      | _ => []
    parents_mem := by
      intro n hn m hm
      cases n with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map_of_mem G₀.root_mem))
          · exact List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_map_of_mem G₁.root_mem))
      | cons k rest =>
          rcases k with _ | _ | k
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append,
              List.mem_map] at hn
            have hrest : rest ∈ G₀.graph.nodeList := by
              rcases hn with ⟨a, ha, hEq⟩ | ⟨a, _, hEq⟩
              · exact (List.cons.inj hEq).2 ▸ ha
              · cases hEq
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map_of_mem (G₀.graph.parents_mem rest hrest w hw)))
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append,
              List.mem_map] at hn
            have hrest : rest ∈ G₁.graph.nodeList := by
              rcases hn with ⟨a, _, hEq⟩ | ⟨a, ha, hEq⟩
              · cases hEq
              · exact (List.cons.inj hEq).2 ▸ ha
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_map_of_mem (G₁.graph.parents_mem rest hrest w hw)))
          · cases hm
    parents_outside := by
      intro n hnOut
      cases n with
      | nil => exact False.elim (hnOut (List.mem_cons_self ..))
      | cons k rest =>
          rcases k with _ | _ | k
          · have hrest : rest ∉ G₀.graph.nodeList := fun hr =>
              hnOut (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
            simp [G₀.graph.parents_outside rest hrest]
          · have hrest : rest ∉ G₁.graph.nodeList := fun hr =>
              hnOut (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
            simp [G₁.graph.parents_outside rest hrest]
          · rfl
  }
  root_mem := List.mem_cons_self ..
  root_formula := rfl
  assump := fun pos =>
    match pos with
    | [] => Γ
    | 0 :: rest => G₀.assump rest
    | 1 :: rest => G₁.assump rest
    | _ => ∅
  root_assump := rfl
  parent_len := by
    intro u m hm
    cases u with
    | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> rfl
    | cons k rest =>
        rcases k with _ | _ | k
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₀.parent_len rest w hw
          simp [h]
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₁.parent_len rest w hw
          simp [h]
        · cases hm
  step_ok := by
    intro u hu
    cases u with
    | nil =>
        simpa [G₀.root_formula, G₀.root_assump, G₁.root_formula, G₁.root_assump] using hRoot
    | cons k rest =>
        rcases k with _ | _ | k
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at hu
          have hrest : rest ∈ G₀.graph.nodeList := by
            rcases hu with ⟨a, ha, hEq⟩ | ⟨a, _, hEq⟩
            · exact (List.cons.inj hEq).2 ▸ ha
            · cases hEq
          simpa [List.map_map, Function.comp_def] using G₀.step_ok rest hrest
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at hu
          have hrest : rest ∈ G₁.graph.nodeList := by
            rcases hu with ⟨a, _, hEq⟩ | ⟨a, ha, hEq⟩
            · cases hEq
            · exact (List.cons.inj hEq).2 ▸ ha
          simpa [List.map_map, Function.comp_def] using G₁.step_ok rest hrest
        · simp at hu

/-- Ternary rule combinator grafting three child `ValidRootedGraph`s under `[0]`, `[1]`, `[2]`. -/
def graftTernary {Γ₀ Γ₁ Γ₂ Γ : Finset (Formula α)} {φ₀ φ₁ φ₂ φ : Formula α}
    (r : NDRule) (G₀ : ValidRootedGraph α Γ₀ φ₀)
    (G₁ : ValidRootedGraph α Γ₁ φ₁) (G₂ : ValidRootedGraph α Γ₂ φ₂)
    (hRoot : ProofGraph.evalStep r φ [(φ₀, Γ₀), (φ₁, Γ₁), (φ₂, Γ₂)] = some Γ) :
    ValidRootedGraph α Γ φ where
  graph := {
    nodeList :=
      [] :: (G₀.graph.nodeList.map (0 :: ·) ++
        G₁.graph.nodeList.map (1 :: ·) ++ G₂.graph.nodeList.map (2 :: ·))
    nodeList_nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp, List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · exact G₀.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)
      · exact G₁.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)
      · intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        cases hxy
      · exact G₂.graph.nodeList_nodup.map (fun _ _ h => (List.cons.inj h).2)
      · intro x hx y hy hxy
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        rcases List.mem_append.mp hx with hx₀ | hx₁
        · rcases List.mem_map.mp hx₀ with ⟨a, _, rfl⟩
          cases hxy
        · rcases List.mem_map.mp hx₁ with ⟨a, _, rfl⟩
          cases hxy
    formula := fun pos =>
      match pos with
      | [] => φ
      | 0 :: rest => G₀.graph.formula rest
      | 1 :: rest => G₁.graph.formula rest
      | 2 :: rest => G₂.graph.formula rest
      | _ => φ
    just := fun pos =>
      match pos with
      | [] => r
      | 0 :: rest => G₀.graph.just rest
      | 1 :: rest => G₁.graph.just rest
      | 2 :: rest => G₂.graph.just rest
      | _ => .assume
    parents := fun pos =>
      match pos with
      | [] => [[0], [1], [2]]
      | 0 :: rest => (G₀.graph.parents rest).map (0 :: ·)
      | 1 :: rest => (G₁.graph.parents rest).map (1 :: ·)
      | 2 :: rest => (G₂.graph.parents rest).map (2 :: ·)
      | _ => []
    parents_mem := by
      intro n hn m hm
      cases n with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map_of_mem G₀.root_mem)))
          · exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map_of_mem G₁.root_mem)))
          · exact List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_map_of_mem G₂.root_mem))
      | cons k rest =>
          rcases k with _ | _ | _ | k
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append,
              List.mem_map] at hn
            have hrest : rest ∈ G₀.graph.nodeList := by
              rcases hn with (⟨a, ha, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, _, hEq⟩
              · exact (List.cons.inj hEq).2 ▸ ha
              · cases hEq
              · cases hEq
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_left _
                (List.mem_map_of_mem (G₀.graph.parents_mem rest hrest w hw))))
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append,
              List.mem_map] at hn
            have hrest : rest ∈ G₁.graph.nodeList := by
              rcases hn with (⟨a, _, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, _, hEq⟩
              · cases hEq
              · exact (List.cons.inj hEq).2 ▸ ha
              · cases hEq
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_right _
                (List.mem_map_of_mem (G₁.graph.parents_mem rest hrest w hw))))
          · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append,
              List.mem_map] at hn
            have hrest : rest ∈ G₂.graph.nodeList := by
              rcases hn with (⟨a, _, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, ha, hEq⟩
              · cases hEq
              · cases hEq
              · exact (List.cons.inj hEq).2 ▸ ha
            rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
            exact List.mem_cons_of_mem _
              (List.mem_append_right _
                (List.mem_map_of_mem (G₂.graph.parents_mem rest hrest w hw)))
          · cases hm
    parents_outside := by
      intro n hnOut
      cases n with
      | nil => exact False.elim (hnOut (List.mem_cons_self ..))
      | cons k rest =>
          rcases k with _ | _ | _ | k
          · have hrest : rest ∉ G₀.graph.nodeList := fun hr =>
              hnOut (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_map_of_mem hr))))
            simp [G₀.graph.parents_outside rest hrest]
          · have hrest : rest ∉ G₁.graph.nodeList := fun hr =>
              hnOut (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_map_of_mem hr))))
            simp [G₁.graph.parents_outside rest hrest]
          · have hrest : rest ∉ G₂.graph.nodeList := fun hr =>
              hnOut (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_map_of_mem hr)))
            simp [G₂.graph.parents_outside rest hrest]
          · rfl
  }
  root_mem := List.mem_cons_self ..
  root_formula := rfl
  assump := fun pos =>
    match pos with
    | [] => Γ
    | 0 :: rest => G₀.assump rest
    | 1 :: rest => G₁.assump rest
    | 2 :: rest => G₂.assump rest
    | _ => ∅
  root_assump := rfl
  parent_len := by
    intro u m hm
    cases u with
    | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> rfl
    | cons k rest =>
        rcases k with _ | _ | _ | k
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₀.parent_len rest w hw
          simp [h]
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₁.parent_len rest w hw
          simp [h]
        · rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
          have h := G₂.parent_len rest w hw
          simp [h]
        · cases hm
  step_ok := by
    intro u hu
    cases u with
    | nil =>
        simpa [G₀.root_formula, G₀.root_assump, G₁.root_formula, G₁.root_assump,
          G₂.root_formula, G₂.root_assump] using hRoot
    | cons k rest =>
        rcases k with _ | _ | _ | k
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at hu
          have hrest : rest ∈ G₀.graph.nodeList := by
            rcases hu with (⟨a, ha, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, _, hEq⟩
            · exact (List.cons.inj hEq).2 ▸ ha
            · cases hEq
            · cases hEq
          simpa [List.map_map, Function.comp_def] using G₀.step_ok rest hrest
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at hu
          have hrest : rest ∈ G₁.graph.nodeList := by
            rcases hu with (⟨a, _, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, _, hEq⟩
            · cases hEq
            · exact (List.cons.inj hEq).2 ▸ ha
            · cases hEq
          simpa [List.map_map, Function.comp_def] using G₁.step_ok rest hrest
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map] at hu
          have hrest : rest ∈ G₂.graph.nodeList := by
            rcases hu with (⟨a, _, hEq⟩ | ⟨a, _, hEq⟩) | ⟨a, ha, hEq⟩
            · cases hEq
            · cases hEq
            · exact (List.cons.inj hEq).2 ▸ ha
          simpa [List.map_map, Function.comp_def] using G₂.step_ok rest hrest
        · simp at hu

end ValidRootedGraph

/-- Structural conversion of any sequential `NDProof Γ φ` derivation tree into a bundled valid
acyclic proof graph (`main.tex:257-259`, Figure 4). -/
def NDProof.toValidRootedGraph {α : Type*} [DecidableEq α] :
    {Γ : Finset (Formula α)} → {φ : Formula α} → NDProof Γ φ → ValidRootedGraph α Γ φ
  | _, _, .assume φ => ValidRootedGraph.ofAssume φ
  | _, _, .conjIntro d₁ d₂ =>
      ValidRootedGraph.graftBinary .conjIntro d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .conjElimLeft d₀ =>
      ValidRootedGraph.graftUnary .conjElimLeft d₀.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .conjElimRight d₀ =>
      ValidRootedGraph.graftUnary .conjElimRight d₀.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .disjIntroLeft _ d₀ =>
      ValidRootedGraph.graftUnary .disjIntroLeft d₀.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .disjIntroRight _ d₀ =>
      ValidRootedGraph.graftUnary .disjIntroRight d₀.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .disjElim d₀ d₁ d₂ hψ hφ =>
      ValidRootedGraph.graftTernary .disjElim d₀.toValidRootedGraph d₁.toValidRootedGraph
        d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep, ProofGraph.evalDisjElimTriple, hψ, hφ])
  | _, _, .impIntro d₀ hφ =>
      ValidRootedGraph.graftUnary .impIntro d₀.toValidRootedGraph
        (by simp [ProofGraph.evalStep, hφ])
  | _, _, .impElim d₁ d₂ =>
      ValidRootedGraph.graftBinary .impElim d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .negIntro d₁ d₂ hφ =>
      ValidRootedGraph.graftBinary .negIntro d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep, hφ])
  | _, _, .negElim d₁ d₂ hnφ =>
      ValidRootedGraph.graftBinary .negElim d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep, hnφ])
  | _, _, .iffIntro d₁ d₂ hφ hψ =>
      ValidRootedGraph.graftBinary .iffIntro d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep, hφ, hψ])
  | _, _, .iffElimLeft d₁ d₂ =>
      ValidRootedGraph.graftBinary .iffElimLeft d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep])
  | _, _, .iffElimRight d₁ d₂ =>
      ValidRootedGraph.graftBinary .iffElimRight d₁.toValidRootedGraph d₂.toValidRootedGraph
        (by simp [ProofGraph.evalStep])

/-- Exact soundness and completeness equivalence between sequential `\ND` derivability and valid
acyclic proof graphs (`main.tex:245-266, 431-433`). -/
theorem ndDerivable_iff_exists_validProofGraph {α : Type*} [DecidableEq α]
    (Γ : Finset (Formula α)) (φ : Formula α) :
    NDDerivable Γ φ ↔
      ∃ (p : ProofGraph α (List ℕ)) (hAcyc : p.IsAcyclic) (root : List ℕ),
        root ∈ p.nodeList ∧ p.IsValidProofGraph ∧
          p.formula root = φ ∧ p.canonicalAssumptions hAcyc root = Γ := by
  constructor
  · rintro ⟨d⟩
    let G := d.toValidRootedGraph
    exact ⟨G.graph, G.isAcyclic, [], G.root_mem, G.isValid.1, G.root_formula, G.isValid.2⟩
  · rintro ⟨p, hAcyc, root, hroot, hValid, rfl, rfl⟩
    exact hValid.ndDerivable hAcyc hroot

/-! ### Algorithm 1: Single-Threaded Verification and Theorem 1 (`main.tex:373-455`) -/

/-- Global assumption table mapping verified node IDs to their computed assumption sets
(`assumptions`, `main.tex:337, 350, 382`). -/
abbrev AssumpMap (α V : Type*) := V → Option (Finset (Formula α))

/-- Initial empty assumption map (`Initialize assumptions to be empty`, `main.tex:382`). -/
def emptyAssumpMap {α V : Type*} : AssumpMap α V :=
  fun _ => none

@[simp]
theorem emptyAssumpMap_apply {α V : Type*} (u : V) :
    emptyAssumpMap (α := α) u = none :=
  rfl

/-- Looks up `(formula m, assumptions(m))` for each parent `m ∈ ps` (`ruleInfo`, `main.tex:388`).
Returns `none` if any parent has not yet had its assumptions computed. -/
def lookupParents {α V : Type*} (formula : V → Formula α) (assump : AssumpMap α V) :
    List V → Option (List (Formula α × Finset (Formula α)))
  | [] => some []
  | m :: ms =>
      match assump m, lookupParents formula assump ms with
      | some Am, some rest => some ((formula m, Am) :: rest)
      | _, _ => none

@[simp]
theorem lookupParents_nil {α V : Type*} (formula : V → Formula α) (assump : AssumpMap α V) :
    lookupParents formula assump [] = some [] :=
  rfl

@[simp]
theorem lookupParents_cons {α V : Type*} (formula : V → Formula α) (assump : AssumpMap α V)
    (m : V) (ms : List V) :
    lookupParents formula assump (m :: ms) =
      match assump m, lookupParents formula assump ms with
      | some Am, some rest => some ((formula m, Am) :: rest)
      | _, _ => none :=
  rfl

theorem lookupParents_eq_some_of_forall {α V : Type*} (formula : V → Formula α)
    (assump : AssumpMap α V) (Γ : V → Finset (Formula α)) :
    ∀ (ps : List V), (∀ m ∈ ps, assump m = some (Γ m)) →
      lookupParents formula assump ps = some (ps.map (fun m => (formula m, Γ m)))
  | [], _ => rfl
  | m :: ms, h => by
      have hm : assump m = some (Γ m) := h m (List.mem_cons_self ..)
      have hms := lookupParents_eq_some_of_forall formula assump Γ ms
        (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp [lookupParents, hm, hms]

/-- Single-node evaluation and assumption update in Algorithm 1 (`main.tex:387-392`). -/
def verifySingleStep {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (assump : AssumpMap α V) (n : V) : Option (AssumpMap α V) :=
  match lookupParents p.formula assump (p.parents n) with
  | none => none
  | some ruleInfo =>
      match ProofGraph.evalStep (p.just n) (p.formula n) ruleInfo with
      | none => none
      | some Γn => some (Function.update assump n (some Γn))

/-- Sequential inner loop over `layerNodes` in Algorithm 1 (`main.tex:386-393`). -/
def verifySingleLayer {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) : Option (AssumpMap α V) → List V → Option (AssumpMap α V)
  | none, _ => none
  | some assump, [] => some assump
  | some assump, n :: ns => verifySingleLayer p (verifySingleStep p assump n) ns

/-- Sequential outer loop over `layerMap` in Algorithm 1 (`main.tex:385-394`). -/
def verifySingleLayers {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) : Option (AssumpMap α V) → List (List V) → Option (AssumpMap α V)
  | state, [] => state
  | state, layerNodes :: rest => verifySingleLayers p (verifySingleLayer p state layerNodes) rest

/-- **Algorithm 1** (`Single-Threaded Algorithm`, `VERIFY(p)`, `main.tex:377-398`): computes
`layerMap` via Equation (1) and sequentially verifies each layer, maintaining `assumptions`. -/
def verifySingle {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : Bool :=
  (verifySingleLayers p (some emptyAssumpMap) (p.layerMap hAcyc)).isSome

private theorem verifySingleLayer_none {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (ns : List V) :
    verifySingleLayer p none ns = none := by
  cases ns <;> rfl

private theorem verifySingleLayers_none {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (layers : List (List V)) :
    verifySingleLayers p none layers = none := by
  induction layers with
  | nil => rfl
  | cons l ls ih =>
      simp only [verifySingleLayers, verifySingleLayer_none]
      exact ih

private theorem verifySingleLayers_append {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (state : Option (AssumpMap α V)) (l₁ l₂ : List (List V)) :
    verifySingleLayers p state (l₁ ++ l₂) =
      verifySingleLayers p (verifySingleLayers p state l₁) l₂ := by
  induction l₁ generalizing state with
  | nil => rfl
  | cons l ls ih => exact ih (verifySingleLayer p state l)

private theorem verifySingleStep_assume_nonempty_parents {α V : Type*}
    [DecidableEq α] [DecidableEq V] (p : ProofGraph α V) (assump : AssumpMap α V)
    {n : V} (hAssm : p.just n = .assume) (hNe : p.parents n ≠ []) :
    verifySingleStep p assump n = none := by
  unfold verifySingleStep
  cases hp : p.parents n with
  | nil => exact False.elim (hNe hp)
  | cons m ms =>
      simp only [lookupParents]
      cases assump m with
      | none => rfl
      | some Am =>
          cases lookupParents p.formula assump ms with
          | none => rfl
          | some rest => simp [hAssm]

private theorem verifySingleLayer_eq_none_of_bad_assume {α V : Type*}
    [DecidableEq α] [DecidableEq V] (p : ProofGraph α V) :
    ∀ (ns : List V) (state : Option (AssumpMap α V)) {u : V},
      u ∈ ns → p.just u = .assume → p.parents u ≠ [] →
      verifySingleLayer p state ns = none
  | [], _, _, hu, _, _ => by cases hu
  | _ :: _, none, _, _, _, _ => rfl
  | n :: ns, some assump, u, hu, hAssm, hNe => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp only [verifySingleLayer,
          verifySingleStep_assume_nonempty_parents p assump hAssm hNe,
          verifySingleLayer_none]
      · simp only [verifySingleLayer]
        exact verifySingleLayer_eq_none_of_bad_assume p ns (verifySingleStep p assump n)
          hmem hAssm hNe

private theorem verifySingleLayer_invariant {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = []) (k : ℕ) :
    ∀ (ns : List V) (assump : AssumpMap α V),
      ns.Nodup →
      (∀ n ∈ ns, n ∈ p.nodeList ∧ p.layer hAcyc n = k) →
      (∀ u ∈ p.nodeList, p.layer hAcyc u < k →
        assump u = some (p.canonicalAssumptions hAcyc u)) →
      ((verifySingleLayer p (some assump) ns).isSome = true ↔
        ∀ n ∈ ns,
          ProofGraph.stepValid (p.just n) (p.formula n)
            ((p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true) ∧
      (∀ assump', verifySingleLayer p (some assump) ns = some assump' →
        (∀ n ∈ ns, assump' n = some (p.canonicalAssumptions hAcyc n)) ∧
        (∀ u, u ∉ ns → assump' u = assump u))
  | [], assump, _, _, _ => by
      refine ⟨by simp [verifySingleLayer], ?_⟩
      intro assump' hEq
      simp only [verifySingleLayer, Option.some.injEq] at hEq
      subst hEq
      exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | n :: ns, assump, hNodup, hLayer, hPrior => by
      rw [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hnNotMem, hNsNodup⟩
      have hnMem : n ∈ p.nodeList ∧ p.layer hAcyc n = k := hLayer n (List.mem_cons_self ..)
      have hParentsLt : ∀ m ∈ p.parents n,
          assump m = some (p.canonicalAssumptions hAcyc m) := by
        intro m hm
        have hmNode : m ∈ p.nodeList := p.parents_mem n hnMem.1 m hm
        have hlt : p.layer hAcyc m < k := by
          by_cases hA : p.just n = .assume
          · rw [hAssmArity n hnMem.1 hA] at hm
            cases hm
          · rw [← hnMem.2]
            exact p.layer_lt_of_mem_parents hAcyc hA hm
        exact hPrior m hmNode hlt
      have hLook := lookupParents_eq_some_of_forall p.formula assump
        (p.canonicalAssumptions hAcyc) (p.parents n) hParentsLt
      cases hEval : ProofGraph.evalStep (p.just n) (p.formula n)
          ((p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) with
      | none =>
          have hStepNone : verifySingleStep p assump n = none := by
            simp [verifySingleStep, hLook, hEval]
          refine ⟨?_, ?_⟩
          · simp only [verifySingleLayer, hStepNone, verifySingleLayer_none, Option.isSome_none,
              Bool.false_eq_true, false_iff, not_forall]
            exact ⟨n, List.mem_cons_self .., by simp [ProofGraph.stepValid_def, hEval]⟩
          · intro assump' hEq
            simp [verifySingleLayer, hStepNone, verifySingleLayer_none] at hEq
      | some Γn =>
          have hΓn : Γn = p.canonicalAssumptions hAcyc n := by
            rw [p.canonicalAssumptions_eq hAcyc n, ProofGraph.nextAssumptions_def, hEval]
            rfl
          subst hΓn
          let assump₁ := Function.update assump n (some (p.canonicalAssumptions hAcyc n))
          have hStepSome : verifySingleStep p assump n = some assump₁ := by
            simp [verifySingleStep, hLook, hEval, assump₁]
          have hPrior₁ : ∀ u ∈ p.nodeList, p.layer hAcyc u < k →
              assump₁ u = some (p.canonicalAssumptions hAcyc u) := by
            intro u hu hlt
            have hun : u ≠ n := by
              intro hEq
              subst hEq
              omega
            simp only [assump₁, Function.update_of_ne hun]
            exact hPrior u hu hlt
          have ih := verifySingleLayer_invariant p hAcyc hAssmArity k ns assump₁ hNsNodup
            (fun u hu => hLayer u (List.mem_cons_of_mem _ hu)) hPrior₁
          refine ⟨?_, ?_⟩
          · simp only [verifySingleLayer, hStepSome, ih.1]
            constructor
            · intro hRest m hm
              rcases List.mem_cons.mp hm with rfl | hmNs
              · simp [ProofGraph.stepValid_def, hEval]
              · exact hRest m hmNs
            · intro hAll m hmNs
              exact hAll m (List.mem_cons_of_mem _ hmNs)
          · intro assump' hEq
            simp only [verifySingleLayer, hStepSome] at hEq
            have hPost := ih.2 assump' hEq
            refine ⟨?_, ?_⟩
            · intro m hm
              rcases List.mem_cons.mp hm with rfl | hmNs
              · rw [hPost.2 m hnNotMem]
                simp [assump₁]
              · exact hPost.1 m hmNs
            · intro u hu
              have huNe : u ≠ n := fun hEq => hu (hEq ▸ List.mem_cons_self ..)
              have huNs : u ∉ ns := fun hMem => hu (List.mem_cons_of_mem _ hMem)
              rw [hPost.2 u huNs]
              simp [assump₁, Function.update_of_ne huNe]

private theorem verifySingleLayers_prefix_invariant {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = []) :
    ∀ (K : ℕ),
      ((verifySingleLayers p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc))).isSome = true ↔
        ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
          ProofGraph.stepValid (p.just u) (p.formula u)
            ((p.parents u).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true) ∧
      (∀ assump,
        verifySingleLayers p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc)) = some assump →
        ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
          assump u = some (p.canonicalAssumptions hAcyc u))
  | 0 => by
      refine ⟨by simp [verifySingleLayers], ?_⟩
      intro _ _ _ _ hlt
      omega
  | K + 1 => by
      rcases verifySingleLayers_prefix_invariant p hAcyc hAssmArity K with ⟨ihiff, ihstate⟩
      rw [List.range_succ, List.map_append, verifySingleLayers_append]
      cases hPrev : verifySingleLayers p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc)) with
      | none =>
          have hNotPrev : ¬ ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
              ProofGraph.stepValid (p.just u) (p.formula u)
                ((p.parents u).map
                  (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true := by
            intro hAll
            have hSome := ihiff.mpr hAll
            rw [hPrev] at hSome
            cases hSome
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, verifySingleLayers, verifySingleLayer_none,
              Option.isSome_none, Bool.false_eq_true, false_iff]
            intro hAll
            exact hNotPrev (fun u hu hlt => hAll u hu (Nat.lt_succ_of_lt hlt))
          · intro assump hEq
            simp [verifySingleLayers, verifySingleLayer_none] at hEq
      | some assumpK =>
          have hPrevOk : ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
              ProofGraph.stepValid (p.just u) (p.formula u)
                ((p.parents u).map
                  (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true :=
            ihiff.mp (by rw [hPrev]; rfl)
          have hPriorK := ihstate assumpK hPrev
          have hLay := verifySingleLayer_invariant p hAcyc hAssmArity K
            (p.layerNodesList hAcyc K) assumpK (p.layerNodesList_nodup hAcyc K)
            (fun n hn => (p.mem_layerNodesList_iff hAcyc K n).mp hn) hPriorK
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, verifySingleLayers, hLay.1]
            constructor
            · intro hK u hu hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltK | hEqK
              · exact hPrevOk u hu hltK
              · exact hK u ((p.mem_layerNodesList_iff hAcyc K u).mpr ⟨hu, hEqK⟩)
            · intro hAll n hn
              rcases (p.mem_layerNodesList_iff hAcyc K n).mp hn with ⟨hnNode, hnEq⟩
              exact hAll n hnNode (by omega)
          · intro assumpNext hEq u hu hlt
            simp only [List.map_cons, List.map_nil, verifySingleLayers] at hEq
            have hPost := hLay.2 assumpNext hEq
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltK | hEqK
            · have hNotInK : u ∉ p.layerNodesList hAcyc K := by
                intro hMem
                have hEq := ((p.mem_layerNodesList_iff hAcyc K u).mp hMem).2
                omega
              rw [hPost.2 u hNotInK]
              exact hPriorK u hu hltK
            · exact hPost.1 u ((p.mem_layerNodesList_iff hAcyc K u).mpr ⟨hu, hEqK⟩)

/-- **Theorem 1** (`main.tex:430-433`): For every finite acyclic proof graph `p`, the
single-threaded verification algorithm `verifySingle p hAcyc` returns `true` if and only if `p` is
a valid natural deduction proof graph (`p.IsValidProofGraph`). -/
theorem verifySingle_correct {α V : Type*} [DecidableEq α] [DecidableEq V]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifySingle p hAcyc = true ↔ p.IsValidProofGraph := by
  by_cases hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = []
  · unfold verifySingle
    rw [ProofGraph.layerMap_def]
    rw [(verifySingleLayers_prefix_invariant p hAcyc hAssmArity (p.numLayers hAcyc)).1]
    rw [p.isValidProofGraph_iff_forall_stepValid hAcyc]
    constructor
    · intro h u hu
      exact h u hu (p.layer_lt_numLayers hAcyc hu)
    · intro h u hu _
      exact h u hu
  · have hEx : ∃ u ∈ p.nodeList, p.just u = .assume ∧ p.parents u ≠ [] := by
      by_contra hNo
      apply hAssmArity
      intro u hu hA
      by_contra hNe
      exact hNo ⟨u, hu, hA, hNe⟩
    rcases hEx with ⟨u, hu, hA, hNe⟩
    have huL0 : u ∈ p.layerNodesList hAcyc 0 :=
      (p.mem_layerNodesList_iff hAcyc 0 u).mpr ⟨hu, p.layer_of_assume hAcyc hA⟩
    have hPos : 0 < p.numLayers hAcyc := by
      have hlt := p.layer_lt_numLayers hAcyc hu
      omega
    have hRange : ∃ rest, List.range (p.numLayers hAcyc) = 0 :: rest := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
      rw [hm, List.range_succ_eq_map]
      exact ⟨_, rfl⟩
    rcases hRange with ⟨rest, hRest⟩
    have hFalse : verifySingle p hAcyc = false := by
      unfold verifySingle
      rw [ProofGraph.layerMap_def, hRest, List.map_cons, verifySingleLayers]
      rw [verifySingleLayer_eq_none_of_bad_assume p (p.layerNodesList hAcyc 0)
        (some emptyAssumpMap) huL0 hA hNe]
      rw [verifySingleLayers_none]
      rfl
    rw [hFalse]
    simp only [Bool.false_eq_true, false_iff]
    intro hValid
    exact hNe (hValid.assume_parents_nil hu hA)

end

end Papers.arxiv_2311_10440
