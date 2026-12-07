module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Brosse, Oscar Defrain, Kazuhiro
   Kurita, Vincent Limouzy, Takeaki Uno, Kunihiro Wasa, "On the hardness of inclusion-wise
   minimal separators enumeration", arXiv:2308.15444 (v2), https://arxiv.org/abs/2308.15444v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2308_15444.Preliminaries

/-!
# The 3-CNF Reduction Graph and Satisfiability Equivalence for Inclusion-wise Minimal Separators

This module formalizes the polynomial-size graph construction $G(\Phi)$ from a 3-CNF formula $\Phi$
and the two-way equivalence between the satisfiability of $\Phi$ and the existence of an
inclusion-wise minimal separator of size at least $4$ in $G(\Phi)$, from Section 3 of Brosse,
Defrain, Kurita, Limouzy, Uno, and Wasa, *On the hardness of inclusion-wise minimal separators
enumeration* (`arXiv:2308.15444v2`).

## Main declarations

- `Papers.arxiv_2308_15444.clauseLiteral`, `Papers.arxiv_2308_15444.litVar`,
  `Papers.arxiv_2308_15444.litPol`,
  `Papers.arxiv_2308_15444.clause_satisfies_iff_exists_fin3`,
  `Papers.arxiv_2308_15444.isSatisfiable_iff_forall_fin`
- `Papers.arxiv_2308_15444.IsConflictingPair`, `Papers.arxiv_2308_15444.ConflictPair`,
  `Papers.arxiv_2308_15444.ReductionVert`, `Papers.arxiv_2308_15444.abSet`,
  `Papers.arxiv_2308_15444.V1Set`, `Papers.arxiv_2308_15444.V2Set`,
  `Papers.arxiv_2308_15444.V3Set`, `Papers.arxiv_2308_15444.middleVerts`,
  `Papers.arxiv_2308_15444.coreSepCandidates`,
  `Papers.arxiv_2308_15444.ncard_V1Set`, `Papers.arxiv_2308_15444.ncard_V2Set_le`,
  `Papers.arxiv_2308_15444.ncard_V3Set`
- `Papers.arxiv_2308_15444.reductionGraph`,
  `Papers.arxiv_2308_15444.instDecidableRelReductionGraphAdj`,
  `Papers.arxiv_2308_15444.reductionGraph_connected`
- `Papers.arxiv_2308_15444.isSeparator_singleton_of_hasPendant`,
  `Papers.arxiv_2308_15444.subset_coreSepCandidates_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.not_u_and_w_mem_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.not_conflictPair_mem_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.not_neighborSet_c_subset_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.isVertexSep_a_b_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.isMinVertexSep_a_b_of_isInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.lemma_sep`
- `Papers.arxiv_2308_15444.trueVerts`, `Papers.arxiv_2308_15444.falseVerts`,
  `Papers.arxiv_2308_15444.IsTraversableClause`,
  `Papers.arxiv_2308_15444.traversableClauses`,
  `Papers.arxiv_2308_15444.assignmentSep`, `Papers.arxiv_2308_15444.ncard_assignmentSep`,
  `Papers.arxiv_2308_15444.fig3Formula`, `Papers.arxiv_2308_15444.fig3Assignment`,
  `Papers.arxiv_2308_15444.fig3Formula_clause0_traversable`,
  `Papers.arxiv_2308_15444.fig3Formula_clause1_not_traversable`,
  `Papers.arxiv_2308_15444.compA`, `Papers.arxiv_2308_15444.compB`,
  `Papers.arxiv_2308_15444.isInclMinimalSeparator_assignmentSep_traversableClauses`,
  `Papers.arxiv_2308_15444.isMinVertexSep_a_b_assignmentSep_traversableClauses`,
  `Papers.arxiv_2308_15444.lemma_sat`,
  `Papers.arxiv_2308_15444.exists_isInclMinimalSeparator_ncard_ge_four_iff_isSatisfiable`,
  `Papers.arxiv_2308_15444.fig3Assignment_satisfies_fig3Formula`,
  `Papers.arxiv_2308_15444.fig3Formula_isSatisfiable`,
  `Papers.arxiv_2308_15444.fig3Formula_traversableClauses_eq`,
  `Papers.arxiv_2308_15444.fig3Formula_assignmentSep_isInclMinimalSeparator_and_ncard`

## Source correspondence

- Section 3 (`content.tex`, lines 111–153, Figure 3 `graph.pdf`): construction of the 3-CNF
  reduction graph $G(\Phi)$ on $V = V_1 \cup V_2 \cup V_3 \cup \{a, b\}$, conflicting pairs,
  pendant vertices, and vertex-set cardinality bounds (`ncard_V1Set`, `ncard_V2Set_le`,
  `ncard_V3Set`).
- Section 3 (`content.tex`, lines 159–193): every inclusion-wise minimal separator $S$ of $G(\Phi)$
  of size at least $4$ satisfies $S \subseteq \{c_j, u_i^j, w_i^j\}$, is a minimal $a$–$b$
  separator, and induces a satisfying truth assignment of $\Phi$ (`lemma_sep`).
- Section 3 (`content.tex`, lines 196–229): every satisfying truth assignment of $\Phi$ (with at
  least two clauses) yields an inclusion-wise minimal separator
  $S = T(I) \cup F(I) \cup \{c_j : j \in J\}$ of size at least $4$, where $J$ is the set of
  traversable clauses (`lemma_sat`,
  `exists_isInclMinimalSeparator_ncard_ge_four_iff_isSatisfiable`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_15444

open SimpleGraph Computability

private lemma connected_of_forall_reachable {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (h : ∀ v : V, G.Reachable v₀ v) : G.Connected :=
  G.connected_iff.mpr ⟨fun u v ↦ (h u).symm.trans (h v), ⟨v₀⟩⟩

private lemma walk_meets_of_closed {V : Type*} {G : SimpleGraph V} {C T : Set V}
    (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∪ T) :
    ∀ {x z : V} (q : G.Walk x z), x ∈ C → z ∉ C → ∃ w ∈ q.support, w ∈ T
  | _, _, .nil, hxC, hzC => (hzC hxC).elim
  | x, _, .cons (v := y) hxy q', hxC, hzC => by
    rcases hclosed x hxC y hxy with hyC | hyT
    · obtain ⟨w, hw, hwT⟩ := walk_meets_of_closed hclosed q' hyC hzC
      exact ⟨w, List.mem_cons_of_mem _ hw, hwT⟩
    · exact ⟨y, List.mem_cons_of_mem _ q'.start_mem_support, hyT⟩

private lemma isVertexSep_of_closed_under_adjOutside {V : Type*} {G : SimpleGraph V}
    {C T : Set V} {a b : V} (haC : a ∈ C) (hbC : b ∉ C) (haT : a ∉ T) (hbT : b ∉ T)
    (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∪ T) :
    G.IsVertexSep a b T :=
  ⟨haT, hbT, fun p ↦ walk_meets_of_closed hclosed p haC hbC⟩

/-! ### 1. Literal Helpers on `Computability.ThreeSATInstance` -/

section LiteralHelpers

/-- The `i`-th literal (`i : Fin 3`) of the `j`-th clause (`j : Fin Φ.clauses.length`) of a 3-SAT
instance `Φ`. -/
def clauseLiteral (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    ThreeSATLiteral Φ.numVars :=
  match i with
  | ⟨0, _⟩ => (Φ.clauses[j.1]'j.2).1
  | ⟨1, _⟩ => (Φ.clauses[j.1]'j.2).2.1
  | ⟨2, _⟩ => (Φ.clauses[j.1]'j.2).2.2

@[simp, grind =] theorem clauseLiteral_zero (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    clauseLiteral Φ j 0 = (Φ.clauses[j.1]'j.2).1 := rfl

@[simp, grind =] theorem clauseLiteral_one (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    clauseLiteral Φ j 1 = (Φ.clauses[j.1]'j.2).2.1 := rfl

@[simp, grind =] theorem clauseLiteral_two (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    clauseLiteral Φ j 2 = (Φ.clauses[j.1]'j.2).2.2 := rfl

/-- The variable index (`Fin Φ.numVars`) of the `i`-th literal of clause `j` in `Φ`. -/
def litVar (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) : Fin Φ.numVars :=
  (clauseLiteral Φ j i).1

lemma litVar_def (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    litVar Φ j i = (clauseLiteral Φ j i).1 := rfl

/-- The polarity (`true` for a positive literal $x$, `false` for a negative literal $\bar{x}$) of
the `i`-th literal of clause `j` in `Φ`. -/
def litPol (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) : Bool :=
  (clauseLiteral Φ j i).2

lemma litPol_def (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    litPol Φ j i = (clauseLiteral Φ j i).2 := rfl

/-- A clause `Φ.clauses[j]` is satisfied by an assignment `τ : Fin Φ.numVars → Bool` if and only if
at least one of its three literals `i : Fin 3` satisfies `τ (litVar Φ j i) = litPol Φ j i`. -/
theorem clause_satisfies_iff_exists_fin3 (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length)
    (τ : Fin Φ.numVars → Bool) :
    (Φ.clauses[j.1]'j.2).Satisfies τ ↔ ∃ i : Fin 3, τ (litVar Φ j i) = litPol Φ j i := by
  rw [ThreeSATClause.satisfies_iff]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rintro (h0 | h1 | h2) <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩]
  · fin_cases i <;> [exact Or.inl hi; exact Or.inr (Or.inl hi); exact Or.inr (Or.inr hi)]

/-- A 3-SAT instance `Φ` is satisfiable if and only if there exists a truth assignment
`τ : Fin Φ.numVars → Bool` satisfying at least one literal `i : Fin 3` in every clause
`j : Fin Φ.clauses.length`. -/
theorem isSatisfiable_iff_forall_fin (Φ : ThreeSATInstance) :
    Φ.IsSatisfiable ↔
      ∃ τ : Fin Φ.numVars → Bool, ∀ j : Fin Φ.clauses.length,
        ∃ i : Fin 3, τ (litVar Φ j i) = litPol Φ j i := by
  rw [ThreeSATInstance.isSatisfiable_iff]
  refine exists_congr fun τ ↦ ⟨fun h j ↦ ?_, fun h c hc ↦ ?_⟩
  · exact (clause_satisfies_iff_exists_fin3 Φ j τ).mp (h _ (List.getElem_mem j.2))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact (clause_satisfies_iff_exists_fin3 Φ ⟨j, hj⟩ τ).mpr (h ⟨j, hj⟩)

end LiteralHelpers

/-! ### 2. Conflicting Pairs and the 3-CNF Reduction Graph $G(\Phi)$ -/

section ReductionGraph

/-- Two clause-literal positions `(j, i)` and `(j', i')` form a **conflicting pair** in `Φ`
(representing a pair of vertices $(u_i^j, w_{i'}^{j'})$ from distinct clauses corresponding to the
same variable) if `j ≠ j'` and `litVar Φ j i = litVar Φ j' i'`. -/
def IsConflictingPair (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) : Prop :=
  p.1.1 ≠ p.2.1 ∧ litVar Φ p.1.1 p.1.2 = litVar Φ p.2.1 p.2.2

lemma isConflictingPair_def (Φ : ThreeSATInstance)
    (p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)) :
    IsConflictingPair Φ p =
      (p.1.1 ≠ p.2.1 ∧ litVar Φ p.1.1 p.1.2 = litVar Φ p.2.1 p.2.2) := rfl

@[simp, grind =]
theorem isConflictingPair_iff {Φ : ThreeSATInstance}
    {p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3)} :
    IsConflictingPair Φ p ↔
      p.1.1 ≠ p.2.1 ∧ litVar Φ p.1.1 p.1.2 = litVar Φ p.2.1 p.2.2 := Iff.rfl

instance instDecidablePredIsConflictingPair (Φ : ThreeSATInstance) :
    DecidablePred (IsConflictingPair Φ) := fun p ↦
  inferInstanceAs (Decidable (p.1.1 ≠ p.2.1 ∧ litVar Φ p.1.1 p.1.2 = litVar Φ p.2.1 p.2.2))

/-- The subtype of conflicting pairs `((j, i), (j', i'))` of `Φ`, indexing the consistency vertices
$y \in V_2$ and their pendant neighbors in $V_3$. -/
abbrev ConflictPair (Φ : ThreeSATInstance) : Type :=
  {p : (Fin Φ.clauses.length × Fin 3) × (Fin Φ.clauses.length × Fin 3) // IsConflictingPair Φ p}

/-- The vertex type of the 3-CNF reduction graph $G(\Phi)$, partitioned into:
- the terminal vertices `a` and `b`,
- the clause gadget vertices `u j i`, `v j i`, `w j i`, and `c j` in $V_1$,
- the variable-consistency vertices `y p` in $V_2$ for `p : ConflictPair Φ`, and
- the pendant vertices `pendA`, `pendB`, `pendV j i`, and `pendY p` in $V_3$. -/
inductive ReductionVert (Φ : ThreeSATInstance) : Type
  | a
  | b
  | u (j : Fin Φ.clauses.length) (i : Fin 3)
  | v (j : Fin Φ.clauses.length) (i : Fin 3)
  | w (j : Fin Φ.clauses.length) (i : Fin 3)
  | c (j : Fin Φ.clauses.length)
  | y (p : ConflictPair Φ)
  | pendA
  | pendB
  | pendV (j : Fin Φ.clauses.length) (i : Fin 3)
  | pendY (p : ConflictPair Φ)
  deriving DecidableEq

/-- Auxiliary sum-product index type equivalent to `ReductionVert Φ`. -/
abbrev ReductionVertDom (Φ : ThreeSATInstance) : Type :=
  ((Unit ⊕ Unit) ⊕
      (((Fin Φ.clauses.length × Fin 3) ⊕ (Fin Φ.clauses.length × Fin 3)) ⊕
        ((Fin Φ.clauses.length × Fin 3) ⊕ Fin Φ.clauses.length))) ⊕
    (ConflictPair Φ ⊕
      ((Unit ⊕ Unit) ⊕ ((Fin Φ.clauses.length × Fin 3) ⊕ ConflictPair Φ)))

/-- Canonical equivalence between `ReductionVert Φ` and `ReductionVertDom Φ`. -/
def reductionVertEquiv (Φ : ThreeSATInstance) :
    ReductionVert Φ ≃ ReductionVertDom Φ where
  toFun
    | .a => .inl (.inl (.inl ()))
    | .b => .inl (.inl (.inr ()))
    | .u j i => .inl (.inr (.inl (.inl (j, i))))
    | .v j i => .inl (.inr (.inl (.inr (j, i))))
    | .w j i => .inl (.inr (.inr (.inl (j, i))))
    | .c j => .inl (.inr (.inr (.inr j)))
    | .y p => .inr (.inl p)
    | .pendA => .inr (.inr (.inl (.inl ())))
    | .pendB => .inr (.inr (.inl (.inr ())))
    | .pendV j i => .inr (.inr (.inr (.inl (j, i))))
    | .pendY p => .inr (.inr (.inr (.inr p)))
  invFun
    | .inl (.inl (.inl ())) => .a
    | .inl (.inl (.inr ())) => .b
    | .inl (.inr (.inl (.inl (j, i)))) => .u j i
    | .inl (.inr (.inl (.inr (j, i)))) => .v j i
    | .inl (.inr (.inr (.inl (j, i)))) => .w j i
    | .inl (.inr (.inr (.inr j))) => .c j
    | .inr (.inl p) => .y p
    | .inr (.inr (.inl (.inl ()))) => .pendA
    | .inr (.inr (.inl (.inr ()))) => .pendB
    | .inr (.inr (.inr (.inl (j, i)))) => .pendV j i
    | .inr (.inr (.inr (.inr p))) => .pendY p
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ((⟨j, i⟩ | ⟨j, i⟩) | (⟨j, i⟩ | j))) |
      (p | ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (⟨j, i⟩ | p))) <;> rfl

instance instFintypeReductionVert (Φ : ThreeSATInstance) : Fintype (ReductionVert Φ) :=
  Fintype.ofEquiv (ReductionVertDom Φ) (reductionVertEquiv Φ).symm

/-- The two-element terminal vertex set `{a, b}` of $G(\Phi)$. -/
def abSet (Φ : ThreeSATInstance) : Set (ReductionVert Φ) := {.a, .b}
lemma abSet_def (Φ : ThreeSATInstance) : abSet Φ = {.a, .b} := rfl

/-- The clause-gadget vertex subset $V_1 = \{u_i^j, v_i^j, w_i^j, c_j\}$ of $G(\Phi)$. -/
def V1Set (Φ : ThreeSATInstance) : Set (ReductionVert Φ) :=
  {x | match x with | .u _ _ | .v _ _ | .w _ _ | .c _ => True | _ => False}
lemma V1Set_def (Φ : ThreeSATInstance) :
    V1Set Φ = {x | match x with | .u _ _ | .v _ _ | .w _ _ | .c _ => True | _ => False} := rfl

/-- The consistency vertex subset $V_2 = \{y_p : p \in \mathrm{ConflictPair}(\Phi)\}$ of
$G(\Phi)$. -/
def V2Set (Φ : ThreeSATInstance) : Set (ReductionVert Φ) :=
  {x | match x with | .y _ => True | _ => False}
lemma V2Set_def (Φ : ThreeSATInstance) :
    V2Set Φ = {x | match x with | .y _ => True | _ => False} := rfl

/-- The pendant vertex subset $V_3$ of $G(\Phi)$, consisting of the pendant neighbors of $a$, $b$,
all middle vertices $v_i^j$, and all consistency vertices $y_p \in V_2$. -/
def V3Set (Φ : ThreeSATInstance) : Set (ReductionVert Φ) :=
  {x | match x with | .pendA | .pendB | .pendV _ _ | .pendY _ => True | _ => False}
lemma V3Set_def (Φ : ThreeSATInstance) :
    V3Set Φ = {x | match x with | .pendA | .pendB | .pendV _ _ | .pendY _ => True | _ => False} :=
  rfl

/-- The set of middle vertices $\{v_i^j : 1 \le j \le m, 1 \le i \le 3\}$ of the clause gadgets in
$V_1$. -/
def middleVerts (Φ : ThreeSATInstance) : Set (ReductionVert Φ) :=
  {x | match x with | .v _ _ => True | _ => False}
lemma middleVerts_def (Φ : ThreeSATInstance) :
    middleVerts Φ = {x | match x with | .v _ _ => True | _ => False} := rfl

/-- The set of candidate separator vertices $\{c_j, u_i^j, w_i^j : 1 \le j \le m, 1 \le i \le 3\}$
that have no pendant neighbor in $G(\Phi)$ and are not in $V_3$. -/
def coreSepCandidates (Φ : ThreeSATInstance) : Set (ReductionVert Φ) :=
  {x | match x with | .c _ | .u _ _ | .w _ _ => True | _ => False}
lemma coreSepCandidates_def (Φ : ThreeSATInstance) :
    coreSepCandidates Φ = {x | match x with | .c _ | .u _ _ | .w _ _ => True | _ => False} := rfl

@[simp, grind =]
theorem mem_coreSepCandidates_iff {Φ : ThreeSATInstance} {x : ReductionVert Φ} :
    x ∈ coreSepCandidates Φ ↔
      (∃ j, x = .c j) ∨ (∃ j i, x = .u j i) ∨ (∃ j i, x = .w j i) := by
  cases x <;> simp [coreSepCandidates]

/-- The subsets `V1Set Φ`, `V2Set Φ`, `V3Set Φ`, and `abSet Φ` are pairwise disjoint and cover
`Set.univ`. -/
theorem V1Set_V2Set_V3Set_abSet_partition (Φ : ThreeSATInstance) :
    Disjoint (V1Set Φ) (V2Set Φ) ∧ Disjoint (V1Set Φ) (V3Set Φ) ∧ Disjoint (V1Set Φ) (abSet Φ) ∧
      Disjoint (V2Set Φ) (V3Set Φ) ∧ Disjoint (V2Set Φ) (abSet Φ) ∧ Disjoint (V3Set Φ) (abSet Φ) ∧
      V1Set Φ ∪ V2Set Φ ∪ V3Set Φ ∪ abSet Φ = Set.univ :=
  ⟨Set.disjoint_left.mpr fun x h1 h2 ↦ by cases x <;> trivial,
    Set.disjoint_left.mpr fun x h1 h3 ↦ by cases x <;> trivial,
    Set.disjoint_left.mpr fun x h1 hab ↦ by rcases hab with rfl | rfl <;> exact h1,
    Set.disjoint_left.mpr fun x h2 h3 ↦ by cases x <;> trivial,
    Set.disjoint_left.mpr fun x h2 hab ↦ by rcases hab with rfl | rfl <;> exact h2,
    Set.disjoint_left.mpr fun x h3 hab ↦ by rcases hab with rfl | rfl <;> exact h3,
    Set.eq_univ_iff_forall.mpr fun x ↦ by cases x <;> simp [V1Set, V2Set, V3Set, abSet]⟩

private abbrev V1Dom (Φ : ThreeSATInstance) : Type :=
  ((Fin Φ.clauses.length × Fin 3) ⊕ (Fin Φ.clauses.length × Fin 3)) ⊕
    ((Fin Φ.clauses.length × Fin 3) ⊕ Fin Φ.clauses.length)

private def v1Embed (Φ : ThreeSATInstance) : V1Dom Φ → ReductionVert Φ
  | .inl (.inl (j, i)) => .u j i
  | .inl (.inr (j, i)) => .v j i
  | .inr (.inl (j, i)) => .w j i
  | .inr (.inr j) => .c j

private lemma v1Embed_injective (Φ : ThreeSATInstance) : Function.Injective (v1Embed Φ) := by
  rintro (⟨⟨j₁, i₁⟩ | ⟨j₁, i₁⟩⟩ | ⟨⟨j₁, i₁⟩ | j₁⟩)
    (⟨⟨j₂, i₂⟩ | ⟨j₂, i₂⟩⟩ | ⟨⟨j₂, i₂⟩ | j₂⟩) h <;>
    simp only [v1Embed, ReductionVert.u.injEq, ReductionVert.v.injEq,
      ReductionVert.w.injEq, ReductionVert.c.injEq, reduceCtorEq] at h
  · exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inr ∘ Sum.inr) h

private lemma range_v1Embed (Φ : ThreeSATInstance) : Set.range (v1Embed Φ) = V1Set Φ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨(⟨⟨j, i⟩ | ⟨j, i⟩⟩ | ⟨⟨j, i⟩ | j⟩), rfl⟩ <;> trivial
  · cases x <;> first
      | exact False.elim hx
      | exact ⟨.inl (.inl (_, _)), rfl⟩
      | exact ⟨.inl (.inr (_, _)), rfl⟩
      | exact ⟨.inr (.inl (_, _)), rfl⟩
      | exact ⟨.inr (.inr _), rfl⟩

/-- The clause-gadget vertex set $V_1$ has cardinality $10m$, where $m$ is the number of clauses
of $\Phi$. -/
theorem ncard_V1Set (Φ : ThreeSATInstance) : (V1Set Φ).ncard = 10 * Φ.clauses.length := by
  rw [← range_v1Embed, Set.ncard_range_of_injective (v1Embed_injective Φ),
    Nat.card_eq_fintype_card]
  simp [V1Dom]; omega

private lemma range_y_eq_V2Set (Φ : ThreeSATInstance) :
    Set.range (@ReductionVert.y Φ) = V2Set Φ := by
  ext x; cases x <;> simp [V2Set]

private lemma ncard_V2Set_eq_card_conflictPair (Φ : ThreeSATInstance) :
    (V2Set Φ).ncard = Fintype.card (ConflictPair Φ) := by
  have hinj : Function.Injective (@ReductionVert.y Φ) := fun _ _ h ↦ by injection h
  rw [← range_y_eq_V2Set, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

/-- The consistency vertex set $V_2$ has cardinality at most $9m^2$, where $m$ is the number of
clauses of $\Phi$. -/
theorem ncard_V2Set_le (Φ : ThreeSATInstance) :
    (V2Set Φ).ncard ≤ 9 * Φ.clauses.length ^ 2 := by
  rw [ncard_V2Set_eq_card_conflictPair]
  refine (Fintype.card_subtype_le (IsConflictingPair Φ)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  linarith [sq_nonneg Φ.clauses.length]

private abbrev V3Dom (Φ : ThreeSATInstance) : Type :=
  (Unit ⊕ Unit) ⊕ ((Fin Φ.clauses.length × Fin 3) ⊕ ConflictPair Φ)

private def v3Embed (Φ : ThreeSATInstance) : V3Dom Φ → ReductionVert Φ
  | .inl (.inl ()) => .pendA
  | .inl (.inr ()) => .pendB
  | .inr (.inl (j, i)) => .pendV j i
  | .inr (.inr p) => .pendY p

private lemma v3Embed_injective (Φ : ThreeSATInstance) : Function.Injective (v3Embed Φ) := by
  rintro (⟨⟨⟩ | ⟨⟩⟩ | ⟨⟨j₁, i₁⟩ | p₁⟩) (⟨⟨⟩ | ⟨⟩⟩ | ⟨⟨j₂, i₂⟩ | p₂⟩) h <;>
    simp only [v3Embed, ReductionVert.pendV.injEq, ReductionVert.pendY.injEq, reduceCtorEq] at h
  · rfl
  · rfl
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inr ∘ Sum.inr) h

private lemma range_v3Embed (Φ : ThreeSATInstance) : Set.range (v3Embed Φ) = V3Set Φ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨(⟨⟨⟩ | ⟨⟩⟩ | ⟨⟨j, i⟩ | p⟩), rfl⟩ <;> trivial
  · cases x <;> first
      | exact False.elim hx
      | exact ⟨.inl (.inl ()), rfl⟩
      | exact ⟨.inl (.inr ()), rfl⟩
      | exact ⟨.inr (.inl (_, _)), rfl⟩
      | exact ⟨.inr (.inr _), rfl⟩

/-- The pendant vertex set $V_3$ has cardinality $2 + 3m + |V_2|$. -/
theorem ncard_V3Set (Φ : ThreeSATInstance) :
    (V3Set Φ).ncard = 2 + 3 * Φ.clauses.length + (V2Set Φ).ncard := by
  rw [ncard_V2Set_eq_card_conflictPair, ← range_v3Embed,
    Set.ncard_range_of_injective (v3Embed_injective Φ), Nat.card_eq_fintype_card]
  simp [V3Dom]; omega

/-- Explicit symmetric adjacency relation of the 3-CNF reduction graph $G(\Phi)$. -/
def reductionAdj (Φ : ThreeSATInstance) (x z : ReductionVert Φ) : Prop :=
  match x, z with
  | .u j i, .v j' i' | .v j' i', .u j i => j = j' ∧ i = i'
  | .v j i, .w j' i' | .w j' i', .v j i => j = j' ∧ i = i'
  | .a, .u _ _ | .u _ _, .a => True
  | .b, .w _ _ | .w _ _, .b => True
  | .c j, .u j' i | .u j' i, .c j => j = j' ∧ litPol Φ j i = false
  | .c j, .w j' i | .w j' i, .c j => j = j' ∧ litPol Φ j i = true
  | .y p, .u j i | .u j i, .y p => p.1.1.1 = j ∧ p.1.1.2 = i
  | .y p, .w j i | .w j i, .y p => p.1.2.1 = j ∧ p.1.2.2 = i
  | .pendA, .a | .a, .pendA => True
  | .pendB, .b | .b, .pendB => True
  | .pendV j i, .v j' i' | .v j' i', .pendV j i => j = j' ∧ i = i'
  | .pendY p, .y p' | .y p', .pendY p => p = p'
  | _, _ => False

instance instDecidableRelReductionAdj (Φ : ThreeSATInstance) :
    DecidableRel (reductionAdj Φ) := fun x z ↦ by
  cases x <;> cases z <;> dsimp [reductionAdj] <;> exact inferInstance

/-- The 3-CNF **reduction graph** $G(\Phi)$ on `ReductionVert Φ`. -/
def reductionGraph (Φ : ThreeSATInstance) : SimpleGraph (ReductionVert Φ) where
  Adj := reductionAdj Φ
  symm := ⟨fun x z h ↦ by cases x <;> cases z <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

instance instDecidableRelReductionGraphAdj (Φ : ThreeSATInstance) :
    DecidableRel (reductionGraph Φ).Adj := fun x z ↦
  inferInstanceAs (Decidable (reductionAdj Φ x z))

private lemma adj_u_y (Φ : ThreeSATInstance) (p : ConflictPair Φ) :
    (reductionGraph Φ).Adj (.u p.1.1.1 p.1.1.2) (.y p) := ⟨rfl, rfl⟩

private lemma adj_w_y (Φ : ThreeSATInstance) (p : ConflictPair Φ) :
    (reductionGraph Φ).Adj (.w p.1.2.1 p.1.2.2) (.y p) := ⟨rfl, rfl⟩

private lemma adj_y_pendY (Φ : ThreeSATInstance) (p : ConflictPair Φ) :
    (reductionGraph Φ).Adj (.y p) (.pendY p) := rfl

private lemma reachable_a_u (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    (reductionGraph Φ).Reachable .a (.u j i) :=
  Adj.reachable (G := reductionGraph Φ) trivial

private lemma reachable_a_v (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    (reductionGraph Φ).Reachable .a (.v j i) :=
  (reachable_a_u Φ j i).trans (Adj.reachable (G := reductionGraph Φ) ⟨rfl, rfl⟩)

private lemma reachable_a_w (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    (reductionGraph Φ).Reachable .a (.w j i) :=
  (reachable_a_v Φ j i).trans (Adj.reachable (G := reductionGraph Φ) ⟨rfl, rfl⟩)

/-- For any 3-SAT instance `Φ` with at least one clause (`0 < Φ.clauses.length`), the reduction
graph `reductionGraph Φ` is connected. -/
theorem reductionGraph_connected {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    (reductionGraph Φ).Connected := by
  let j₀ : Fin Φ.clauses.length := ⟨0, hm⟩
  have hab : (reductionGraph Φ).Reachable .a .b :=
    (reachable_a_w Φ j₀ 0).trans (Adj.reachable (G := reductionGraph Φ) trivial)
  refine connected_of_forall_reachable .a fun x ↦ ?_
  cases x with
  | a => exact .refl _
  | b => exact hab
  | u j i => exact reachable_a_u Φ j i
  | v j i => exact reachable_a_v Φ j i
  | w j i => exact reachable_a_w Φ j i
  | c j =>
    cases hpol : litPol Φ j 0
    · exact (reachable_a_u Φ j 0).trans (Adj.reachable (G := reductionGraph Φ) ⟨rfl, hpol⟩)
    · exact (reachable_a_w Φ j 0).trans (Adj.reachable (G := reductionGraph Φ) ⟨rfl, hpol⟩)
  | y p => exact (reachable_a_u Φ p.1.1.1 p.1.1.2).trans (Adj.reachable (adj_u_y Φ p))
  | pendA => exact Adj.reachable (G := reductionGraph Φ) trivial
  | pendB => exact hab.trans (Adj.reachable (G := reductionGraph Φ) trivial)
  | pendV j i =>
    exact (reachable_a_v Φ j i).trans (Adj.reachable (G := reductionGraph Φ) ⟨rfl, rfl⟩)
  | pendY p =>
    exact ((reachable_a_u Φ p.1.1.1 p.1.1.2).trans (Adj.reachable (adj_u_y Φ p))).trans
      (Adj.reachable (adj_y_pendY Φ p))

end ReductionGraph

/-! ### 3. Inclusion-wise Minimal Separators of Size at Least 4 Imply Satisfiability -/

section LemmaSep

variable {Φ : ThreeSATInstance}

@[simp] theorem neighborSet_pendA (Φ : ThreeSATInstance) :
    (reductionGraph Φ).neighborSet .pendA = {.a} := by
  ext x; cases x <;> simp [reductionGraph, reductionAdj]

@[simp] theorem neighborSet_pendB (Φ : ThreeSATInstance) :
    (reductionGraph Φ).neighborSet .pendB = {.b} := by
  ext x; cases x <;> simp [reductionGraph, reductionAdj]

@[simp] theorem neighborSet_pendV (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) :
    (reductionGraph Φ).neighborSet (.pendV j i) = {.v j i} := by
  ext x; cases x <;> simp [reductionGraph, reductionAdj, eq_comm]

@[simp] theorem neighborSet_pendY (Φ : ThreeSATInstance) (p : ConflictPair Φ) :
    (reductionGraph Φ).neighborSet (.pendY p) = {.y p} := by
  ext x; cases x <;> simp [reductionGraph, reductionAdj, eq_comm]

/-- For every pendant vertex `z ∈ V3Set Φ`, its open neighborhood in `reductionGraph Φ` is a
subsingleton. -/
theorem neighborSet_subsingleton_of_mem_V3Set {z : ReductionVert Φ} (hz : z ∈ V3Set Φ) :
    ((reductionGraph Φ).neighborSet z).Subsingleton := by
  cases z <;> first
    | exact False.elim hz
    | (rw [neighborSet_pendA]; exact Set.subsingleton_singleton)
    | (rw [neighborSet_pendB]; exact Set.subsingleton_singleton)
    | (rw [neighborSet_pendV]; exact Set.subsingleton_singleton)
    | (rw [neighborSet_pendY]; exact Set.subsingleton_singleton)

/-- Every vertex `x : ReductionVert Φ` that is adjacent to a pendant vertex `z ∈ V3Set Φ` forms a
singleton separator `{x}` of `reductionGraph Φ`. -/
theorem isSeparator_singleton_of_hasPendant {x : ReductionVert Φ}
    (h : ∃ z ∈ V3Set Φ, (reductionGraph Φ).Adj z x) :
    IsSeparator (reductionGraph Φ) {x} := by
  rcases h with ⟨z, hz, hadj⟩
  cases z <;> try exact False.elim hz
  · cases x <;> try exact False.elim hadj
    rw [← neighborSet_pendA]
    exact isSeparator_neighborSet_of_exists_not_adj ⟨.b, (fun h ↦ by cases h), False.elim⟩
  · cases x <;> try exact False.elim hadj
    rw [← neighborSet_pendB]
    exact isSeparator_neighborSet_of_exists_not_adj ⟨.a, (fun h ↦ by cases h), False.elim⟩
  · rename_i j i; cases x <;> try exact False.elim hadj
    rcases hadj with ⟨rfl, rfl⟩; rw [← neighborSet_pendV]
    exact isSeparator_neighborSet_of_exists_not_adj ⟨.a, (fun h ↦ by cases h), False.elim⟩
  · rename_i p; cases x <;> try exact False.elim hadj
    subst hadj; rw [← neighborSet_pendY]
    exact isSeparator_neighborSet_of_exists_not_adj ⟨.a, (fun h ↦ by cases h), False.elim⟩

private lemma not_mem_of_hasPendant {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 2 ≤ S.ncard)
    {x : ReductionVert Φ} (h : ∃ z ∈ V3Set Φ, (reductionGraph Φ).Adj z x) : x ∉ S := fun hxS ↦
  hS.not_subset_of_isSeparator_of_ncard_lt (isSeparator_singleton_of_hasPendant h)
    (by rw [Set.ncard_singleton]; omega) (Set.singleton_subset_iff.mpr hxS)

/-- No inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` contains any
pendant vertex or any neighbor of a pendant vertex; consequently `S ⊆ coreSepCandidates Φ`. -/
theorem subset_coreSepCandidates_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard) :
    S ⊆ coreSepCandidates Φ := by
  have hcard2 : 2 ≤ S.ncard := by omega
  intro x hxS
  cases x with
  | a => exact (not_mem_of_hasPendant hS hcard2 ⟨.pendA, trivial, by trivial⟩ hxS).elim
  | b => exact (not_mem_of_hasPendant hS hcard2 ⟨.pendB, trivial, by trivial⟩ hxS).elim
  | u _ _ | w _ _ | c _ => trivial
  | v j i =>
    exact (not_mem_of_hasPendant hS hcard2 ⟨.pendV j i, trivial, by exact ⟨rfl, rfl⟩⟩ hxS).elim
  | y p => exact (not_mem_of_hasPendant hS hcard2 ⟨.pendY p, trivial, by rfl⟩ hxS).elim
  | pendA | pendB | pendV _ _ | pendY _ =>
    exact (hS.not_mem_of_neighborSet_subsingleton
      (neighborSet_subsingleton_of_mem_V3Set (by trivial)) hxS).elim

/-- For every clause `j` and literal index `i`, the pair `{.u j i, .w j i}` separates `.v j i`
from `.a` in `reductionGraph Φ`. -/
theorem isVertexSep_v_a_pair_u_w (j : Fin Φ.clauses.length) (i : Fin 3) :
    (reductionGraph Φ).IsVertexSep (.v j i) .a {.u j i, .w j i} := by
  refine isVertexSep_of_closed_under_adjOutside (C := {.v j i, .pendV j i})
    (by simp) (by simp) (by simp) (by simp) ?_
  rintro x (rfl | rfl) y hadj
  · cases y <;> first | exact False.elim hadj | (rcases hadj with ⟨rfl, rfl⟩; simp)
  · cases y <;> first | exact False.elim hadj | (rcases hadj with ⟨rfl, rfl⟩; simp)

/-- An inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` cannot contain
both endpoints `.u j i` and `.w j i` of any clause branch `(j, i)`. -/
theorem not_u_and_w_mem_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard)
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    ¬ ({.u j i, .w j i} : Set (ReductionVert Φ)) ⊆ S :=
  hS.not_subset_of_isSeparator_of_ncard_lt ⟨.v j i, .a, isVertexSep_v_a_pair_u_w j i⟩
    (lt_of_le_of_lt (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]; omega))

/-- For every conflicting pair `p : ConflictPair Φ`, the pair
`{.u p.1.1.1 p.1.1.2, .w p.1.2.1 p.1.2.2}` separates `.y p` from `.a` in `reductionGraph Φ`. -/
theorem isVertexSep_y_a_conflictPair (p : ConflictPair Φ) :
    (reductionGraph Φ).IsVertexSep (.y p) .a {.u p.1.1.1 p.1.1.2, .w p.1.2.1 p.1.2.2} := by
  refine isVertexSep_of_closed_under_adjOutside (C := {.y p, .pendY p})
    (by simp) (by simp) (by simp) (by simp) ?_
  rintro x (rfl | rfl) z hadj
  · cases z <;> try exact False.elim hadj
    · rcases hadj with ⟨rfl, rfl⟩; simp
    · rcases hadj with ⟨rfl, rfl⟩; simp
    · subst hadj; simp
  · cases z <;> try exact False.elim hadj
    subst hadj; simp

/-- An inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` cannot contain
both vertices `.u p.1.1.1 p.1.1.2` and `.w p.1.2.1 p.1.2.2` of any `p : ConflictPair Φ`. -/
theorem not_conflictPair_mem_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard)
    (p : ConflictPair Φ) :
    ¬ (.u p.1.1.1 p.1.1.2 ∈ S ∧ .w p.1.2.1 p.1.2.2 ∈ S) := by
  rintro ⟨hu, hw⟩
  have hsub : ({.u p.1.1.1 p.1.1.2, .w p.1.2.1 p.1.2.2} : Set (ReductionVert Φ)) ⊆ S := by
    rintro x (rfl | rfl) <;> assumption
  have hlt : ({.u p.1.1.1 p.1.1.2, .w p.1.2.1 p.1.2.2} : Set (ReductionVert Φ)).ncard < S.ncard :=
    lt_of_le_of_lt (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]; omega)
  exact hS.not_subset_of_isSeparator_of_ncard_lt
    ⟨.y p, .a, isVertexSep_y_a_conflictPair p⟩ hlt hsub

/-- The `i`-th neighbor of the clause vertex `.c j` in `reductionGraph Φ` (namely `.w j i` if the
literal is positive and `.u j i` if the literal is negative). -/
def cNeighbor (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) (i : Fin 3) : ReductionVert Φ :=
  if litPol Φ j i then .w j i else .u j i

private lemma cNeighbor_injective (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    Function.Injective (cNeighbor Φ j) := by
  intro i₁ i₂ h
  dsimp [cNeighbor] at h
  cases h₁ : litPol Φ j i₁ <;> cases h₂ : litPol Φ j i₂ <;> rw [h₁, h₂] at h
  · exact (ReductionVert.u.inj h).2
  · cases h
  · cases h
  · exact (ReductionVert.w.inj h).2

@[simp]
theorem neighborSet_c_eq_range (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    (reductionGraph Φ).neighborSet (.c j) = Set.range (cNeighbor Φ j) := by
  ext x
  constructor
  · intro hadj
    cases x <;> try exact False.elim hadj
    · rename_i j' i
      rcases hadj with ⟨rfl, hpol⟩
      exact ⟨i, by simp [cNeighbor, hpol]⟩
    · rename_i j' i
      rcases hadj with ⟨rfl, hpol⟩
      exact ⟨i, by simp [cNeighbor, hpol]⟩
  · rintro ⟨i, rfl⟩
    dsimp [cNeighbor]
    cases hpol : litPol Φ j i <;> exact ⟨rfl, hpol⟩

/-- The open neighborhood of any `.c j` in `reductionGraph Φ` has cardinality `3`. -/
theorem ncard_neighborSet_c (Φ : ThreeSATInstance) (j : Fin Φ.clauses.length) :
    ((reductionGraph Φ).neighborSet (.c j)).ncard = 3 := by
  rw [neighborSet_c_eq_range, Set.ncard_range_of_injective (cNeighbor_injective Φ j),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- An inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` cannot contain
the open neighborhood of any clause vertex `.c j`. -/
theorem not_neighborSet_c_subset_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard)
    (j : Fin Φ.clauses.length) :
    ¬ (reductionGraph Φ).neighborSet (.c j) ⊆ S := by
  refine hS.not_neighborSet_subset_of_ncard_lt ⟨.a, (fun h ↦ by cases h), False.elim⟩ ?_
  rw [ncard_neighborSet_c]; omega

/-- Every inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` is an
`a`–`b` vertex separator. -/
theorem isVertexSep_a_b_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard) :
    (reductionGraph Φ).IsVertexSep .a .b S := by
  have hsub := subset_coreSepCandidates_of_isInclMinimalSeparator hS hcard
  have haS : ReductionVert.a ∉ S := fun h ↦ by have := hsub h; simp at this
  have hbS : ReductionVert.b ∉ S := fun h ↦ by have := hsub h; simp at this
  rw [isVertexSep_iff_not_reachable_induce_compl]
  refine ⟨haS, hbS, fun hab ↦ ?_⟩
  have hreach_u : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hu : .u j i ∉ S),
      ((reductionGraph Φ).induce Sᶜ).Reachable ⟨.a, haS⟩ ⟨.u j i, hu⟩ :=
    fun _ _ _ ↦ Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) trivial
  have hreach_w : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hw : .w j i ∉ S),
      ((reductionGraph Φ).induce Sᶜ).Reachable ⟨.a, haS⟩ ⟨.w j i, hw⟩ :=
    fun _ _ _ ↦ hab.trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) trivial)
  have hreach_v : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hv : .v j i ∉ S),
      ((reductionGraph Φ).induce Sᶜ).Reachable ⟨.a, haS⟩ ⟨.v j i, hv⟩ := by
    intro j i hv
    by_cases hu : ReductionVert.u j i ∈ S
    · have hw : ReductionVert.w j i ∉ S := fun hw ↦
        not_u_and_w_mem_of_isInclMinimalSeparator hS hcard j i
          (by rintro x (rfl | rfl) <;> assumption)
      exact (hreach_w j i hw).trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) ⟨rfl, rfl⟩)
    · exact (hreach_u j i hu).trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) ⟨rfl, rfl⟩)
  have hreach_y : ∀ (p : ConflictPair Φ) (hy : .y p ∉ S),
      ((reductionGraph Φ).induce Sᶜ).Reachable ⟨.a, haS⟩ ⟨.y p, hy⟩ := by
    intro p hy
    by_cases hu : ReductionVert.u p.1.1.1 p.1.1.2 ∈ S
    · have hw : ReductionVert.w p.1.2.1 p.1.2.2 ∉ S := fun hw ↦
        not_conflictPair_mem_of_isInclMinimalSeparator hS hcard p ⟨hu, hw⟩
      exact (hreach_w p.1.2.1 p.1.2.2 hw).trans
        (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) (adj_w_y Φ p))
    · exact (hreach_u p.1.1.1 p.1.1.2 hu).trans
        (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) (adj_u_y Φ p))
  refine not_isSeparator_of_connected_induce_compl ?_ hS.isSeparator
  refine connected_of_forall_reachable ⟨.a, haS⟩ ?_
  rintro ⟨x, hxS⟩
  cases x with
  | a => exact .refl _
  | b => exact hab
  | u j i => exact hreach_u j i hxS
  | v j i => exact hreach_v j i hxS
  | w j i => exact hreach_w j i hxS
  | c j =>
    have hnsub := not_neighborSet_c_subset_of_isInclMinimalSeparator hS hcard j
    rw [neighborSet_c_eq_range, Set.range_subset_iff] at hnsub
    push Not at hnsub
    obtain ⟨i, hiS⟩ := hnsub
    dsimp [cNeighbor] at hiS
    cases hpol : litPol Φ j i <;> rw [hpol] at hiS
    · exact (hreach_u j i hiS).trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) ⟨rfl, hpol⟩)
    · exact (hreach_w j i hiS).trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) ⟨rfl, hpol⟩)
  | y p => exact hreach_y p hxS
  | pendA => exact Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) trivial
  | pendB => exact hab.trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) trivial)
  | pendV j i =>
    have hvS : ReductionVert.v j i ∉ S := fun h ↦ by have := hsub h; simp at this
    exact (hreach_v j i hvS).trans (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) ⟨rfl, rfl⟩)
  | pendY p =>
    have hyS : ReductionVert.y p ∉ S := fun h ↦ by have := hsub h; simp at this
    exact (hreach_y p hyS).trans
      (Adj.reachable (G := (reductionGraph Φ).induce Sᶜ) (adj_y_pendY Φ p))

/-- Every inclusion-wise minimal separator `S` of `reductionGraph Φ` with `4 ≤ S.ncard` is a
minimal `a`–`b` vertex separator. -/
theorem isMinVertexSep_a_b_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard) :
    (reductionGraph Φ).IsMinVertexSep .a .b S :=
  ⟨isVertexSep_a_b_of_isInclMinimalSeparator hS hcard, fun _ hTS hTab ↦ hS.2 hTS ⟨.a, .b, hTab⟩⟩

private lemma u_mem_or_w_mem_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard)
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    ReductionVert.u j i ∈ S ∨ ReductionVert.w j i ∈ S := by
  have hsep := isVertexSep_a_b_of_isInclMinimalSeparator hS hcard
  have hsub := subset_coreSepCandidates_of_isInclMinimalSeparator hS hcard
  have hvS : ReductionVert.v j i ∉ S := fun h ↦ by have := hsub h; simp at this
  have h1 : (reductionGraph Φ).Adj .a (.u j i) := trivial
  have h2 : (reductionGraph Φ).Adj (.u j i) (.v j i) := ⟨rfl, rfl⟩
  have h3 : (reductionGraph Φ).Adj (.v j i) (.w j i) := ⟨rfl, rfl⟩
  have h4 : (reductionGraph Φ).Adj (.w j i) .b := trivial
  obtain ⟨z, hz, hzS⟩ := hsep.2.2 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (hsep.1 hzS).elim
  · exact Or.inl hzS
  · exact (hvS hzS).elim
  · exact Or.inr hzS
  · exact (hsep.2.1 hzS).elim

private lemma exists_branch_in_sep_of_isInclMinimalSeparator {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard)
    (j : Fin Φ.clauses.length) :
    ∃ i : Fin 3,
      (litPol Φ j i = true ∧ ReductionVert.u j i ∈ S) ∨
        (litPol Φ j i = false ∧ ReductionVert.w j i ∈ S) := by
  have hnsub := not_neighborSet_c_subset_of_isInclMinimalSeparator hS hcard j
  rw [neighborSet_c_eq_range, Set.range_subset_iff] at hnsub
  push Not at hnsub
  obtain ⟨i, hiS⟩ := hnsub
  refine ⟨i, ?_⟩
  dsimp [cNeighbor] at hiS
  cases hpol : litPol Φ j i <;> rw [hpol] at hiS
  · exact Or.inr ⟨rfl, (u_mem_or_w_mem_of_isInclMinimalSeparator hS hcard j i).resolve_left hiS⟩
  · exact Or.inl ⟨rfl, (u_mem_or_w_mem_of_isInclMinimalSeparator hS hcard j i).resolve_right hiS⟩

/-- If `S` is an inclusion-wise minimal separator of `reductionGraph Φ` of size at least `4`, then
`S ⊆ coreSepCandidates Φ` and `Φ` is satisfiable. -/
theorem lemma_sep {S : Set (ReductionVert Φ)}
    (hS : IsInclMinimalSeparator (reductionGraph Φ) S) (hcard : 4 ≤ S.ncard) :
    S ⊆ coreSepCandidates Φ ∧ Φ.IsSatisfiable := by
  refine ⟨subset_coreSepCandidates_of_isInclMinimalSeparator hS hcard, ?_⟩
  rw [isSatisfiable_iff_forall_fin]
  have hex := exists_branch_in_sep_of_isInclMinimalSeparator hS hcard
  let idx : Fin Φ.clauses.length → Fin 3 := fun j ↦ (hex j).choose
  have hidx : ∀ j : Fin Φ.clauses.length,
      (litPol Φ j (idx j) = true ∧ ReductionVert.u j (idx j) ∈ S) ∨
        (litPol Φ j (idx j) = false ∧ ReductionVert.w j (idx j) ∈ S) :=
    fun j ↦ (hex j).choose_spec
  let τ : Fin Φ.numVars → Bool := fun x ↦
    decide (∃ j : Fin Φ.clauses.length, litVar Φ j (idx j) = x ∧ litPol Φ j (idx j) = true)
  refine ⟨τ, fun j ↦ ⟨idx j, ?_⟩⟩
  rcases hidx j with ⟨hpol, huS⟩ | ⟨hpol, hwS⟩
  · rw [hpol]
    exact decide_eq_true ⟨j, rfl, hpol⟩
  · rw [hpol]
    refine decide_eq_false ?_
    rintro ⟨j', hvar, hpol'⟩
    have hj_ne : j' ≠ j := fun hEq ↦ by
      subst hEq
      exact Bool.noConfusion (hpol'.symm.trans hpol)
    rcases hidx j' with ⟨_, huS'⟩ | ⟨hpol_false, _⟩
    · let p : ConflictPair Φ := ⟨((j', idx j'), (j, idx j)), hj_ne, hvar⟩
      exact not_conflictPair_mem_of_isInclMinimalSeparator hS hcard p ⟨huS', hwS⟩
    · exact Bool.noConfusion (hpol'.symm.trans hpol_false)

end LemmaSep

/-! ### 4. Satisfying Assignments Yield Inclusion-wise Minimal Separators of Size at Least 4 -/

section LemmaSat

variable {Φ : ThreeSATInstance}

/-- The set $T(I) = \{u_i^j : \tau(\mathrm{var}(\ell_i^j)) = \mathrm{true}\}$ of upper branch
vertices selected by a truth assignment `τ`. -/
def trueVerts (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Set (ReductionVert Φ) :=
  {x | ∃ j i, τ (litVar Φ j i) = true ∧ x = .u j i}

lemma trueVerts_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    trueVerts Φ τ = {x | ∃ j i, τ (litVar Φ j i) = true ∧ x = .u j i} := rfl

/-- The set $F(I) = \{w_i^j : \tau(\mathrm{var}(\ell_i^j)) = \mathrm{false}\}$ of lower branch
vertices selected by a truth assignment `τ`. -/
def falseVerts (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Set (ReductionVert Φ) :=
  {x | ∃ j i, τ (litVar Φ j i) = false ∧ x = .w j i}

lemma falseVerts_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    falseVerts Φ τ = {x | ∃ j i, τ (litVar Φ j i) = false ∧ x = .w j i} := rfl

/-- A clause `j` of `Φ` is **traversable** with respect to a truth assignment `τ` if `j` contains
both a negative literal satisfied by `τ` (`litPol Φ j i = false ∧ τ (litVar Φ j i) = false`) and a
positive literal satisfied by `τ` (`litPol Φ j i' = true ∧ τ (litVar Φ j i') = true`). -/
def IsTraversableClause (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) : Prop :=
  (∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false) ∧
    (∃ i' : Fin 3, litPol Φ j i' = true ∧ τ (litVar Φ j i') = true)

lemma isTraversableClause_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (j : Fin Φ.clauses.length) :
    IsTraversableClause Φ τ j =
      ((∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false) ∧
        (∃ i' : Fin 3, litPol Φ j i' = true ∧ τ (litVar Φ j i') = true)) := rfl

@[simp, grind =]
theorem isTraversableClause_iff {τ : Fin Φ.numVars → Bool} {j : Fin Φ.clauses.length} :
    IsTraversableClause Φ τ j ↔
      (∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false) ∧
        (∃ i' : Fin 3, litPol Φ j i' = true ∧ τ (litVar Φ j i') = true) := Iff.rfl

instance instDecidablePredIsTraversableClause (Φ : ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) : DecidablePred (IsTraversableClause Φ τ) := fun j ↦
  inferInstanceAs (Decidable
    ((∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false) ∧
      (∃ i' : Fin 3, litPol Φ j i' = true ∧ τ (litVar Φ j i') = true)))

/-- The set $J$ of indices of clauses of `Φ` that are traversable with respect to `τ`. -/
def traversableClauses (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Set (Fin Φ.clauses.length) :=
  {j | IsTraversableClause Φ τ j}

lemma traversableClauses_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    traversableClauses Φ τ = {j | IsTraversableClause Φ τ j} := rfl

@[simp, grind =]
theorem mem_traversableClauses_iff {τ : Fin Φ.numVars → Bool} {j : Fin Φ.clauses.length} :
    j ∈ traversableClauses Φ τ ↔ IsTraversableClause Φ τ j := Iff.rfl

/-- The separator candidate $S = T(I) \cup F(I) \cup \{c_j : j \in J\}$ associated to a truth
assignment `τ` and a subset of clause indices `J`. -/
def assignmentSep (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (J : Set (Fin Φ.clauses.length)) : Set (ReductionVert Φ) :=
  trueVerts Φ τ ∪ falseVerts Φ τ ∪ (ReductionVert.c '' J)

lemma assignmentSep_def (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (J : Set (Fin Φ.clauses.length)) :
    assignmentSep Φ τ J = trueVerts Φ τ ∪ falseVerts Φ τ ∪ (ReductionVert.c '' J) := rfl

/-- The 2-clause 5-variable 3-CNF formula
$\phi = (\bar{x}_1 \lor x_2 \lor \bar{x}_5) \land (\bar{x}_3 \lor \bar{x}_4 \lor x_5)$
illustrated in Figure 3 of the paper (0-indexed on `Fin 5`). -/
def fig3Formula : ThreeSATInstance where
  numVars := 5
  clauses :=
    [((⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨4, by decide⟩, false)),
     ((⟨2, by decide⟩, false), (⟨3, by decide⟩, false), (⟨4, by decide⟩, true))]

/-- The truth assignment on `Fin 5` mapping every variable to `true` except $x_1$ (index `0`),
which is mapped to `false`. -/
def fig3Assignment : Fin 5 → Bool := fun k ↦ k ≠ 0

/-- The first clause $(\bar{x}_1 \lor x_2 \lor \bar{x}_5)$ of `fig3Formula` is traversable with
respect to `fig3Assignment`. -/
theorem fig3Formula_clause0_traversable :
    IsTraversableClause fig3Formula fig3Assignment ⟨0, by decide⟩ :=
  ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩

/-- The second clause $(\bar{x}_3 \lor \bar{x}_4 \lor x_5)$ of `fig3Formula` is not traversable
with respect to `fig3Assignment`. -/
theorem fig3Formula_clause1_not_traversable :
    ¬ IsTraversableClause fig3Formula fig3Assignment ⟨1, by decide⟩ := by
  rintro ⟨⟨i, hpol, hval⟩, _⟩
  fin_cases i <;> [exact Bool.noConfusion hval; exact Bool.noConfusion hval;
    exact Bool.noConfusion hpol]

@[simp] theorem u_mem_assignmentSep_iff (τ : Fin Φ.numVars → Bool) (J : Set (Fin Φ.clauses.length))
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    ReductionVert.u j i ∈ assignmentSep Φ τ J ↔ τ (litVar Φ j i) = true := by
  simp [assignmentSep, trueVerts, falseVerts]

@[simp] theorem w_mem_assignmentSep_iff (τ : Fin Φ.numVars → Bool) (J : Set (Fin Φ.clauses.length))
    (j : Fin Φ.clauses.length) (i : Fin 3) :
    ReductionVert.w j i ∈ assignmentSep Φ τ J ↔ τ (litVar Φ j i) = false := by
  simp [assignmentSep, trueVerts, falseVerts]

@[simp] theorem c_mem_assignmentSep_iff (τ : Fin Φ.numVars → Bool) (J : Set (Fin Φ.clauses.length))
    (j : Fin Φ.clauses.length) :
    ReductionVert.c j ∈ assignmentSep Φ τ J ↔ j ∈ J := by
  simp [assignmentSep, trueVerts, falseVerts]

private def branchSepVert (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (q : Fin Φ.clauses.length × Fin 3) : ReductionVert Φ :=
  if τ (litVar Φ q.1 q.2) then .u q.1 q.2 else .w q.1 q.2

private lemma branchSepVert_injective (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Function.Injective (branchSepVert Φ τ) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  dsimp [branchSepVert] at h
  cases h₁ : τ (litVar Φ j₁ i₁) <;> cases h₂ : τ (litVar Φ j₂ i₂) <;> rw [h₁, h₂] at h
  · exact Prod.ext (ReductionVert.w.inj h).1 (ReductionVert.w.inj h).2
  · cases h
  · cases h
  · exact Prod.ext (ReductionVert.u.inj h).1 (ReductionVert.u.inj h).2

private lemma range_branchSepVert_eq (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Set.range (branchSepVert Φ τ) = trueVerts Φ τ ∪ falseVerts Φ τ := by
  ext x
  constructor
  · rintro ⟨⟨j, i⟩, rfl⟩
    dsimp [branchSepVert]
    cases h : τ (litVar Φ j i)
    · exact Or.inr ⟨j, i, h, rfl⟩
    · exact Or.inl ⟨j, i, h, rfl⟩
  · rintro (⟨j, i, h, rfl⟩ | ⟨j, i, h, rfl⟩) <;> exact ⟨(j, i), by simp [branchSepVert, h]⟩

/-- For any assignment `τ` and any clause index subset `J`, the separator candidate
`assignmentSep Φ τ J` has cardinality `3 * Φ.clauses.length + J.ncard`. -/
theorem ncard_assignmentSep (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (J : Set (Fin Φ.clauses.length)) :
    (assignmentSep Φ τ J).ncard = 3 * Φ.clauses.length + J.ncard := by
  have hdisj : Disjoint (trueVerts Φ τ ∪ falseVerts Φ τ) (ReductionVert.c '' J) := by
    rw [Set.disjoint_left]
    rintro x (⟨j, i, _, rfl⟩ | ⟨j, i, _, rfl⟩) ⟨j', _, h⟩ <;> cases h
  have hcinj : Function.Injective (@ReductionVert.c Φ) := fun _ _ h ↦ by injection h
  rw [assignmentSep, Set.ncard_union_eq hdisj, ← range_branchSepVert_eq,
    Set.ncard_range_of_injective (branchSepVert_injective Φ τ),
    Nat.card_eq_fintype_card, Set.ncard_image_of_injective J hcinj]
  simp; omega

/-- The `a`-side full component of `(reductionGraph Φ) \ assignmentSep Φ τ (traversableClauses Φ τ)`
associated to a satisfying truth assignment `τ`. -/
def compA (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Set (ReductionVert Φ) :=
  {x | match x with
    | .a | .pendA => True
    | .u j i | .v j i | .pendV j i => τ (litVar Φ j i) = false
    | .w _ _ | .b | .pendB => False
    | .c j => ¬ IsTraversableClause Φ τ j ∧
        ∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false
    | .y p | .pendY p => τ (litVar Φ p.1.1.1 p.1.1.2) = false}

/-- The `b`-side full component of `(reductionGraph Φ) \ assignmentSep Φ τ (traversableClauses Φ τ)`
associated to a satisfying truth assignment `τ`. -/
def compB (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Set (ReductionVert Φ) :=
  {x | match x with
    | .b | .pendB => True
    | .w j i | .v j i | .pendV j i => τ (litVar Φ j i) = true
    | .u _ _ | .a | .pendA => False
    | .c j => ¬ IsTraversableClause Φ τ j ∧
        ¬ (∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false)
    | .y p | .pendY p => τ (litVar Φ p.1.1.1 p.1.1.2) = true}

private lemma compA_subset_compl (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    compA Φ τ ⊆ (assignmentSep Φ τ (traversableClauses Φ τ))ᶜ := by
  intro x hx hxS
  cases x with
  | b | w _ _ | pendB => exact hx
  | u _ _ =>
    change τ (litVar Φ _ _) = false at hx
    rw [u_mem_assignmentSep_iff] at hxS
    exact Bool.noConfusion (hx.symm.trans hxS)
  | c _ =>
    rw [c_mem_assignmentSep_iff, mem_traversableClauses_iff] at hxS
    exact hx.1 hxS
  | a | v _ _ | y _ | pendA | pendV _ _ | pendY _ =>
    simp [assignmentSep, trueVerts, falseVerts] at hxS

private lemma compB_subset_compl (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    compB Φ τ ⊆ (assignmentSep Φ τ (traversableClauses Φ τ))ᶜ := by
  intro x hx hxS
  cases x with
  | a | u _ _ | pendA => exact hx
  | w _ _ =>
    change τ (litVar Φ _ _) = true at hx
    rw [w_mem_assignmentSep_iff] at hxS
    exact Bool.noConfusion (hx.symm.trans hxS)
  | c _ =>
    rw [c_mem_assignmentSep_iff, mem_traversableClauses_iff] at hxS
    exact hx.1 hxS
  | b | v _ _ | y _ | pendB | pendV _ _ | pendY _ =>
    simp [assignmentSep, trueVerts, falseVerts] at hxS

private lemma disjoint_compA_compB (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Disjoint (compA Φ τ) (compB Φ τ) := by
  rw [Set.disjoint_left]
  intro x hA hB
  cases x with
  | a | u _ _ | pendA => exact hB
  | b | w _ _ | pendB => exact hA
  | c _ => exact hB.2 hA.2
  | v _ _ | y _ | pendV _ _ | pendY _ => exact Bool.noConfusion (hA.symm.trans hB)

private lemma compA_union_compB (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    compA Φ τ ∪ compB Φ τ = (assignmentSep Φ τ (traversableClauses Φ τ))ᶜ := by
  ext x
  cases x with
  | a | pendA =>
    exact ⟨fun _ ↦ by simp [assignmentSep, trueVerts, falseVerts], fun _ ↦ Or.inl trivial⟩
  | b | pendB =>
    exact ⟨fun _ ↦ by simp [assignmentSep, trueVerts, falseVerts], fun _ ↦ Or.inr trivial⟩
  | u j i =>
    rw [Set.mem_compl_iff, u_mem_assignmentSep_iff, Bool.not_eq_true]
    exact ⟨fun h ↦ h.elim id False.elim, fun h ↦ Or.inl h⟩
  | w j i =>
    rw [Set.mem_compl_iff, w_mem_assignmentSep_iff, Bool.not_eq_false]
    exact ⟨fun h ↦ h.elim False.elim id, fun h ↦ Or.inr h⟩
  | v j i | pendV j i =>
    refine ⟨fun _ ↦ by simp [assignmentSep, trueVerts, falseVerts], fun _ ↦ ?_⟩
    change τ (litVar Φ j i) = false ∨ τ (litVar Φ j i) = true
    cases τ (litVar Φ j i) <;> simp
  | c j =>
    rw [Set.mem_compl_iff, c_mem_assignmentSep_iff, mem_traversableClauses_iff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    by_cases hex : ∃ i : Fin 3, litPol Φ j i = false ∧ τ (litVar Φ j i) = false
    · exact Or.inl ⟨h, hex⟩
    · exact Or.inr ⟨h, hex⟩
  | y p | pendY p =>
    refine ⟨fun _ ↦ by simp [assignmentSep, trueVerts, falseVerts], fun _ ↦ ?_⟩
    change τ (litVar Φ p.1.1.1 p.1.1.2) = false ∨ τ (litVar Φ p.1.1.1 p.1.1.2) = true
    cases τ (litVar Φ p.1.1.1 p.1.1.2) <;> simp

private lemma isAntiCompleteBetween_compA_compB (Φ : ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    (reductionGraph Φ).IsAntiCompleteBetween (compA Φ τ) (compB Φ τ) := by
  intro x hA z hB hadj
  cases x with
  | a | pendA => cases z <;> first | exact False.elim hadj | exact hB
  | b | w _ _ | pendB => exact hA
  | u j i =>
    change τ (litVar Φ j i) = false at hA
    cases z with
    | a => exact hB
    | v _ _ | y _ => rcases hadj with ⟨rfl, rfl⟩; exact Bool.noConfusion (hA.symm.trans hB)
    | c j' => rcases hadj with ⟨hjj, hpol⟩; subst hjj; exact hB.2 ⟨i, hpol, hA⟩
    | _ => exact False.elim hadj
  | v j i =>
    change τ (litVar Φ j i) = false at hA
    cases z with
    | u _ _ => exact hB
    | w _ _ | pendV _ _ => rcases hadj with ⟨rfl, rfl⟩; exact Bool.noConfusion (hA.symm.trans hB)
    | _ => exact False.elim hadj
  | c j =>
    cases z with
    | u _ _ => exact hB
    | w j' i => rcases hadj with ⟨rfl, hpol⟩; exact hA.1 ⟨hA.2, ⟨i, hpol, hB⟩⟩
    | _ => exact False.elim hadj
  | y p =>
    change τ (litVar Φ p.1.1.1 p.1.1.2) = false at hA
    cases z with
    | u _ _ => exact hB
    | w j i =>
      rcases hadj with ⟨rfl, rfl⟩; rw [p.2.2] at hA; exact Bool.noConfusion (hA.symm.trans hB)
    | pendY p' =>
      change p' = p at hadj; subst hadj; exact Bool.noConfusion (hA.symm.trans hB)
    | _ => exact False.elim hadj
  | pendV j i =>
    change τ (litVar Φ j i) = false at hA
    cases z with
    | v _ _ => rcases hadj with ⟨rfl, rfl⟩; exact Bool.noConfusion (hA.symm.trans hB)
    | _ => exact False.elim hadj
  | pendY p =>
    change τ (litVar Φ p.1.1.1 p.1.1.2) = false at hA
    cases z with
    | y p' => change p = p' at hadj; subst hadj; exact Bool.noConfusion (hA.symm.trans hB)
    | _ => exact False.elim hadj

private lemma connected_induce_compA (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    ((reductionGraph Φ).induce (compA Φ τ)).Connected := by
  have ha : ReductionVert.a ∈ compA Φ τ := trivial
  have hreach_u : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hu : .u j i ∈ compA Φ τ),
      ((reductionGraph Φ).induce (compA Φ τ)).Reachable ⟨.a, ha⟩ ⟨.u j i, hu⟩ :=
    fun _ _ _ ↦ Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) trivial
  have hreach_v : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hv : .v j i ∈ compA Φ τ),
      ((reductionGraph Φ).induce (compA Φ τ)).Reachable ⟨.a, ha⟩ ⟨.v j i, hv⟩ :=
    fun j i hv ↦ (hreach_u j i hv).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) ⟨rfl, rfl⟩)
  have hreach_y : ∀ (p : ConflictPair Φ) (hy : .y p ∈ compA Φ τ),
      ((reductionGraph Φ).induce (compA Φ τ)).Reachable ⟨.a, ha⟩ ⟨.y p, hy⟩ :=
    fun p hy ↦ (hreach_u p.1.1.1 p.1.1.2 hy).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) (adj_u_y Φ p))
  refine connected_of_forall_reachable ⟨.a, ha⟩ ?_
  rintro ⟨x, hx⟩
  cases x with
  | a => exact .refl _
  | b | w _ _ | pendB => exact False.elim hx
  | u j i => exact hreach_u j i hx
  | v j i => exact hreach_v j i hx
  | c j =>
    obtain ⟨_, i, hpol, hval⟩ := hx
    exact (hreach_u j i hval).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) ⟨rfl, hpol⟩)
  | y p => exact hreach_y p hx
  | pendA => exact Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) trivial
  | pendV j i =>
    exact (hreach_v j i hx).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) ⟨rfl, rfl⟩)
  | pendY p =>
    exact (hreach_y p hx).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compA Φ τ)) (adj_y_pendY Φ p))

private lemma connected_induce_compB {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ((reductionGraph Φ).induce (compB Φ τ)).Connected := by
  have hb : ReductionVert.b ∈ compB Φ τ := trivial
  have hreach_w : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hw : .w j i ∈ compB Φ τ),
      ((reductionGraph Φ).induce (compB Φ τ)).Reachable ⟨.b, hb⟩ ⟨.w j i, hw⟩ :=
    fun _ _ _ ↦ Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) trivial
  have hreach_v : ∀ (j : Fin Φ.clauses.length) (i : Fin 3) (hv : .v j i ∈ compB Φ τ),
      ((reductionGraph Φ).induce (compB Φ τ)).Reachable ⟨.b, hb⟩ ⟨.v j i, hv⟩ :=
    fun j i hv ↦ (hreach_w j i hv).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) ⟨rfl, rfl⟩)
  have hreach_y : ∀ (p : ConflictPair Φ) (hy : .y p ∈ compB Φ τ),
      ((reductionGraph Φ).induce (compB Φ τ)).Reachable ⟨.b, hb⟩ ⟨.y p, hy⟩ := by
    intro p hy
    have hw : ReductionVert.w p.1.2.1 p.1.2.2 ∈ compB Φ τ := by
      change τ (litVar Φ p.1.2.1 p.1.2.2) = true; rw [← p.2.2]; exact hy
    exact (hreach_w p.1.2.1 p.1.2.2 hw).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) (adj_w_y Φ p))
  refine connected_of_forall_reachable ⟨.b, hb⟩ ?_
  rintro ⟨x, hx⟩
  cases x with
  | a | u _ _ | pendA => exact False.elim hx
  | b => exact .refl _
  | v j i => exact hreach_v j i hx
  | w j i => exact hreach_w j i hx
  | c j =>
    obtain ⟨i, hi⟩ := (clause_satisfies_iff_exists_fin3 Φ j τ).mp (hτ _ (List.getElem_mem j.2))
    cases hpol : litPol Φ j i
    · rw [hpol] at hi; exact (hx.2 ⟨i, hpol, hi⟩).elim
    · rw [hpol] at hi
      exact (hreach_w j i hi).trans
        (Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) ⟨rfl, hpol⟩)
  | y p => exact hreach_y p hx
  | pendB => exact Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) trivial
  | pendV j i =>
    exact (hreach_v j i hx).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) ⟨rfl, rfl⟩)
  | pendY p =>
    exact (hreach_y p hx).trans
      (Adj.reachable (G := (reductionGraph Φ).induce (compB Φ τ)) (adj_y_pendY Φ p))

private lemma isFullComponentOf_compA (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    (reductionGraph Φ).IsFullComponentOf
      (assignmentSep Φ τ (traversableClauses Φ τ)) (compA Φ τ) := by
  refine ⟨compA_subset_compl Φ τ, connected_induce_compA Φ τ, fun u hu v hv ↦ ?_, ?_⟩
  · have hv_union : v ∈ compA Φ τ ∪ compB Φ τ := compA_union_compB Φ τ ▸ hv.1
    exact isAntiCompleteBetween_compA_compB Φ τ hu (hv_union.resolve_left hv.2)
  · intro z hzS
    refine ⟨fun hzA ↦ compA_subset_compl Φ τ hzA hzS, ?_⟩
    rcases hzS with (⟨j, i, hval, rfl⟩ | ⟨j, i, hval, rfl⟩) | ⟨j, hj, rfl⟩
    · exact ⟨.a, trivial, trivial⟩
    · exact ⟨.v j i, hval, ⟨rfl, rfl⟩⟩
    · obtain ⟨⟨i, hpol, hval⟩, _⟩ := hj
      exact ⟨.u j i, hval, ⟨rfl, hpol⟩⟩

private lemma isFullComponentOf_compB {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    (reductionGraph Φ).IsFullComponentOf
      (assignmentSep Φ τ (traversableClauses Φ τ)) (compB Φ τ) := by
  refine ⟨compB_subset_compl Φ τ, connected_induce_compB hτ, fun u hu v hv hadj ↦ ?_, ?_⟩
  · have hv_union : v ∈ compA Φ τ ∪ compB Φ τ := compA_union_compB Φ τ ▸ hv.1
    exact isAntiCompleteBetween_compA_compB Φ τ (hv_union.resolve_right hv.2) hu hadj.symm
  · intro z hzS
    refine ⟨fun hzB ↦ compB_subset_compl Φ τ hzB hzS, ?_⟩
    rcases hzS with (⟨j, i, hval, rfl⟩ | ⟨j, i, hval, rfl⟩) | ⟨j, hj, rfl⟩
    · exact ⟨.v j i, hval, ⟨rfl, rfl⟩⟩
    · exact ⟨.b, trivial, trivial⟩
    · obtain ⟨_, i', hpol', hval'⟩ := hj
      exact ⟨.w j i', hval', ⟨rfl, hpol'⟩⟩

/-- For any satisfying truth assignment `τ` of `Φ`, the set
`assignmentSep Φ τ (traversableClauses Φ τ)` is an inclusion-wise minimal separator of
`reductionGraph Φ`. -/
theorem isInclMinimalSeparator_assignmentSep_traversableClauses {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    IsInclMinimalSeparator (reductionGraph Φ) (assignmentSep Φ τ (traversableClauses Φ τ)) :=
  isInclMinimalSeparator_of_two_full_components_partition
    (isFullComponentOf_compA Φ τ) (isFullComponentOf_compB hτ)
    (disjoint_compA_compB Φ τ) (compA_union_compB Φ τ)

/-- For any satisfying truth assignment `τ` of `Φ`, the set
`assignmentSep Φ τ (traversableClauses Φ τ)` is a minimal `a`–`b` vertex separator of
`reductionGraph Φ`. -/
theorem isMinVertexSep_a_b_assignmentSep_traversableClauses {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    (reductionGraph Φ).IsMinVertexSep .a .b (assignmentSep Φ τ (traversableClauses Φ τ)) :=
  isMinVertexSep_iff_exists_isFullComponentOf.mpr
    ⟨compA Φ τ, compB Φ τ, isFullComponentOf_compA Φ τ, isFullComponentOf_compB hτ,
      disjoint_compA_compB Φ τ, trivial, trivial⟩

/-- If `τ` is a satisfying truth assignment of a 3-SAT instance `Φ` with at least two clauses
(`2 ≤ Φ.clauses.length`), then there exists a set of clause indices
`J : Set (Fin Φ.clauses.length)` such that `assignmentSep Φ τ J` is an inclusion-wise minimal
separator of `reductionGraph Φ` of size at least `4`. -/
theorem lemma_sat (hm : 2 ≤ Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ∃ J : Set (Fin Φ.clauses.length),
      IsInclMinimalSeparator (reductionGraph Φ) (assignmentSep Φ τ J) ∧
        4 ≤ (assignmentSep Φ τ J).ncard := by
  refine ⟨traversableClauses Φ τ, isInclMinimalSeparator_assignmentSep_traversableClauses hτ, ?_⟩
  rw [ncard_assignmentSep]; omega

/-- For any 3-SAT instance `Φ` with at least two clauses (`2 ≤ Φ.clauses.length`), the reduction
graph `reductionGraph Φ` has an inclusion-wise minimal separator of size at least `4` if and only
if `Φ` is satisfiable. -/
theorem exists_isInclMinimalSeparator_ncard_ge_four_iff_isSatisfiable
    (hm : 2 ≤ Φ.clauses.length) :
    (∃ S : Set (ReductionVert Φ),
      IsInclMinimalSeparator (reductionGraph Φ) S ∧ 4 ≤ S.ncard) ↔
      Φ.IsSatisfiable := by
  refine ⟨fun ⟨S, hS, hcard⟩ ↦ (lemma_sep hS hcard).2, fun ⟨τ, hτ⟩ ↦ ?_⟩
  obtain ⟨J, hJ, hcard⟩ := lemma_sat hm hτ
  exact ⟨assignmentSep Φ τ J, hJ, hcard⟩

/-- The concrete truth assignment `fig3Assignment` satisfies every clause of `fig3Formula`. -/
theorem fig3Assignment_satisfies_fig3Formula :
    ∀ c ∈ fig3Formula.clauses, c.Satisfies fig3Assignment := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact Or.inl rfl
  · rcases List.mem_singleton.mp hc' with rfl
    exact Or.inr (Or.inr rfl)

/-- The concrete 3-CNF instance `fig3Formula` is satisfiable. -/
theorem fig3Formula_isSatisfiable : fig3Formula.IsSatisfiable :=
  ⟨fig3Assignment, fig3Assignment_satisfies_fig3Formula⟩

/-- For `(fig3Formula, fig3Assignment)`, the set of traversable clauses is `{⟨0, by decide⟩}`. -/
theorem fig3Formula_traversableClauses_eq :
    traversableClauses fig3Formula fig3Assignment = {⟨0, by decide⟩} := by
  ext j
  simp only [Set.mem_singleton_iff, Fin.ext_iff]
  fin_cases j
  · exact ⟨fun _ ↦ rfl, fun _ ↦ fig3Formula_clause0_traversable⟩
  · exact ⟨fun h ↦ (fig3Formula_clause1_not_traversable h).elim, fun h ↦ by cases h⟩

/-- Non-vacuity witness: `assignmentSep` for `(fig3Formula, fig3Assignment)` at
`traversableClauses fig3Formula fig3Assignment` is an inclusion-wise minimal separator of
`reductionGraph fig3Formula` of cardinality `7`. -/
theorem fig3Formula_assignmentSep_isInclMinimalSeparator_and_ncard :
    IsInclMinimalSeparator (reductionGraph fig3Formula)
        (assignmentSep fig3Formula fig3Assignment
          (traversableClauses fig3Formula fig3Assignment)) ∧
      (assignmentSep fig3Formula fig3Assignment
        (traversableClauses fig3Formula fig3Assignment)).ncard = 7 := by
  refine ⟨isInclMinimalSeparator_assignmentSep_traversableClauses
    fig3Assignment_satisfies_fig3Formula, ?_⟩
  have hcard := ncard_assignmentSep fig3Formula fig3Assignment
    (traversableClauses fig3Formula fig3Assignment)
  rw [hcard, fig3Formula_traversableClauses_eq, Set.ncard_singleton]
  rfl

end LemmaSat

end Papers.arxiv_2308_15444
