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

public import Papers.arxiv_2311_10440.Examples

/-!
# Formal Analysis of Minor Exposition and Pseudocode Edge Cases

Provides machine-checked `*_counterexample` theorems for three minor exposition/pseudocode edge
cases in `main.tex`, each paired with the repaired definitions and
theorems in `NaturalDeduction.lean`, `ParallelVerification.lean`, and `Topologies.lean`:
1. **Asymmetric `¬I` / `¬E` schemata in Figure 1 (`main.tex:180-186, 212-220`)**:
   - `printed_negation_incompleteness_counterexample`: under the literal printed Figure 1 rules
     (`PrintedDerivable`), where the negated premise `Σ ⊢ ¬ψ` has no discharge slot, no negated
     formula `∅ ⊢ ¬φ` (such as `¬(p ∧ ¬p)`) and no law of excluded middle `∅ ⊢ p ∨ ¬p` is
     derivable, whereas both are valid classical tautologies derivable in `NDDerivable`.
   - `printed_negElim_figure2_counterexample`: node `B_6` of Figure 2 (`main.tex:212-220, 424`)
     discharges `¬B` from the negated premise `{¬B, ¬A} ⊢ ¬A`, which cannot match Figure 1's
     asymmetric `¬E` schema, whereas `figure2ProofGraph` is valid under symmetric discharge.
2. **Literal `AllNodes[numSyntaxVerified + threadId]` index in Algorithm 3 (`main.tex:626,
   639-652, 676-704`)**:
   - `alg3_literal_index_figure5_counterexample`: tracing Algorithm 3's literal offset
     `numSyntaxVerified + threadId` on Figure 5's 6-layer sizes `[8, 9, 4, 2, 2, 1]` with `3`
     threads accesses index `2 < 8` inside Layer 0 at iteration 0 and exceeds `AllNodes.length =
     26` (`27 + 2 = 29 ≥ 26`) at Layer 4, whereas `verifyLoadBalance` uses a bounds-checked tail
     cursor.
3. **DANT vertex-count boundary formulas in Section 4 (`main.tex:811-812, 824, 854-855`)**:
   - `treeDANT_h16_vertex_count_counterexample`: `Tree (16)` has `2 ^ 17 - 1 = 131,071 ≠ 2 ^ 16`
     total vertices (`2 ^ 16` is the Layer-0 assumption count).
   - `branchDANT_one_card_counterexample`: `Parallel Branches (1, n)` has `n + 1` vertices rather
     than `n` (`Straight Line (n)`), matching `Straight Line (n + 1)`.
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

/-! ### 1. Figure 1 Asymmetric Negation Rules vs. Classical Completeness & Figure 2 -/

/-- Non-classical 2-valued valuation assigning `false` to every atom and every negated formula
`.neg _`, while interpreting `∧, ∨, →, ↔` by their standard Boolean truth tables. -/
def negFalseEval {α : Type*} : Formula α → Bool
  | .atom _ => false
  | .neg _ => false
  | .conj φ ψ => negFalseEval φ && negFalseEval ψ
  | .disj φ ψ => negFalseEval φ || negFalseEval ψ
  | .imp φ ψ => (!negFalseEval φ) || negFalseEval ψ
  | .iff φ ψ => negFalseEval φ == negFalseEval ψ

/-- Invariant of the literal printed Figure 1 calculus (`PrintedDerivable`): because `¬I` and `¬E`
require an undischarged premise `Γ₂ ⊢ ¬ψ` (`main.tex:180-181`), `PrintedDerivable` preserves
`negFalseEval = true` from assumptions to conclusions. -/
theorem printedDerivable_preserves_negFalseEval {α : Type*} [DecidableEq α]
    {Γ : Finset (Formula α)} {χ : Formula α} (h : PrintedDerivable Γ χ)
    (hΓ : ∀ γ ∈ Γ, negFalseEval γ = true) :
    negFalseEval χ = true := by
  induction h with
  | assume φ =>
      exact hΓ φ (Finset.mem_singleton_self φ)
  | conjIntro _ _ ihψ ihφ =>
      have hψ := ihψ (fun θ hθ => hΓ θ (Finset.mem_union_left _ hθ))
      have hφ := ihφ (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp [negFalseEval, hφ, hψ]
  | conjElimLeft _ ih =>
      have hc := ih hΓ
      simp only [negFalseEval, Bool.and_eq_true] at hc
      exact hc.1
  | conjElimRight _ ih =>
      have hc := ih hΓ
      simp only [negFalseEval, Bool.and_eq_true] at hc
      exact hc.2
  | disjIntroLeft _ _ ih =>
      simp [negFalseEval, ih hΓ]
  | disjIntroRight _ _ ih =>
      simp [negFalseEval, ih hΓ]
  | disjElim _ _ _ ihΔ ih₁ ih₂ =>
      have hΔ := ihΔ (fun θ hθ => hΓ θ (Finset.mem_union_left _ (Finset.mem_union_left _ hθ)))
      simp only [negFalseEval, Bool.or_eq_true] at hΔ
      rcases hΔ with hψ | hφ
      · apply ih₁
        intro θ hθ
        rcases Finset.mem_union.mp hθ with hθ₁ | hθψ
        · exact hΓ θ (Finset.mem_union_left _ (Finset.mem_union_right _ hθ₁))
        · rw [Finset.mem_singleton.mp hθψ]
          exact hψ
      · apply ih₂
        intro θ hθ
        rcases Finset.mem_union.mp hθ with hθ₂ | hθφ
        · exact hΓ θ (Finset.mem_union_right _ hθ₂)
        · rw [Finset.mem_singleton.mp hθφ]
          exact hφ
  | impIntro _ ih =>
      rename_i Γ₁ φ ψ _
      cases hφ : negFalseEval φ
      · simp [negFalseEval, hφ]
      · have hψ : negFalseEval ψ = true := by
          apply ih
          intro θ hθ
          rcases Finset.mem_union.mp hθ with hθΓ | hθφ
          · exact hΓ θ hθΓ
          · rw [Finset.mem_singleton.mp hθφ]
            exact hφ
        simp [negFalseEval, hφ, hψ]
  | impElim _ _ ihφ ihImp =>
      have hφ := ihφ (fun θ hθ => hΓ θ (Finset.mem_union_left _ hθ))
      have hImp := ihImp (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp only [negFalseEval, hφ, Bool.not_true, Bool.false_or] at hImp
      exact hImp
  | negIntro _ _ _ ihNeg =>
      have hFalse := ihNeg (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp [negFalseEval] at hFalse
  | negElim _ _ _ ihNeg =>
      have hFalse := ihNeg (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp [negFalseEval] at hFalse
  | iffIntro _ _ ih₁ ih₂ =>
      rename_i Γ₁ Γ₂ φ ψ _ _
      by_cases hφ : negFalseEval φ = true
      · have hψ : negFalseEval ψ = true := by
          apply ih₁
          intro θ hθ
          rcases Finset.mem_union.mp hθ with hθ₁ | hθφ
          · exact hΓ θ (Finset.mem_union_left _ hθ₁)
          · rw [Finset.mem_singleton.mp hθφ]
            exact hφ
        simp [negFalseEval, hφ, hψ]
      · have hφF : negFalseEval φ = false := Bool.eq_false_iff.mpr hφ
        by_cases hψ : negFalseEval ψ = true
        · have hφT : negFalseEval φ = true := by
            apply ih₂
            intro θ hθ
            rcases Finset.mem_union.mp hθ with hθ₂ | hθψ
            · exact hΓ θ (Finset.mem_union_right _ hθ₂)
            · rw [Finset.mem_singleton.mp hθψ]
              exact hψ
          rw [hφF] at hφT
          cases hφT
        · have hψF : negFalseEval ψ = false := Bool.eq_false_iff.mpr hψ
          simp [negFalseEval, hφF, hψF]
  | iffElimLeft _ _ ihφ ihIff =>
      have hφ := ihφ (fun θ hθ => hΓ θ (Finset.mem_union_left _ hθ))
      have hIff := ihIff (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp only [negFalseEval, hφ, beq_iff_eq] at hIff
      exact hIff.symm
  | iffElimRight _ _ ihψ ihIff =>
      have hψ := ihψ (fun θ hθ => hΓ θ (Finset.mem_union_left _ hθ))
      have hIff := ihIff (fun θ hθ => hΓ θ (Finset.mem_union_right _ hθ))
      simp only [negFalseEval, hψ, beq_iff_eq] at hIff
      exact hIff

/-- **Counterexample 1a (`main.tex:180-186`)**: Under the literal asymmetric `¬I`/`¬E` rules of
Figure 1 (`PrintedDerivable`), classical tautologies `¬(p ∧ ¬p)` and `p ∨ ¬p` are NOT derivable
from `∅`, refuting literal equivalence of the printed Figure 1 schemata with Prawitz's classical
natural deduction, whereas both are derivable in our symmetric-discharge `NDDerivable` calculus. -/
theorem printed_negation_incompleteness_counterexample {α : Type*} [DecidableEq α] (p : α) :
    let nonContradiction : Formula α := .neg (.conj (.atom p) (.neg (.atom p)))
    let excludedMiddle : Formula α := .disj (.atom p) (.neg (.atom p))
    ¬ PrintedDerivable ∅ nonContradiction ∧
      ¬ PrintedDerivable ∅ excludedMiddle ∧
      NDDerivable ∅ nonContradiction ∧
      NDDerivable ∅ excludedMiddle := by
  intro nonContradiction excludedMiddle
  have hVacuous : ∀ γ ∈ (∅ : Finset (Formula α)), negFalseEval γ = true := by
    intro _ hMem
    simp at hMem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hDer
    have hEval := printedDerivable_preserves_negFalseEval hDer hVacuous
    simp [nonContradiction, negFalseEval] at hEval
  · intro hDer
    have hEval := printedDerivable_preserves_negFalseEval hDer hVacuous
    simp [excludedMiddle, negFalseEval] at hEval
  · rw [ndDerivable_empty_iff_isSemanticTautology]
    intro v _
    simp only [nonContradiction, Formula.eval_neg, Formula.eval_conj, Formula.eval_atom]
    cases v p
    · rfl
    · rfl
  · rw [ndDerivable_empty_iff_isSemanticTautology]
    intro v _
    simp only [excludedMiddle, Formula.eval_disj, Formula.eval_neg, Formula.eval_atom]
    cases v p
    · rfl
    · rfl

/-- **Counterexample 1b (`main.tex:181, 212-220, 424`)**: In Figure 2, step `B_6` applies `¬E` to
premises `{¬B, ¬A} ⊢ ¬A` (parent `4`) and `{A} ⊢ A` (parent `5`) to conclude `{¬A, A} ⊢ B`. Under
Figure 1's literal asymmetric `¬E` schema (`Γ₁ ∪ {¬B}` for the `A` premise and undischarged `Γ₂`
for the `¬A` premise), `Γ₂ = {¬B, ¬A}` forces `¬B ∈ Γ₁ ∪ Γ₂`, so `Γ₁ ∪ Γ₂ ≠ {¬A, A}`. -/
theorem printed_negElim_figure2_counterexample :
    (¬ ∃ Γ₁ Γ₂ : Finset (Formula Fig2Atom),
        Γ₁ ∪ {.neg (.atom .B)} = {.atom .A} ∧
          Γ₂ = {.neg (.atom .B), .neg (.atom .A)} ∧
          Γ₁ ∪ Γ₂ = {.neg (.atom .A), .atom .A}) ∧
      figure2ProofGraph.IsValidProofGraph := by
  refine ⟨?_, figure2ProofGraph_verified.1⟩
  rintro ⟨Γ₁, Γ₂, _, hΓ₂, hUnion⟩
  have hMem : Formula.neg (.atom Fig2Atom.B) ∈ Γ₁ ∪ Γ₂ := by
    rw [hΓ₂]
    simp
  rw [hUnion] at hMem
  revert hMem
  decide

/-! ### 2. Algorithm 3 Literal Offset `numSyntaxVerified + threadId` (`main.tex:626-653`) -/

/-- Literal `numSyntaxVerified` accumulator of Algorithm 3 (`main.tex:626, 639-652`): on each
layer of size `nl` across `T` threads, each of the `nl` layer items adds `1` while each
underloaded thread (`underloadedThreadCount nl T` threads) adds an extra `1` (`threadIter = 2`). -/
def alg3LiteralOffsets (T : ℕ) : List ℕ → List ℕ
  | [] => []
  | nl :: rest =>
      let step := nl + underloadedThreadCount nl T
      0 :: (alg3LiteralOffsets T rest).map (step + ·)

/-- Cumulative `numSyntaxVerified` values at the start of Layers `0 .. 5` on Figure 5's layer sizes
`[8, 9, 4, 2, 2, 1]` with `T = 3` threads (`[0, 9, 18, 24, 27, 30]`). -/
def fig5Alg3Offsets : List ℕ :=
  alg3LiteralOffsets 3 ([8, 9, 4, 2, 2, 1])

/-- **Counterexample 2 (`main.tex:626, 640-652, 676-704`)**: On `figure5ProofGraph` (`26` total
nodes, layer sizes `[8, 9, 4, 2, 2, 1]`) with `T = 3` threads:
1. At Layer `0` (`nl = 8`, `numSyntaxVerified = 0`), underloaded `threadId = 2` (`8 % 3 ≤ 2 < 3`)
   indexes `AllNodes[0 + 2] = AllNodes[2]`, which is inside Layer `0` (`2 < 8`) rather than a
   future layer (`main.tex:662`).
2. At Layer `4` (`nl = 2`), `numSyntaxVerified = 27` and underloaded `threadId = 2` indexes
   `AllNodes[27 + 2] = AllNodes[29]`, exceeding `AllNodes.length = 26` (out-of-bounds), whereas
   our bounds-checked `verifyLoadBalance` succeeds (`= true`). -/
theorem alg3_literal_index_figure5_counterexample :
    let allNodesLen := (figure5ProofGraph.layerMap figure5ProofGraph_isAcyclic).flatten.length
    allNodesLen = 26 ∧
      fig5Alg3Offsets = [0, 9, 18, 24, 27, 30] ∧
      8 % 3 ≤ 2 ∧ 2 < 3 ∧
      0 + 2 < 8 ∧
      27 + 2 > allNodesLen ∧
      verifyLoadBalance 3 figure5ProofGraph figure5ProofGraph_isAcyclic = true := by
  intro allNodesLen
  have hLen : allNodesLen = 26 := by
    dsimp only [allNodesLen]
    rw [figure5ProofGraph_layerMap]
    decide
  refine ⟨hLen, by decide, by decide, by decide, by decide, ?_,
    figure5ProofGraph_verified.2.2.2.2.1⟩
  rw [hLen]
  decide

/-! ### 3. Section 4 DANT Vertex-Count Boundary Statements (`main.tex:824, 854-855`) -/

/-- **Counterexample 3a (`main.tex:854-855`)**: `Tree (16)` has `2 ^ 17 - 1 = 131,071` total
vertices rather than `2 ^ 16 = 65,536` (`2 ^ 16` is the Layer-0 assumption count). -/
theorem treeDANT_h16_vertex_count_counterexample :
    (treeDANT 16).nodeList.length ≠ 2 ^ 16 ∧
      (treeDANT 16).nodeList.length = 2 ^ 17 - 1 ∧
      ((treeDANT 16).layerNodesList (treeDANT_isAcyclic 16) 0).length = 2 ^ 16 := by
  refine ⟨?_, ?_, treeDANT_assumption_count 16⟩
  · rw [treeDANT_nodeList_length 16]
    decide
  · exact treeDANT_nodeList_length 16

/-- **Counterexample 3b (`main.tex:811-812, 824`)**: `Parallel Branches (1, n)` has `n + 1`
vertices (`1` assumption plus `n` disjunction introductions), so its vertex count never equals that
of `Straight Line (n)` (`n` vertices), and instead matches `Straight Line (n + 1)`. -/
theorem branchDANT_one_card_counterexample (n : ℕ) :
    (branchDANT 1 n).nodeList.length ≠ (straightDANT n).nodeList.length ∧
      (branchDANT 1 n).nodeList.length = (straightDANT (n + 1)).nodeList.length := by
  rw [branchDANT_nodeList_length Nat.one_pos, straightDANT_nodeList_length,
    straightDANT_nodeList_length]
  omega

end

end Papers.arxiv_2311_10440
