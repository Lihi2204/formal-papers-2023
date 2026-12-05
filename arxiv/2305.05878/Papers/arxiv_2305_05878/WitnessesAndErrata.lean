module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Kinkar Chandra Das, "On
   Zagreb indices of graphs", arXiv:2305.05878, https://arxiv.org/abs/2305.05878. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05878.MainResults

/-!
# Intended-Domain Witnesses, Order-4 Classification, and Proof Discrepancy Counterexamples

Concrete intended-domain witnesses, exact order-4 Zagreb class cardinalities, and compiling
counterexamples for the two proof discrepancies identified in Section 2 (Proof of Theorem
`\label{1k1}`) of Batmend Horoldagva and Kinkar Chandra Das, *On Zagreb indices of graphs*
(`arXiv:2305.05878`):

1. **Concrete witnesses across all three Zagreb classes (`A`, `B`, `C`)**:
   - `classAGraphNine` ($K_3 \cup K_{1,5}$ on `Fin 9`, $n = 9$, $m = 8$, $M_1 = 42$, $M_2 = 37$,
     $8 \cdot 42 = 336 > 333 = 9 \cdot 37$): non-degenerate positive-edge irregular witness in
     `inZagrebClassA` and `inZagrebPosClassA`, with `classAGraphNineᶜ ∈ inZagrebClassC`.
   - `starGraphFour` ($K_{1,3}$ on `Fin 4`, $n = 4$, $m = 3$, $M_1 = 12$, $M_2 = 9$): non-regular
     positive-edge witness in `inZagrebClassB` and `inZagrebPosClassB`, with
     `starGraphFourᶜ ∈ inZagrebClassC`.
   - `matchingTwoFour` ($2K_2$ on `Fin 4`, $1$-regular) and `cycleFour` ($C_4$ on `Fin 4`,
     $2$-regular): positive-edge regular witnesses in `inZagrebClassB` and `inZagrebPosClassB`.
   - `pawGraph` and `singleEdgeGraph 5`: positive-edge witnesses in `inZagrebPosClassC`.
2. **Exact order-4 class cardinalities and unconditional conjecture verification**:
   - `unlabeledGraphCount_four`: `SimpleGraph.unlabeledGraphCount 4 = 11` via Burnside's lemma.
   - `card_zagrebClassA_four` (`#(zagrebClassA 4) = 0`), `card_zagrebPosClassA_four`
     (`#(zagrebPosClassA 4) = 0`), `card_zagrebClassB_four` (`#(zagrebClassB 4) = 5`),
     `card_zagrebPosClassB_four` (`#(zagrebPosClassB 4) = 4`), and `card_zagrebClassC_four`
     (`#(zagrebClassC 4) = 6`).
   - Unconditional verification of `ZagrebRatioConjectureFor` for `n = 4`
     (`zagrebRatioConjectureFor_four`, `pos_zagrebRatioConjectureFor_four`) and for all `0 < n ≤ 4`
     (`zagrebRatioConjectureFor_of_pos_le_four`), yielding `zagrebRatioConjecture_iff_four_lt`.
3. **Compiling counterexamples for Section 2 proof discrepancies**:
   - `erratum_one_counterexample_fin_four` and `erratum_one_counterexample`: refutes the claim
     in the proof of Theorem `\label{1k1}` (`main.tex`, line 297) that any $G \in A \cup B$
     corresponding to $H \cong K_n - e$ must correspond via $\overline{G} \cong H$; for all
     $n > 3$, $G = K_n \in B^+$ corresponds to $K_n - e \cong H$ under single-edge deletion
     while $\overline{K}_n \not\cong H$.
   - `erratum_two_edgeless_no_edge` and `erratum_two_mixed_surgery_collision`: documents why the
     $0$-regular edgeless graph $\overline{K}_n \in B$ (`main.tex`, lines 285–287) admits no edge
     $e \in E(\overline{K}_n)$ for $G_1 - e$ and why mixed surgery choices ($G_1 + e$ vs $G_2 - e$)
     collide ($\overline{K}_4 + e \cong 2K_2 \cup 2K_1 \cong 2K_2 - e$ and
     $C_4 + e \cong K_4 - e$).

## Main declarations

- Class `A`, `B`, `C` witnesses (`Papers.arxiv_2305_05878`): `classAGraphNine`,
  `inZagrebClassA_classAGraphNine`, `inZagrebPosClassA_classAGraphNine`,
  `not_isRegular_classAGraphNine`, `inZagrebClassC_compl_classAGraphNine`,
  `card_zagrebClassA_nine_pos`, `starGraphFour`, `inZagrebClassB_starGraphFour`,
  `inZagrebPosClassB_starGraphFour`, `not_isRegular_starGraphFour`,
  `inZagrebClassC_compl_starGraphFour`, `matchingTwoFour`, `inZagrebPosClassB_matchingTwoFour`,
  `cycleFour`, `inZagrebPosClassB_cycleFour`, `inZagrebPosClassC_pawGraph`,
  `inZagrebPosClassC_singleEdgeGraph_five`.
- Order-4 counts and conjecture verification (`Papers.arxiv_2305_05878`):
  `unlabeledGraphCount_four`, `zagrebClassA_four_eq_empty`, `card_zagrebClassA_four`,
  `card_zagrebPosClassA_four`, `card_zagrebClassB_four`, `card_zagrebPosClassB_four`,
  `card_zagrebClassC_four`, `zagrebRatioConjectureFor_four`, `pos_zagrebRatioConjectureFor_four`,
  `zagrebRatioConjectureFor_of_pos_le_four`, `zagrebRatioConjecture_iff_four_lt`.
- Proof discrepancy counterexamples (`Papers.arxiv_2305_05878`):
  `erratum_one_counterexample_fin_four`, `erratum_one_counterexample`,
  `erratum_two_edgeless_no_edge`, `erratum_two_mixed_surgery_collision`.

## Source correspondence

Corresponds to `arXiv:2305.05878`, Sections 1 and 2:
- Section 1 (`A`, `B`, `C`): `classAGraphNine`, `starGraphFour`, `matchingTwoFour`, `cycleFour`,
  `pawGraph`, `singleEdgeGraph 5`.
- Section 2, Proof of Theorem `\label{1k1}`, lines 285–287:
  `erratum_two_edgeless_no_edge`, `erratum_two_mixed_surgery_collision`.
- Section 2, Proof of Theorem `\label{1k1}`, line 297:
  `erratum_one_counterexample_fin_four`, `erratum_one_counterexample`.
- Section 2, Conjecture `\label{1pk1}`: `zagrebRatioConjectureFor_four`,
  `zagrebRatioConjectureFor_of_pos_le_four`, `zagrebRatioConjecture_iff_four_lt`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2305_05878

private lemma firstZagrebIndex_eq_natCast {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.firstZagrebIndex = ((∑ v : V, G.degree v ^ 2 : ℕ) : ℝ) := by
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  push_cast
  rfl

private lemma secondZagrebIndex_eq_natCast {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.secondZagrebIndex =
      ((∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e : ℕ) : ℝ) := by
  rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp

private def isoOfEqW {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

private lemma card_edgeFinset_eq_of_isoW {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : #G.edgeFinset = #H.edgeFinset := by
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)

/-! ### 1. Intended-Domain Witnesses in Zagreb Classes `A`, `B`, `C` -/

section ClassWitnesses

/-- The 9-vertex graph $K_3 \cup K_{1,5}$ on `Fin 9`: a triangle on `{0, 1, 2}` disjoint from
the star $K_{1,5}$ centered at `3` with leaves `{4, 5, 6, 7, 8}`. -/
def classAGraphNine : SimpleGraph (Fin 9) where
  Adj i j :=
    (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ (i.1 = 3 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hi, hj, hne⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨hj, hi, hne.symm⟩
    · exact Or.inr (Or.inr ⟨hj, hi⟩)
    · exact Or.inr (Or.inl ⟨hj, hi⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨h3, h4⟩ | ⟨h4, h3⟩
    · exact hne rfl
    · omega
    · omega⟩

instance instDecidableRelAdjClassAGraphNine : DecidableRel classAGraphNine.Adj := fun i j ↦
  if h : (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ (i.1 = 3 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 = 3) then
    isTrue h
  else
    isFalse h

@[simp]
theorem classAGraphNine_adj (i j : Fin 9) :
    classAGraphNine.Adj i j ↔
      (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ (i.1 = 3 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 = 3) :=
  Iff.rfl

/-- `classAGraphNine` ($K_3 \cup K_{1,5}$, `n = 9`, `m = 8`, `M_1 = 42`, `M_2 = 37`) belongs to
Zagreb class `A` (`8 * 42 = 336 > 333 = 9 * 37`). -/
theorem inZagrebClassA_classAGraphNine : inZagrebClassA classAGraphNine := by
  have hm : #classAGraphNine.edgeFinset = 8 := by decide
  have hm1 : classAGraphNine.firstZagrebIndex = 42 := by
    rw [firstZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by decide : (∑ v : Fin 9, classAGraphNine.degree v ^ 2) = 42)
  have hm2 : classAGraphNine.secondZagrebIndex = 37 := by
    rw [secondZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by
      decide :
        (∑ e ∈ classAGraphNine.edgeFinset,
          Sym2.lift ⟨fun u v ↦ classAGraphNine.degree u * classAGraphNine.degree v,
            fun _ _ ↦ mul_comm _ _⟩ e) = 37)
  rw [inZagrebClassA_def, hm, hm1, hm2, Fintype.card_fin]
  norm_num

/-- `classAGraphNine` has positive edge count and belongs to `inZagrebPosClassA`. -/
theorem inZagrebPosClassA_classAGraphNine : inZagrebPosClassA classAGraphNine :=
  ⟨card_edgeFinset_pos_of_inZagrebClassA classAGraphNine inZagrebClassA_classAGraphNine,
    inZagrebClassA_classAGraphNine⟩

/-- `classAGraphNine` is irregular (`degree 0 = 2 ≠ 5 = degree 3`). -/
theorem not_isRegular_classAGraphNine : ¬ classAGraphNine.IsRegular := by
  rintro ⟨d, hd⟩
  have h0 : classAGraphNine.degree 0 = 2 := by decide
  have h3 : classAGraphNine.degree 3 = 5 := by decide
  have e0 := hd 0
  have e3 := hd 3
  omega

/-- By Lemma `\label{1r1}`(i), the complement of `classAGraphNine` belongs to Zagreb class `C`. -/
theorem inZagrebClassC_compl_classAGraphNine : inZagrebClassC classAGraphNineᶜ :=
  lemma_compl_of_inZagrebClassA (by decide) inZagrebClassA_classAGraphNine

/-- On `9` vertices, `zagrebClassA 9` is nonempty. -/
theorem card_zagrebClassA_nine_pos : 0 < #(zagrebClassA 9) := by
  refine Finset.card_pos.mpr
    ⟨Quotient.mk (SimpleGraph.isoSetoid (Fin 9)) classAGraphNine, ?_⟩
  rw [mem_zagrebClassA_iff, unlabeledInZagrebClassA_mk]
  exact inZagrebClassA_classAGraphNine

/-- On `9` vertices, `zagrebPosClassA 9` is nonempty. -/
theorem card_zagrebPosClassA_nine_pos : 0 < #(zagrebPosClassA 9) := by
  rw [zagrebPosClassA_eq_zagrebClassA]
  exact card_zagrebClassA_nine_pos

/-- The 4-vertex star graph $K_{1,3}$ on `Fin 4`, with center `0` adjacent to `1, 2, 3`. -/
def starGraphFour : SimpleGraph (Fin 4) where
  Adj i j := (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inr ⟨hj, hi⟩
    · exact Or.inl ⟨hj, hi⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

instance instDecidableRelAdjStarGraphFour : DecidableRel starGraphFour.Adj := fun i j ↦
  if h : (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) then isTrue h else isFalse h

@[simp]
theorem starGraphFour_adj (i j : Fin 4) :
    starGraphFour.Adj i j ↔ (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 = 0) :=
  Iff.rfl

/-- `starGraphFour` ($K_{1,3}$, `n = 4`, `m = 3`, `M_1 = 12`, `M_2 = 9`) belongs to Zagreb
class `B` (`3 * 12 = 36 = 4 * 9`). -/
theorem inZagrebClassB_starGraphFour : inZagrebClassB starGraphFour := by
  have hm : #starGraphFour.edgeFinset = 3 := by decide
  have hm1 : starGraphFour.firstZagrebIndex = 12 := by
    rw [firstZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by decide : (∑ v : Fin 4, starGraphFour.degree v ^ 2) = 12)
  have hm2 : starGraphFour.secondZagrebIndex = 9 := by
    rw [secondZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by
      decide :
        (∑ e ∈ starGraphFour.edgeFinset,
          Sym2.lift ⟨fun u v ↦ starGraphFour.degree u * starGraphFour.degree v,
            fun _ _ ↦ mul_comm _ _⟩ e) = 9)
  rw [inZagrebClassB_def, hm, hm1, hm2, Fintype.card_fin]
  norm_num

/-- `starGraphFour` has positive edge count and belongs to `inZagrebPosClassB`. -/
theorem inZagrebPosClassB_starGraphFour : inZagrebPosClassB starGraphFour :=
  ⟨by decide, inZagrebClassB_starGraphFour⟩

/-- `starGraphFour` is irregular (`degree 0 = 3 ≠ 1 = degree 1`). -/
theorem not_isRegular_starGraphFour : ¬ starGraphFour.IsRegular := by
  rintro ⟨d, hd⟩
  have h0 : starGraphFour.degree 0 = 3 := by decide
  have h1 : starGraphFour.degree 1 = 1 := by decide
  have e0 := hd 0
  have e1 := hd 1
  omega

/-- By Lemma `\label{1r1}`(ii), the complement of the irregular graph `starGraphFour ∈ B` belongs
to Zagreb class `C`. -/
theorem inZagrebClassC_compl_starGraphFour : inZagrebClassC starGraphFourᶜ :=
  lemma_compl_of_not_isRegular_of_inZagrebClassB (by decide)
    not_isRegular_starGraphFour inZagrebClassB_starGraphFour

/-- The 4-vertex matching graph $2K_2$ on `Fin 4` with disjoint edges `s(0, 1)` and `s(2, 3)`. -/
def matchingTwoFour : SimpleGraph (Fin 4) where
  Adj i j :=
    (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
    (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩ <;> simp_all⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩ <;> omega⟩

instance instDecidableRelAdjMatchingTwoFour : DecidableRel matchingTwoFour.Adj := fun i j ↦
  if h : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) then
    isTrue h
  else
    isFalse h

@[simp]
theorem matchingTwoFour_adj (i j : Fin 4) :
    matchingTwoFour.Adj i j ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) :=
  Iff.rfl

/-- `matchingTwoFour` is 1-regular. -/
theorem isRegularOfDegree_matchingTwoFour : matchingTwoFour.IsRegularOfDegree 1 := by
  intro v
  fin_cases v <;> decide

/-- `matchingTwoFour` ($2K_2$, `n = 4`, `m = 2`, `M_1 = 4`, `M_2 = 2`) belongs to Zagreb class
`B`. -/
theorem inZagrebClassB_matchingTwoFour : inZagrebClassB matchingTwoFour := by
  have hm : #matchingTwoFour.edgeFinset = 2 := by decide
  have hm1 : matchingTwoFour.firstZagrebIndex = 4 := by
    rw [firstZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by decide : (∑ v : Fin 4, matchingTwoFour.degree v ^ 2) = 4)
  have hm2 : matchingTwoFour.secondZagrebIndex = 2 := by
    rw [secondZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by
      decide :
        (∑ e ∈ matchingTwoFour.edgeFinset,
          Sym2.lift ⟨fun u v ↦ matchingTwoFour.degree u * matchingTwoFour.degree v,
            fun _ _ ↦ mul_comm _ _⟩ e) = 2)
  rw [inZagrebClassB_def, hm, hm1, hm2, Fintype.card_fin]
  norm_num

/-- `matchingTwoFour` belongs to `inZagrebPosClassB`. -/
theorem inZagrebPosClassB_matchingTwoFour : inZagrebPosClassB matchingTwoFour :=
  ⟨by decide, inZagrebClassB_matchingTwoFour⟩

/-- The 4-cycle $C_4$ on `Fin 4`, obtained from `⊤` by deleting opposite edges `s(0, 2)` and
`s(1, 3)`. -/
def cycleFour : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2), s(1, 3)}

instance instDecidableRelAdjCycleFour : DecidableRel cycleFour.Adj :=
  inferInstanceAs
    (DecidableRel ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2), s(1, 3)}).Adj)

/-- `cycleFour` is 2-regular. -/
theorem isRegularOfDegree_cycleFour : cycleFour.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- `cycleFour` ($C_4$, `n = 4`, `m = 4`, `M_1 = 16`, `M_2 = 16`) belongs to Zagreb class `B`. -/
theorem inZagrebClassB_cycleFour : inZagrebClassB cycleFour := by
  have hm : #cycleFour.edgeFinset = 4 := by decide
  have hm1 : cycleFour.firstZagrebIndex = 16 := by
    rw [firstZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by decide : (∑ v : Fin 4, cycleFour.degree v ^ 2) = 16)
  have hm2 : cycleFour.secondZagrebIndex = 16 := by
    rw [secondZagrebIndex_eq_natCast]
    exact congrArg Nat.cast (by
      decide :
        (∑ e ∈ cycleFour.edgeFinset,
          Sym2.lift ⟨fun u v ↦ cycleFour.degree u * cycleFour.degree v,
            fun _ _ ↦ mul_comm _ _⟩ e) = 16)
  rw [inZagrebClassB_def, hm, hm1, hm2, Fintype.card_fin]

/-- `cycleFour` belongs to `inZagrebPosClassB`. -/
theorem inZagrebPosClassB_cycleFour : inZagrebPosClassB cycleFour :=
  ⟨by decide, inZagrebClassB_cycleFour⟩

/-- `pawGraph` belongs to `inZagrebPosClassC`. -/
theorem inZagrebPosClassC_pawGraph : inZagrebPosClassC pawGraph :=
  ⟨card_edgeFinset_pos_of_inZagrebClassC pawGraph inZagrebClassC_pawGraph,
    inZagrebClassC_pawGraph⟩

/-- `singleEdgeGraph 5` belongs to `inZagrebPosClassC`. -/
theorem inZagrebPosClassC_singleEdgeGraph_five : inZagrebPosClassC (singleEdgeGraph 5) :=
  ⟨card_edgeFinset_pos_of_inZagrebClassC (singleEdgeGraph 5)
      (inZagrebClassC_singleEdgeGraph (by decide)),
    inZagrebClassC_singleEdgeGraph (by decide)⟩

end ClassWitnesses

/-! ### 2. Exact Order-4 Class Counts and Unconditional Conjecture Verification -/

section OrderFourCounts

private abbrev Bool6 := Bool × Bool × Bool × Bool × Bool × Bool

private def bnat (b : Bool) : ℕ := if b then 1 else 0

private def b6Get (b : Bool6) (i j : Fin 4) : Bool :=
  let a := min i.1 j.1; let c := max i.1 j.1
  if a == 0 && c == 1 then b.1
  else if a == 0 && c == 2 then b.2.1
  else if a == 0 && c == 3 then b.2.2.1
  else if a == 1 && c == 2 then b.2.2.2.1
  else if a == 1 && c == 3 then b.2.2.2.2.1
  else if a == 2 && c == 3 then b.2.2.2.2.2
  else false

private lemma b6Get_symm : ∀ (b : Bool6) (i j : Fin 4), b6Get b i j = b6Get b j i := by
  decide

private lemma b6Get_self : ∀ (b : Bool6) (i : Fin 4), b6Get b i i = false := by
  decide

private def b6ToGraph (b : Bool6) : SimpleGraph (Fin 4) where
  Adj i j := b6Get b i j = true
  symm := ⟨fun i j h ↦ by rw [b6Get_symm]; exact h⟩
  loopless := ⟨fun i h ↦ by rw [b6Get_self] at h; exact Bool.false_ne_true h⟩

private instance instDecidableRelAdjB6ToGraph (b : Bool6) :
    DecidableRel (b6ToGraph b).Adj := fun i j ↦
  inferInstanceAs (Decidable (b6Get b i j = true))

private def graphToB6 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Bool6 :=
  (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
    decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 2 3))

private lemma b6ToGraph_graphToB6 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    b6ToGraph (graphToB6 G) = G := by
  ext i j
  change b6Get (graphToB6 G) i j = true ↔ G.Adj i j
  fin_cases i <;> fin_cases j
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 0)⟩
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (G.adj_comm 0 1)
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 1)⟩
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (G.adj_comm 0 2)
  · exact decide_eq_true_iff.trans (G.adj_comm 1 2)
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 2)⟩
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (G.adj_comm 0 3)
  · exact decide_eq_true_iff.trans (G.adj_comm 1 3)
  · exact decide_eq_true_iff.trans (G.adj_comm 2 3)
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 3)⟩

private lemma graphToB6_b6ToGraph (b : Bool6) [DecidableRel (b6ToGraph b).Adj] :
    graphToB6 (b6ToGraph b) = b := by
  have h : ∀ b0 : Bool6, @graphToB6 (b6ToGraph b0) (instDecidableRelAdjB6ToGraph b0) = b0 := by
    decide
  convert h b

private def b6Fix (σ : Equiv.Perm (Fin 4)) (b : Bool6) : Bool :=
  (b6Get b 0 1 == b6Get b (σ 0) (σ 1)) &&
  (b6Get b 0 2 == b6Get b (σ 0) (σ 2)) &&
  (b6Get b 0 3 == b6Get b (σ 0) (σ 3)) &&
  (b6Get b 1 2 == b6Get b (σ 1) (σ 2)) &&
  (b6Get b 1 3 == b6Get b (σ 1) (σ 3)) &&
  (b6Get b 2 3 == b6Get b (σ 2) (σ 3))

private lemma b6Fix_iff :
    ∀ (σ : Equiv.Perm (Fin 4)) (b : Bool6),
      (∀ i j : Fin 4, b6Get b i j = b6Get b (σ i) (σ j)) ↔ b6Fix σ b = true := by
  decide

private lemma b6ToGraph_map_eq_iff (σ : Equiv.Perm (Fin 4)) (b : Bool6) :
    (b6ToGraph b).map σ.toEmbedding = b6ToGraph b ↔ b6Fix σ b = true := by
  rw [← b6Fix_iff σ b]
  constructor
  · intro h i j
    have hadj : ((b6ToGraph b).map σ.toEmbedding).Adj (σ i) (σ j) ↔
        (b6ToGraph b).Adj (σ i) (σ j) := by rw [h]
    have hmap : ((b6ToGraph b).map σ.toEmbedding).Adj (σ i) (σ j) ↔ (b6ToGraph b).Adj i j :=
      SimpleGraph.map_adj_apply
    exact Bool.eq_iff_iff.mpr (hmap.symm.trans hadj)
  · intro h
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨i, j, hij, rfl, rfl⟩
      change b6Get b (σ i) (σ j) = true
      rw [← h i j]
      exact hij
    · intro hxy
      refine ⟨σ.symm x, σ.symm y, ?_, σ.apply_symm_apply x, σ.apply_symm_apply y⟩
      change b6Get b (σ.symm x) (σ.symm y) = true
      have hfix := h (σ.symm x) (σ.symm y)
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at hfix
      rw [hfix]
      exact hxy

private lemma sum_b6Fix :
    (∑ σ : Equiv.Perm (Fin 4),
      #(Finset.univ.filter fun b : Bool6 ↦ b6Fix σ b = true)) = 264 := by
  decide

/-- The number of unlabeled simple graphs on 4 vertices equals 11. -/
theorem unlabeledGraphCount_four : SimpleGraph.unlabeledGraphCount 4 = 11 := by
  classical
  have hburn := SimpleGraph.factorial_mul_unlabeledGraphCount_eq_sum_card_fix 4
  have hfix : ∀ σ : Equiv.Perm (Fin 4),
      Nat.card {G : SimpleGraph (Fin 4) // G.map σ.toEmbedding = G} =
        #(Finset.univ.filter fun b : Bool6 ↦ b6Fix σ b = true) := fun σ ↦ by
    let e : {G : SimpleGraph (Fin 4) // G.map σ.toEmbedding = G} ≃
        {b : Bool6 // b6Fix σ b = true} :=
      { toFun := fun x ↦
          ⟨graphToB6 x.1, (b6ToGraph_map_eq_iff σ (graphToB6 x.1)).mp
            (by simpa [b6ToGraph_graphToB6] using x.2)⟩
        invFun := fun x ↦
          ⟨b6ToGraph x.1, (b6ToGraph_map_eq_iff σ x.1).mpr x.2⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          dsimp only
          exact b6ToGraph_graphToB6 x.1
        right_inv := fun x ↦ by
          apply Subtype.ext
          dsimp only
          convert graphToB6_b6ToGraph x.1 }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hfix] at hburn
  rw [sum_b6Fix] at hburn
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at hburn
  omega

private lemma bool6_zagreb_ineq : ∀ b : Bool6,
    (bnat b.1 + bnat b.2.1 + bnat b.2.2.1 +
      bnat b.2.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2) *
      ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) ^ 2 +
        (bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) ^ 2 +
        (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2) ^ 2 +
        (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2) ^ 2) ≤
    4 * (bnat b.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
        (bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1)) +
      bnat b.2.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
        (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2)) +
      bnat b.2.2.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
        (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2)) +
      bnat b.2.2.2.1 * ((bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) *
        (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2)) +
      bnat b.2.2.2.2.1 * ((bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) *
        (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2)) +
      bnat b.2.2.2.2.2 * ((bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2) *
        (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2))) := by
  decide

private lemma b6ToGraph_deg0 :
    ∀ b : Bool6, (b6ToGraph b).degree 0 = bnat b.1 + bnat b.2.1 + bnat b.2.2.1 := by
  decide

private lemma b6ToGraph_deg1 :
    ∀ b : Bool6, (b6ToGraph b).degree 1 = bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1 := by
  decide

private lemma b6ToGraph_deg2 :
    ∀ b : Bool6, (b6ToGraph b).degree 2 = bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2 := by
  decide

private lemma b6ToGraph_deg3 :
    ∀ b : Bool6, (b6ToGraph b).degree 3 = bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2 := by
  decide

private lemma b6ToGraph_card_edgeFinset :
    ∀ b : Bool6, #(b6ToGraph b).edgeFinset =
      bnat b.1 + bnat b.2.1 + bnat b.2.2.1 +
        bnat b.2.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2 := by
  decide

private lemma b6ToGraph_natM2 :
    ∀ b : Bool6,
      (∑ e ∈ (b6ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b6ToGraph b).degree u * (b6ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) =
      bnat b.1 * ((b6ToGraph b).degree 0 * (b6ToGraph b).degree 1) +
      bnat b.2.1 * ((b6ToGraph b).degree 0 * (b6ToGraph b).degree 2) +
      bnat b.2.2.1 * ((b6ToGraph b).degree 0 * (b6ToGraph b).degree 3) +
      bnat b.2.2.2.1 * ((b6ToGraph b).degree 1 * (b6ToGraph b).degree 2) +
      bnat b.2.2.2.2.1 * ((b6ToGraph b).degree 1 * (b6ToGraph b).degree 3) +
      bnat b.2.2.2.2.2 * ((b6ToGraph b).degree 2 * (b6ToGraph b).degree 3) := by
  decide

private lemma b6ToGraph_not_inZagrebClassA (b : Bool6) : ¬ inZagrebClassA (b6ToGraph b) := by
  have hdeg0 := b6ToGraph_deg0 b
  have hdeg1 := b6ToGraph_deg1 b
  have hdeg2 := b6ToGraph_deg2 b
  have hdeg3 := b6ToGraph_deg3 b
  have hm_eq := b6ToGraph_card_edgeFinset b
  have hm2_eq := b6ToGraph_natM2 b
  have hineq : #(b6ToGraph b).edgeFinset *
      ((b6ToGraph b).degree 0 ^ 2 + (b6ToGraph b).degree 1 ^ 2 +
        (b6ToGraph b).degree 2 ^ 2 + (b6ToGraph b).degree 3 ^ 2) ≤
      4 * (∑ e ∈ (b6ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b6ToGraph b).degree u * (b6ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) := by
    calc #(b6ToGraph b).edgeFinset *
          ((b6ToGraph b).degree 0 ^ 2 + (b6ToGraph b).degree 1 ^ 2 +
            (b6ToGraph b).degree 2 ^ 2 + (b6ToGraph b).degree 3 ^ 2)
        = (bnat b.1 + bnat b.2.1 + bnat b.2.2.1 +
            bnat b.2.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2) *
          ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) ^ 2 +
            (bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) ^ 2 +
            (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2) ^ 2 +
            (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2) ^ 2) := by
          rw [hm_eq, hdeg0, hdeg1, hdeg2, hdeg3]
      _ ≤ 4 * (bnat b.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
            (bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1)) +
          bnat b.2.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
            (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2)) +
          bnat b.2.2.1 * ((bnat b.1 + bnat b.2.1 + bnat b.2.2.1) *
            (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2)) +
          bnat b.2.2.2.1 * ((bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) *
            (bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2)) +
          bnat b.2.2.2.2.1 * ((bnat b.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.1) *
            (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2)) +
          bnat b.2.2.2.2.2 * ((bnat b.2.1 + bnat b.2.2.2.1 + bnat b.2.2.2.2.2) *
            (bnat b.2.2.1 + bnat b.2.2.2.2.1 + bnat b.2.2.2.2.2))) :=
          bool6_zagreb_ineq b
      _ = 4 * (∑ e ∈ (b6ToGraph b).edgeFinset,
            Sym2.lift ⟨fun u v ↦ (b6ToGraph b).degree u * (b6ToGraph b).degree v,
              fun _ _ ↦ mul_comm _ _⟩ e) := by
          rw [hm2_eq, ← hdeg0, ← hdeg1, ← hdeg2, ← hdeg3]
  have hineqR : ((#(b6ToGraph b).edgeFinset *
      ((b6ToGraph b).degree 0 ^ 2 + (b6ToGraph b).degree 1 ^ 2 +
        (b6ToGraph b).degree 2 ^ 2 + (b6ToGraph b).degree 3 ^ 2) : ℕ) : ℝ) ≤
      ((4 * (∑ e ∈ (b6ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b6ToGraph b).degree u * (b6ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) : ℕ) : ℝ) := by
    exact_mod_cast hineq
  rw [inZagrebClassA_def, firstZagrebIndex_eq_natCast, secondZagrebIndex_eq_natCast,
    Fin.sum_univ_four, Fintype.card_fin]
  push_cast at hineqR ⊢
  exact not_lt_of_ge hineqR

/-- No 4-vertex simple graph belongs to Zagreb class `A`. -/
theorem not_inZagrebClassA_fin_four (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    ¬ inZagrebClassA G := by
  have heq : b6ToGraph (graphToB6 G) = G := b6ToGraph_graphToB6 G
  exact fun h ↦ b6ToGraph_not_inZagrebClassA (graphToB6 G)
    ((Iso.inZagrebClassA_iff (isoOfEqW heq)).mpr h)

/-- `zagrebClassA 4` is empty. -/
theorem zagrebClassA_four_eq_empty : zagrebClassA 4 = ∅ := by
  ext C
  induction C using Quotient.inductionOn with
  | _ G =>
    classical
    simp only [mem_zagrebClassA_iff, unlabeledInZagrebClassA_mk, Finset.notMem_empty, iff_false]
    exact not_inZagrebClassA_fin_four G

/-- `#(zagrebClassA 4) = 0`. -/
theorem card_zagrebClassA_four : #(zagrebClassA 4) = 0 := by
  rw [zagrebClassA_four_eq_empty, Finset.card_empty]

/-- `#(zagrebPosClassA 4) = 0`. -/
theorem card_zagrebPosClassA_four : #(zagrebPosClassA 4) = 0 := by
  rw [zagrebPosClassA_eq_zagrebClassA, card_zagrebClassA_four]

private lemma inZagrebClassB_of_isRegular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegular) : inZagrebClassB G := by
  obtain ⟨d, hd⟩ := hreg
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hsumR : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hsum
  rw [inZagrebClassB_def, hd.firstZagrebIndex_eq, hd.secondZagrebIndex_eq]
  linear_combination -((#G.edgeFinset : ℝ) * (d : ℝ)) * hsumR

private lemma inZagrebClassB_top (n : ℕ) : inZagrebClassB (⊤ : SimpleGraph (Fin n)) := by
  classical
  exact inZagrebClassB_of_isRegular (⊤ : SimpleGraph (Fin n)) SimpleGraph.isRegular_top

private lemma mk_ne_mk_of_edge_cards {n : ℕ} {G H : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] [Fintype H.edgeSet] {a b : ℕ}
    (ha : #G.edgeFinset = a) (hb : #H.edgeFinset = b) (hab : a ≠ b) :
    Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G ≠
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) H := fun h ↦ by
  classical
  obtain ⟨e⟩ := (SimpleGraph.isoSetoid_iff G H).mp (Quotient.exact h)
  have heq : #G.edgeFinset = #H.edgeFinset := by
    convert card_edgeFinset_eq_of_isoW e
  omega

private lemma card_edgeFinset_botFour : #(⊥ : SimpleGraph (Fin 4)).edgeFinset = 0 := by simp
private lemma card_edgeFinset_matchingTwoFour : #matchingTwoFour.edgeFinset = 2 := by decide
private lemma card_edgeFinset_starGraphFour : #starGraphFour.edgeFinset = 3 := by decide
private lemma card_edgeFinset_cycleFour : #cycleFour.edgeFinset = 4 := by decide
private lemma card_edgeFinset_topFour : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide

/-- There are exactly 5 unlabeled graphs of order 4 in Zagreb class `B`
($\overline{K}_4$, $2K_2$, $K_{1,3}$, $C_4$, and $K_4$). -/
theorem card_zagrebClassB_four : #(zagrebClassB 4) = 5 := by
  classical
  have hx0 : Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) ⊥ ∈ zagrebClassB 4 := by
    rw [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    simp [inZagrebClassB_def]
  have hx1 : Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) matchingTwoFour ∈ zagrebClassB 4 := by
    rw [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    convert inZagrebClassB_matchingTwoFour
  have hx2 : Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) starGraphFour ∈ zagrebClassB 4 := by
    rw [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    convert inZagrebClassB_starGraphFour
  have hx3 : Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) cycleFour ∈ zagrebClassB 4 := by
    rw [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    convert inZagrebClassB_cycleFour
  have hx4 : Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) ⊤ ∈ zagrebClassB 4 := by
    rw [mem_zagrebClassB_iff, unlabeledInZagrebClassB_mk]
    exact inZagrebClassB_top 4
  let S : Finset (SimpleGraph.UnlabeledGraph 4) :=
    {Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) ⊥,
     Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) matchingTwoFour,
     Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) starGraphFour,
     Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) cycleFour,
     Quotient.mk (SimpleGraph.isoSetoid (Fin 4)) ⊤}
  have hSsub : S ⊆ zagrebClassB 4 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hx0, hx1, hx2, hx3, hx4⟩
  have h01 := mk_ne_mk_of_edge_cards
    card_edgeFinset_botFour card_edgeFinset_matchingTwoFour (by decide)
  have h02 := mk_ne_mk_of_edge_cards
    card_edgeFinset_botFour card_edgeFinset_starGraphFour (by decide)
  have h03 := mk_ne_mk_of_edge_cards
    card_edgeFinset_botFour card_edgeFinset_cycleFour (by decide)
  have h04 := mk_ne_mk_of_edge_cards
    card_edgeFinset_botFour card_edgeFinset_topFour (by decide)
  have h12 := mk_ne_mk_of_edge_cards
    card_edgeFinset_matchingTwoFour card_edgeFinset_starGraphFour (by decide)
  have h13 := mk_ne_mk_of_edge_cards
    card_edgeFinset_matchingTwoFour card_edgeFinset_cycleFour (by decide)
  have h14 := mk_ne_mk_of_edge_cards
    card_edgeFinset_matchingTwoFour card_edgeFinset_topFour (by decide)
  have h23 := mk_ne_mk_of_edge_cards
    card_edgeFinset_starGraphFour card_edgeFinset_cycleFour (by decide)
  have h24 := mk_ne_mk_of_edge_cards
    card_edgeFinset_starGraphFour card_edgeFinset_topFour (by decide)
  have h34 := mk_ne_mk_of_edge_cards
    card_edgeFinset_cycleFour card_edgeFinset_topFour (by decide)
  have hScard : #S = 5 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h01, h02, h03, h04⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h12, h13, h14⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h23, h24⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h34),
      Finset.card_singleton]
  have hge5 : 5 ≤ #(zagrebClassB 4) := hScard ▸ Finset.card_le_card hSsub
  have hpart := card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC 4
  rw [card_zagrebClassA_four, unlabeledGraphCount_four] at hpart
  have hlt := theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC
    (n := 4) (by decide)
  rw [card_zagrebClassA_four] at hlt
  omega

/-- There are exactly 4 positive-edge unlabeled graphs of order 4 in Zagreb class `B`
($2K_2$, $K_{1,3}$, $C_4$, and $K_4$). -/
theorem card_zagrebPosClassB_four : #(zagrebPosClassB 4) = 4 := by
  have hB := card_zagrebPosClassB_add_one 4
  rw [card_zagrebClassB_four] at hB
  omega

/-- There are exactly 6 unlabeled graphs of order 4 in Zagreb class `C`. -/
theorem card_zagrebClassC_four : #(zagrebClassC 4) = 6 := by
  have hpart := card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC 4
  rw [card_zagrebClassA_four, card_zagrebClassB_four, unlabeledGraphCount_four] at hpart
  omega

/-- Unconditional verification of `ZagrebRatioConjectureFor 4`:
`#(zagrebClassA 4) = 0 < 5 = #(zagrebClassB 4)`. -/
theorem zagrebRatioConjectureFor_four : ZagrebRatioConjectureFor 4 := by
  rw [zagrebRatioConjectureFor_def, card_zagrebClassA_four, card_zagrebClassB_four]
  decide

/-- Positive-edge verification at order 4:
`#(zagrebPosClassA 4) = 0 < 4 = #(zagrebPosClassB 4)`. -/
theorem pos_zagrebRatioConjectureFor_four : #(zagrebPosClassA 4) < #(zagrebPosClassB 4) := by
  rw [card_zagrebPosClassA_four, card_zagrebPosClassB_four]
  decide

private abbrev Bool3 := Bool × Bool × Bool

private def b3Get (b : Bool3) (i j : Fin 3) : Bool :=
  let a := min i.1 j.1; let c := max i.1 j.1
  if a == 0 && c == 1 then b.1
  else if a == 0 && c == 2 then b.2.1
  else if a == 1 && c == 2 then b.2.2
  else false

private lemma b3Get_symm : ∀ (b : Bool3) (i j : Fin 3), b3Get b i j = b3Get b j i := by
  decide

private lemma b3Get_self : ∀ (b : Bool3) (i : Fin 3), b3Get b i i = false := by
  decide

private def b3ToGraph (b : Bool3) : SimpleGraph (Fin 3) where
  Adj i j := b3Get b i j = true
  symm := ⟨fun i j h ↦ by rw [b3Get_symm]; exact h⟩
  loopless := ⟨fun i h ↦ by rw [b3Get_self] at h; exact Bool.false_ne_true h⟩

private instance instDecidableRelAdjB3ToGraph (b : Bool3) :
    DecidableRel (b3ToGraph b).Adj := fun i j ↦
  inferInstanceAs (Decidable (b3Get b i j = true))

private def graphToB3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : Bool3 :=
  (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2))

private lemma b3ToGraph_graphToB3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    b3ToGraph (graphToB3 G) = G := by
  ext i j
  change b3Get (graphToB3 G) i j = true ↔ G.Adj i j
  fin_cases i <;> fin_cases j
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 0)⟩
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (G.adj_comm 0 1)
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 1)⟩
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff.trans (G.adj_comm 0 2)
  · exact decide_eq_true_iff.trans (G.adj_comm 1 2)
  · exact ⟨False.elim ∘ Bool.false_ne_true, fun h ↦ absurd h (G.loopless.irrefl 2)⟩

private lemma bool3_zagreb_ineq : ∀ b : Bool3,
    (bnat b.1 + bnat b.2.1 + bnat b.2.2) *
      ((bnat b.1 + bnat b.2.1) ^ 2 + (bnat b.1 + bnat b.2.2) ^ 2 +
        (bnat b.2.1 + bnat b.2.2) ^ 2) ≤
    3 * (bnat b.1 * ((bnat b.1 + bnat b.2.1) * (bnat b.1 + bnat b.2.2)) +
      bnat b.2.1 * ((bnat b.1 + bnat b.2.1) * (bnat b.2.1 + bnat b.2.2)) +
      bnat b.2.2 * ((bnat b.1 + bnat b.2.2) * (bnat b.2.1 + bnat b.2.2))) := by
  decide

private lemma b3ToGraph_deg0 :
    ∀ b : Bool3, (b3ToGraph b).degree 0 = bnat b.1 + bnat b.2.1 := by
  decide

private lemma b3ToGraph_deg1 :
    ∀ b : Bool3, (b3ToGraph b).degree 1 = bnat b.1 + bnat b.2.2 := by
  decide

private lemma b3ToGraph_deg2 :
    ∀ b : Bool3, (b3ToGraph b).degree 2 = bnat b.2.1 + bnat b.2.2 := by
  decide

private lemma b3ToGraph_card_edgeFinset :
    ∀ b : Bool3, #(b3ToGraph b).edgeFinset = bnat b.1 + bnat b.2.1 + bnat b.2.2 := by
  decide

private lemma b3ToGraph_natM2 :
    ∀ b : Bool3,
      (∑ e ∈ (b3ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b3ToGraph b).degree u * (b3ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) =
      bnat b.1 * ((b3ToGraph b).degree 0 * (b3ToGraph b).degree 1) +
      bnat b.2.1 * ((b3ToGraph b).degree 0 * (b3ToGraph b).degree 2) +
      bnat b.2.2 * ((b3ToGraph b).degree 1 * (b3ToGraph b).degree 2) := by
  decide

private lemma b3ToGraph_not_inZagrebClassA (b : Bool3) : ¬ inZagrebClassA (b3ToGraph b) := by
  have hdeg0 := b3ToGraph_deg0 b
  have hdeg1 := b3ToGraph_deg1 b
  have hdeg2 := b3ToGraph_deg2 b
  have hm_eq := b3ToGraph_card_edgeFinset b
  have hm2_eq := b3ToGraph_natM2 b
  have hineq : #(b3ToGraph b).edgeFinset *
      ((b3ToGraph b).degree 0 ^ 2 + (b3ToGraph b).degree 1 ^ 2 +
        (b3ToGraph b).degree 2 ^ 2) ≤
      3 * (∑ e ∈ (b3ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b3ToGraph b).degree u * (b3ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) := by
    calc #(b3ToGraph b).edgeFinset *
          ((b3ToGraph b).degree 0 ^ 2 + (b3ToGraph b).degree 1 ^ 2 +
            (b3ToGraph b).degree 2 ^ 2)
        = (bnat b.1 + bnat b.2.1 + bnat b.2.2) *
          ((bnat b.1 + bnat b.2.1) ^ 2 + (bnat b.1 + bnat b.2.2) ^ 2 +
            (bnat b.2.1 + bnat b.2.2) ^ 2) := by
          rw [hm_eq, hdeg0, hdeg1, hdeg2]
      _ ≤ 3 * (bnat b.1 * ((bnat b.1 + bnat b.2.1) * (bnat b.1 + bnat b.2.2)) +
            bnat b.2.1 * ((bnat b.1 + bnat b.2.1) * (bnat b.2.1 + bnat b.2.2)) +
            bnat b.2.2 * ((bnat b.1 + bnat b.2.2) * (bnat b.2.1 + bnat b.2.2))) :=
          bool3_zagreb_ineq b
      _ = 3 * (∑ e ∈ (b3ToGraph b).edgeFinset,
            Sym2.lift ⟨fun u v ↦ (b3ToGraph b).degree u * (b3ToGraph b).degree v,
              fun _ _ ↦ mul_comm _ _⟩ e) := by
          rw [hm2_eq, ← hdeg0, ← hdeg1, ← hdeg2]
  have hineqR : ((#(b3ToGraph b).edgeFinset *
      ((b3ToGraph b).degree 0 ^ 2 + (b3ToGraph b).degree 1 ^ 2 +
        (b3ToGraph b).degree 2 ^ 2) : ℕ) : ℝ) ≤
      ((3 * (∑ e ∈ (b3ToGraph b).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (b3ToGraph b).degree u * (b3ToGraph b).degree v,
          fun _ _ ↦ mul_comm _ _⟩ e) : ℕ) : ℝ) := by
    exact_mod_cast hineq
  rw [inZagrebClassA_def, firstZagrebIndex_eq_natCast, secondZagrebIndex_eq_natCast,
    Fin.sum_univ_three, Fintype.card_fin]
  push_cast at hineqR ⊢
  exact not_lt_of_ge hineqR

private lemma not_inZagrebClassA_of_le_three {n : ℕ} (hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ¬ inZagrebClassA G := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have hm0 : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        exact G.ne_of_adj huv (Fin.ext (by omega))
    intro hA
    have hpos := card_edgeFinset_pos_of_inZagrebClassA G hA
    omega
  · intro hA
    have hreg : G.IsRegular := by
      have h01 : G.degree 0 = G.degree 1 := by
        rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        have hn0 : G.neighborFinset 0 = if G.Adj 0 1 then {1} else ∅ := by
          ext x
          fin_cases x <;> by_cases h01 : G.Adj 0 1 <;> simp [h01]
        have hn1 : G.neighborFinset 1 = if G.Adj 0 1 then {0} else ∅ := by
          ext x
          fin_cases x <;> by_cases h01 : G.Adj 0 1 <;> simp [h01, G.adj_comm]
        by_cases h01 : G.Adj 0 1 <;> simp [hn0, hn1, h01]
      refine ⟨G.degree 0, fun v ↦ ?_⟩
      fin_cases v <;> [rfl; exact h01.symm]
    exact not_inZagrebClassB_of_inZagrebClassA hA (inZagrebClassB_of_isRegular G hreg)
  · have hn3 : n = 3 := by omega
    subst hn3
    have heq : b3ToGraph (graphToB3 G) = G := b3ToGraph_graphToB3 G
    exact fun h ↦ b3ToGraph_not_inZagrebClassA (graphToB3 G)
      ((Iso.inZagrebClassA_iff (isoOfEqW heq)).mpr h)

/-- For every `0 < n ≤ 4`, `#(zagrebClassA n) < #(zagrebClassB n)`. -/
theorem zagrebRatioConjectureFor_of_pos_le_four {n : ℕ} (hn1 : 0 < n) (hn4 : n ≤ 4) :
    ZagrebRatioConjectureFor n := by
  rcases eq_or_lt_of_le hn4 with rfl | hn3
  · exact zagrebRatioConjectureFor_four
  · have hA0 : #(zagrebClassA n) = 0 := by
      have hempty : zagrebClassA n = ∅ := by
        ext C
        induction C using Quotient.inductionOn with
        | _ G =>
          classical
          simp only [mem_zagrebClassA_iff, unlabeledInZagrebClassA_mk, Finset.notMem_empty,
            iff_false]
          exact not_inZagrebClassA_of_le_three (by omega) G
      rw [hempty, Finset.card_empty]
    have hBpos : 0 < #(zagrebClassB n) := Finset.card_pos.mpr ⟨_, bot_mem_zagrebClassB n⟩
    rw [zagrebRatioConjectureFor_def, hA0]
    exact hBpos

/-- `ZagrebRatioConjecture` holds if and only if `ZagrebRatioConjectureFor n` holds for all
`4 < n`. -/
theorem zagrebRatioConjecture_iff_four_lt :
    ZagrebRatioConjecture ↔ ∀ n : ℕ, 4 < n → ZagrebRatioConjectureFor n := by
  rw [zagrebRatioConjecture_def]
  refine ⟨fun h n hn ↦ h n (by omega), fun h n hn ↦ ?_⟩
  rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn4
  · exact zagrebRatioConjectureFor_four
  · exact h n hn4

end OrderFourCounts

/-! ### 3. Counterexamples for Section 2 Proof Discrepancies -/

section ProofDiscrepancyCounterexamples

/-- Counterexample on `Fin 4` to the proof step in Section 2, Proof of Theorem `\label{1k1}`
(`main.tex`, line 297):
for $H = K_4 - e \in C_4$, the regular graph $G = K_4$ satisfies `G.IsRegularOfDegree 3`,
`0 < #G.edgeFinset`, `inZagrebClassB G`, and `inZagrebPosClassB G`, and corresponds to $H$ via
single-edge deletion `G.deleteEdges {s(0, 1)} ≃g H`, yet `¬ Nonempty (Gᶜ ≃g H)` because
`Gᶜ = ⊥` has `0` edges whereas `H` has `5` edges. -/
theorem erratum_one_counterexample_fin_four :
    let G : SimpleGraph (Fin 4) := ⊤
    let H : SimpleGraph (Fin 4) := G.deleteEdges {s(0, 1)}
    G.IsRegularOfDegree 3 ∧
      0 < #G.edgeFinset ∧
      inZagrebClassB G ∧
      inZagrebPosClassB G ∧
      inZagrebClassC H ∧
      Nonempty (G.deleteEdges {s(0, 1)} ≃g H) ∧
      ¬ Nonempty (Gᶜ ≃g H) := by
  intro G H
  have hreg : G.IsRegularOfDegree 3 := SimpleGraph.IsRegularOfDegree.top
  have hmpos : 0 < #G.edgeFinset := by decide
  have hB : inZagrebClassB G := inZagrebClassB_top 4
  have hBp : inZagrebPosClassB G := ⟨hmpos, hB⟩
  have hC : inZagrebClassC H :=
    lemma_deleteEdge_of_isRegular (V := Fin 4) (by decide) hreg.isRegular (by decide)
  have hnot : ¬ Nonempty (Gᶜ ≃g H) := fun ⟨e⟩ ↦ by
    have hcard := card_edgeFinset_eq_of_isoW e
    have hc1 : #Gᶜ.edgeFinset = 0 := by decide
    have hc2 : #H.edgeFinset = 5 := by decide
    omega
  exact ⟨hreg, hmpos, hB, hBp, hC, ⟨SimpleGraph.Iso.refl⟩, hnot⟩

/-- General order-`n` (`3 < n`) counterexample to the proof step in Section 2, Proof of Theorem
`\label{1k1}` (`main.tex`, line 297):
for any `3 < n`, $G = K_n$ belongs to `inZagrebPosClassB G` and corresponds to
$H = K_n - e \in C_n$ via `G.deleteEdges {e}`,
whereas $\overline{G} = \overline{K}_n \not\cong H$. -/
theorem erratum_one_counterexample {n : ℕ} (hn : 3 < n) :
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let G : SimpleGraph (Fin n) := ⊤
    let H : SimpleGraph (Fin n) := G.deleteEdges {s(v₀, v₁)}
    G.IsRegular ∧
      0 < #G.edgeFinset ∧
      inZagrebClassB G ∧
      inZagrebPosClassB G ∧
      inZagrebClassC H ∧
      Nonempty (G.deleteEdges {s(v₀, v₁)} ≃g H) ∧
      ¬ Nonempty (Gᶜ ≃g H) := by
  classical
  intro v₀ v₁ G H
  have hne : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hadj : G.Adj v₀ v₁ := (SimpleGraph.top_adj v₀ v₁).mpr hne
  have hreg : G.IsRegular := SimpleGraph.isRegular_top
  have hmpos : 0 < #G.edgeFinset := Finset.card_pos.mpr ⟨s(v₀, v₁), G.mem_edgeFinset.mpr hadj⟩
  have hB : inZagrebClassB G := inZagrebClassB_top n
  have hBp : inZagrebPosClassB G := ⟨hmpos, hB⟩
  have hC : inZagrebClassC H := lemma_deleteEdge_of_isRegular (V := Fin n) (by simpa using hn)
    hreg hadj
  have hnot : ¬ Nonempty (Gᶜ ≃g H) := fun ⟨e⟩ ↦ by
    have hcard := card_edgeFinset_eq_of_isoW e
    have hsum : #G.edgeFinset + #Gᶜ.edgeFinset = n.choose 2 := by
      have h := G.card_edgeFinset_add_card_edgeFinset_compl
      rw [Fintype.card_fin] at h
      exact h
    have htop : #G.edgeFinset = n.choose 2 := by
      dsimp only [G]
      convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      simp
    have hH : #H.edgeFinset = n.choose 2 - 1 := by
      dsimp only [H]
      rw [G.card_edgeFinset_deleteEdge_of_adj hadj, htop]
    have hchoose : 2 ≤ n.choose 2 := by
      calc 2 ≤ (4 : ℕ).choose 2 := by decide
        _ ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  exact ⟨hreg, hmpos, hB, hBp, hC, ⟨SimpleGraph.Iso.refl⟩, hnot⟩

/-- Counterexample to the assumption in Section 2, Proof of Theorem `\label{1k1}`
(`main.tex`, line 285) that every regular graph $G_1 \in A \cup B$
admits an edge $e \in E(G_1)$ to form $G_1 - e$: for all `3 < n`, the $0$-regular edgeless
graph $G_0 = \overline{K}_n$ belongs to `B` (`inZagrebClassB G_0`) while `G_0.edgeFinset = ∅`. -/
theorem erratum_two_edgeless_no_edge {n : ℕ} (hn : 3 < n) :
    let G₀ : SimpleGraph (Fin n) := ⊥
    3 < Fintype.card (Fin n) ∧ G₀.IsRegular ∧ inZagrebClassB G₀ ∧ G₀.edgeFinset = ∅ := by
  classical
  intro G₀
  have hB : inZagrebClassB G₀ := inZagrebClassB_of_isRegular G₀ SimpleGraph.isRegular_bot
  exact ⟨by simpa using hn, SimpleGraph.isRegular_bot, hB, SimpleGraph.edgeFinset_bot⟩

/-- Counterexample on `Fin 4` to mixed single-edge surgery injectivity in Section 2, Proof of
Theorem `\label{1k1}` (`main.tex`, lines 285–287):
1. Routing the $0$-regular edgeless graph $G_1 = \overline{K}_4 \in B_4$ via edge addition
   $G_1 + e$ collides with routing the $1$-regular matching $G_2 = 2K_2 \in B_4^+$ via edge
   deletion $G_2 - e$ (both yield $K_2 \cup 2K_1$).
2. Routing the $2$-regular cycle $C_4 \in B_4^+$ via edge addition $C_4 + e$ collides with routing
   the $3$-regular complete graph $K_4 \in B_4^+$ via edge deletion $K_4 - e$
   (both yield $K_4 - e$).
-/
theorem erratum_two_mixed_surgery_collision :
    let G₁ : SimpleGraph (Fin 4) := ⊥
    let G₂ : SimpleGraph (Fin 4) := matchingTwoFour
    (G₁.IsRegular ∧ inZagrebClassB G₁ ∧ G₂.IsRegular ∧ inZagrebPosClassB G₂ ∧
      ¬ Nonempty (G₁ ≃g G₂) ∧
      Nonempty ((G₁ ⊔ SimpleGraph.edge 0 1) ≃g (G₂.deleteEdges {s(2, 3)}))) ∧
    (cycleFour.IsRegular ∧ inZagrebPosClassB cycleFour ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegular ∧ inZagrebPosClassB (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ Nonempty (cycleFour ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      Nonempty ((cycleFour ⊔ SimpleGraph.edge 0 2) ≃g
        ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}))) := by
  intro G₁ G₂
  have hc1 := card_edgeFinset_botFour
  have hc2 := card_edgeFinset_matchingTwoFour
  have hcC := card_edgeFinset_cycleFour
  have hcK := card_edgeFinset_topFour
  have h12_not : ¬ Nonempty (G₁ ≃g G₂) := fun ⟨e⟩ ↦ by
    dsimp only [G₁, G₂] at e
    have hcard : #(⊥ : SimpleGraph (Fin 4)).edgeFinset = #matchingTwoFour.edgeFinset := by
      convert card_edgeFinset_eq_of_isoW e
    omega
  have h12_eq : G₁ ⊔ SimpleGraph.edge (0 : Fin 4) 1 = G₂.deleteEdges {s(2, 3)} := by
    ext i j
    simp only [G₁, G₂, SimpleGraph.sup_adj, SimpleGraph.bot_adj, SimpleGraph.edge_adj, false_or,
      SimpleGraph.deleteEdges_adj, matchingTwoFour_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Fin.ext_iff]
    fin_cases i <;> fin_cases j <;> decide
  have hCK_not : ¬ Nonempty (cycleFour ≃g (⊤ : SimpleGraph (Fin 4))) := fun ⟨e⟩ ↦ by
    have hcard := card_edgeFinset_eq_of_isoW e
    omega
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 1
  let hCK_iso : (cycleFour ⊔ SimpleGraph.edge (0 : Fin 4) 2) ≃g
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 1)}) :=
    { toEquiv := σ
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.sup_adj, cycleFour, SimpleGraph.deleteEdges_adj,
          SimpleGraph.top_adj, SimpleGraph.edge_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, Fin.ext_iff, σ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        fin_cases a <;> fin_cases b <;> decide }
  exact ⟨⟨SimpleGraph.isRegular_bot, by simp [G₁, inZagrebClassB_def],
      isRegularOfDegree_matchingTwoFour.isRegular, inZagrebPosClassB_matchingTwoFour,
      h12_not, ⟨isoOfEqW h12_eq⟩⟩,
    ⟨isRegularOfDegree_cycleFour.isRegular, inZagrebPosClassB_cycleFour,
      SimpleGraph.isRegular_top, ⟨by decide, inZagrebClassB_top 4⟩,
      hCK_not, ⟨hCK_iso⟩⟩⟩

end ProofDiscrepancyCounterexamples

end Papers.arxiv_2305_05878
