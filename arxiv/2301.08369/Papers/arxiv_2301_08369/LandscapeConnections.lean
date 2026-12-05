module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.MinimalClassification

/-!
# Landscape Connections Across `1s`–`6s` and Systematic `(λ + 1)`-Soft Rules

Formalizes the constructive graph-transformation connections in Sections 6.4–6.9 and 6.11
(`ck.tex:1398-1595`) of Caputo and Knippel, *Eigenvectors of graph Laplacians: a landscape*
(`arXiv:2301.08369v1`), under standard Lean axioms.

## Main declarations

- **Section 6.4 (`1s`)**: `linkDisjointP3IsoGraph6_112`, `solderGraph6_112IsoGraph5_23`,
  `regularExpandP3IsoGraph5_28`, and `oneSoft_connections_summary`.
- **Section 6.5 (`2s`)**: `graph5_7EmbGraph6_104`, `isEmpty_copy_graph5_5_graph6_104`, and
  `isLambdaSoftGraph_graph6_104_two`.
- **Section 6.6 (`3s`)**: `solderTwoGraph5_2IsoGraph5_20` and
  `isLambdaSoftGraph_graph5_3_three_not`.
- **Section 6.7 (`4s`)**: `softSquareC4IsoGraph6_93`, `cycleGraph4SupEdgeEqGraph5_5`,
  `isLapEigenvector_graph5_5_four_via_matching`, and `completeBipartite24IsoGraph6_73`.
- **Section 6.8 (`5s`)**: `twoTrianglesMatchingIsoGraph6_70`,
  `cycleGraph6SupMatchingEqGraph6_70`, `cycleGraph6SupMatchingEqGraph6_74`, and
  `not_isLambdaSoftMinimal_graph6_74_three`.
- **Section 6.9 (`6s`)**: `insertSoftNodesK2_4IsoGraph6_37` and `copyGraph6_9ToGraph6_2`.
- **Section 6.11 (minimal & `(λ + 1)`-soft rules)**: explicit isomorphisms for
  `5.15`, `5.17`, `5.11`, `5.13`, `6.4`, `6.6`, systematic `(λ + 1)`-soft generation rules via
  soft-node insertion (`k = 1`), cone addition, and matching addition, and non-preservation of
  minimality.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

section Helpers

private lemma k2EdgeSubsingleton : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
  refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he₁ he₂
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Sym2.eq_swap]

private lemma edgeSubsingleton {n : ℕ} (u v : Fin n) :
    Subsingleton (SimpleGraph.edge u v).edgeSet := by
  refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj] at he₁ he₂
      rcases he₁ with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;>
        rcases he₂ with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;>
        simp [Sym2.eq_swap]

end Helpers

/-! ### Section 6.4: `1`-Soft Landscape Connections -/

section OneSoftConnections

/-- Linking two `P₃` chains at endpoint `0` yields `6.112` (`P₆`, `ck.tex:1402-1403`). -/
def linkDisjointP3IsoGraph6_112 :
    linkDisjointGraph (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 3) 0 0 ≃g
      crsGraph6 111 where
  toFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 1 | Sum.inl 2 => 0
    | Sum.inr 0 => 3 | Sum.inr 1 => 4 | Sum.inr 2 => 5
  invFun
    | 0 => Sum.inl 2 | 1 => Sum.inl 1 | 2 => Sum.inl 0
    | 3 => Sum.inr 0 | 4 => Sum.inr 1 | 5 => Sum.inr 2
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (a | a) (b | b) <;>
      simp only [linkDisjointGraph_adj, SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj] <;>
      fin_cases a <;> fin_cases b <;> decide

/-- Soldering the two soft nodes `1` and `4` of `6.112` (`P₆`) yields `5.23` (`crsGraph5 22`,
`ck.tex:1403-1404`). -/
def solderGraph6_112IsoGraph5_23 :
    solderGraph (crsGraph6 111) 1 4 ≃g crsGraph5 22 where
  toFun := fun ⟨v, _⟩ ↦ match v with
    | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 | _ => 4
  invFun
    | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩ | 4 => ⟨5, by decide⟩
  left_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | (dsimp; simp only [solderGraph_adj, ne_eq, Subtype.mk.injEq]; clear ha hb; decide)

/-- Regular expansion of an endpoint `0` of `P₃` by `⊥ : SimpleGraph (Fin 3)` yields `5.28`
(`S₅`, `ck.tex:1401`). -/
def regularExpandP3IsoGraph5_28 :
    regularExpandGraph (SimpleGraph.pathGraph 3) 0 (⊥ : SimpleGraph (Fin 3)) ≃g graph5_28 where
  toFun
    | Sum.inl ⟨1, _⟩ => 2 | Sum.inl ⟨2, _⟩ => 0 | Sum.inl ⟨0, h⟩ => absurd rfl h
    | Sum.inr 0 => 1 | Sum.inr 1 => 3 | Sum.inr 2 => 4
  invFun
    | 0 => Sum.inl ⟨2, by decide⟩ | 1 => Sum.inr 0 | 2 => Sum.inl ⟨1, by decide⟩
    | 3 => Sum.inr 1 | 4 => Sum.inr 2
  left_inv := by
    rintro (⟨a, ha⟩ | b)
    · fin_cases a
      · exact absurd rfl ha
      · rfl
      · rfl
    · fin_cases b <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) <;> simp only [regularExpandGraph_adj_inl_inl,
      regularExpandGraph_adj_inl_inr, regularExpandGraph_adj_inr_inl,
      regularExpandGraph_adj_inr_inr, SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj]
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | (dsimp; clear ha hb; decide)
    · fin_cases a <;> fin_cases b <;> first | exact absurd rfl ha | (dsimp; clear ha; decide)
    · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hb | (dsimp; clear hb; decide)
    · fin_cases a <;> fin_cases b <;> decide

/-- `6.112` (`P₆`) is `1`-soft (via linking two `P₃`s) and non-minimal, whereas `P₅` is not
`1`-soft (`ck.tex:1398-1404`). -/
theorem oneSoft_connections_summary :
    IsLambdaSoftGraph (crsGraph6 111) 1 ∧ ¬ IsLambdaSoftMinimal (crsGraph6 111) 1 ∧
      ¬ IsLambdaSoftGraph (SimpleGraph.pathGraph 5) 1 := by
  have h112 : IsLambdaSoftGraph (crsGraph6 111) 1 := by
    rw [show (1 : ℝ) = (((0 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 111 0]
    decide
  have hnonmin : ¬ IsLambdaSoftMinimal (crsGraph6 111) 1 := by
    rw [show (1 : ℝ) = (((0 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph6_iff 111 0]
    decide
  have hp5 : ¬ IsLambdaSoftGraph (SimpleGraph.pathGraph 5) 1 := by
    rw [← graph5_30_eq_pathGraph]
    exact_mod_cast graph5_30_soft_spectrum.2.2.2.2.2.2 1
  exact ⟨h112, hnonmin, hp5⟩

/-- **Section 4.2, `Fig. \ref{f1}` (`ck.tex:589-590`)**: Articulating a pendant vertex at vertex
`2` of `5.6` (`crsGraph5 5`) yields `5.23` (`crsGraph5 22`). -/
def articulateGraph5_6IsoGraph5_23 :
    SimpleGraph.extendAtRoot (2 : Fin 4) (crsGraph5 5) ≃g crsGraph5 22 where
  toFun
    | some 0 => 0 | some 1 => 1 | some 2 => 2 | some 3 => 3 | none => 4
  invFun
    | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | 4 => none
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b)
    · simp only [SimpleGraph.extendAtRoot_adj_none_none]; decide
    · simp only [SimpleGraph.extendAtRoot_adj_none_some]; fin_cases b <;> decide
    · simp only [SimpleGraph.extendAtRoot_adj_some_none]; fin_cases a <;> decide
    · simp only [SimpleGraph.extendAtRoot_adj_some_some]; fin_cases a <;> fin_cases b <;> decide

/-- **Section 4.2, `Fig. \ref{f1}` (`ck.tex:589-590`)**: `5.6` (`crsGraph5 5`) has soft node `2`
at both `λ = 1` (`![1, 1, 0, -2]`) and `λ = 3` (`![1, -1, 0, 0]`); articulating at vertex `2`
yields `5.23` (`crsGraph5 22`) preserving soft node `2` and creating soft node `4` for both
eigenvalues. -/
theorem articulate_graph5_6_to_5_23 :
    let v1 : Fin 4 → ℝ := ![1, 1, 0, -2]
    let v3 : Fin 4 → ℝ := ![1, -1, 0, 0]
    IsLapEigenvector (crsGraph5 5) 1 v1 ∧ v1 2 = 0 ∧
      IsLapEigenvector (crsGraph5 5) 3 v3 ∧ v3 2 = 0 ∧
      IsLapEigenvector (crsGraph5 22) 1 (articulateVec v1 ∘ articulateGraph5_6IsoGraph5_23.symm) ∧
      IsLapEigenvector (crsGraph5 22) 3 (articulateVec v3 ∘ articulateGraph5_6IsoGraph5_23.symm) ∧
      IsSoftNode (crsGraph5 22) 1 2 ∧ IsSoftNode (crsGraph5 22) 1 4 ∧
      IsSoftNode (crsGraph5 22) 3 2 ∧ IsSoftNode (crsGraph5 22) 3 4 := by
  intro v1 v3
  have hv1 : IsLapEigenvector (crsGraph5 5) 1 v1 := by
    have h := isLapEigenvector_of_checkInt (n := 4) (es := crs5Edges 5) (lam := 1)
      (v := [1, 1, 0, -2]) (by decide)
    rw [show intVecReal 4 [1, 1, 0, -2] = v1 by
      ext i; fin_cases i <;> simp [intVecReal_apply, v1]] at h
    exact_mod_cast h
  have hv3 : IsLapEigenvector (crsGraph5 5) 3 v3 := by
    have h := isLapEigenvector_of_checkInt (n := 4) (es := crs5Edges 5) (lam := 3)
      (v := [1, -1, 0, 0]) (by decide)
    rw [show intVecReal 4 [1, -1, 0, 0] = v3 by
      ext i; fin_cases i <;> simp [intVecReal_apply, v3]] at h
    exact_mod_cast h
  have he1 := (isLapEigenvector_extendAtRoot (crsGraph5 5) hv1 (i := 2) rfl).comp_iso
    articulateGraph5_6IsoGraph5_23.symm
  have he3 := (isLapEigenvector_extendAtRoot (crsGraph5 5) hv3 (i := 2) rfl).comp_iso
    articulateGraph5_6IsoGraph5_23.symm
  exact ⟨hv1, rfl, hv3, rfl, he1, he3,
    (isSoftNode_iff _).mpr ⟨_, he1, by change articulateVec v1 (some 2) = 0; simp [v1]⟩,
    (isSoftNode_iff _).mpr ⟨_, he1, by change articulateVec v1 none = 0; simp⟩,
    (isSoftNode_iff _).mpr ⟨_, he3, by change articulateVec v3 (some 2) = 0; simp [v3]⟩,
    (isSoftNode_iff _).mpr ⟨_, he3, by change articulateVec v3 none = 0; simp⟩⟩

end OneSoftConnections

/-! ### Section 6.5: `2`-Soft Landscape Connections and `6.104` vs `5.5` -/

section TwoSoftConnections

/-- Explicit induced subgraph embedding `graph5_7 ↪g graph6_104` (`ck.tex:1428-1430`). -/
def graph5_7EmbGraph6_104 : graph5_7 ↪g graph6_104 where
  toFun := ![0, 1, 2, 3]
  inj' := by decide
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

/-- `graph5_5` (`K₄ - e`, containing a triangle) does not embed even as a non-induced subgraph
into triangle-free `graph6_104`, refuting the claim in `ck.tex:1428-1430`. -/
theorem isEmpty_copy_graph5_5_graph6_104 : IsEmpty (SimpleGraph.Copy graph5_5 graph6_104) := by
  refine ⟨fun f ↦ ?_⟩
  have h01 : graph6_104.Adj (f 0) (f 1) := f.toHom.map_rel (by decide : graph5_5.Adj 0 1)
  have h02 : graph6_104.Adj (f 0) (f 2) := f.toHom.map_rel (by decide : graph5_5.Adj 0 2)
  have h12 : graph6_104.Adj (f 1) (f 2) := f.toHom.map_rel (by decide : graph5_5.Adj 1 2)
  have htri : ∀ u v w : Fin 6,
      ¬ (graph6_104.Adj u v ∧ graph6_104.Adj u w ∧ graph6_104.Adj v w) := by decide
  exact htri (f 0) (f 1) (f 2) ⟨h01, h02, h12⟩

/-- `graph6_104` is `2`-soft and `graph5_5` is `2`-soft (non-minimal since `C₄ ⊑ 5.5`). -/
theorem isLambdaSoftGraph_graph6_104_two :
    IsLambdaSoftGraph graph6_104 2 ∧ IsLambdaSoftGraph graph5_5 2 ∧
      ¬ IsLambdaSoftMinimal graph5_5 2 := by
  have h104 : IsLambdaSoftGraph graph6_104 2 := by
    rw [show (2 : ℝ) = (((1 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 103 1]
    decide
  have h55 : IsLambdaSoftGraph graph5_5 2 := by
    rw [show (2 : ℝ) = (((1 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 4 1]
    decide
  have hnm : ¬ IsLambdaSoftMinimal graph5_5 2 := by
    rw [show (2 : ℝ) = (((1 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph5_iff 4 1]
    decide
  exact ⟨h104, h55, hnm⟩

end TwoSoftConnections

/-! ### Section 6.6: `3`-Soft Landscape Connections -/

section ThreeSoftConnections

/-- Soldering two triangles `graph5_2` (`K₃`) at a soft node yields the bowtie `graph5_20`
(`ck.tex:1468-1469`). -/
def solderTwoGraph5_2IsoGraph5_20 :
    solderGraph (graph5_2 ⊕g graph5_2) (Sum.inl 2) (Sum.inr 0) ≃g graph5_20 where
  toFun := fun ⟨v, _⟩ ↦ match v with
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2
    | Sum.inr 0 => 2 | Sum.inr 1 => 3 | Sum.inr 2 => 4
  invFun
    | 0 => ⟨Sum.inl 0, by decide⟩ | 1 => ⟨Sum.inl 1, by decide⟩
    | 2 => ⟨Sum.inl 2, by decide⟩ | 3 => ⟨Sum.inr 1, by decide⟩
    | 4 => ⟨Sum.inr 2, by decide⟩
  left_inv := by
    rintro ⟨a | b, hv⟩
    · fin_cases a <;> rfl
    · fin_cases b
      · exact absurd rfl hv
      · rfl
      · rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · fin_cases a <;> fin_cases b <;>
        (dsimp; simp only [solderGraph_adj, ne_eq, Subtype.mk.injEq, SimpleGraph.sum_adj];
          clear ha hb; decide)
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hb
        | (dsimp; simp only [solderGraph_adj, ne_eq, Subtype.mk.injEq, SimpleGraph.sum_adj];
            clear ha hb; decide)
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | (dsimp; simp only [solderGraph_adj, ne_eq, Subtype.mk.injEq, SimpleGraph.sum_adj];
            clear ha hb; decide)
    · fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | (dsimp; simp only [solderGraph_adj, ne_eq, Subtype.mk.injEq, SimpleGraph.sum_adj];
            clear ha hb; decide)

/-- `5.3` (`P₃`) affords `λ = 3` (with eigenvector `(1, -2, 1)`), yet is NOT `3`-soft
(`ck.tex:1468`, `tab5`). -/
theorem isLambdaSoftGraph_graph5_3_three_not :
    IsLambdaGraph graph5_3 3 ∧ ¬ IsLambdaSoftGraph graph5_3 3 := by
  have h3 : IsLambdaGraph graph5_3 3 := by
    rw [isLambdaGraph_iff_isLapEigenvalue, isLapEigenvalue_iff]
    refine ⟨![1, -2, 1], ?_⟩
    have h := isLapEigenvector_of_checkInt (n := 3) (es := crs5Edges 2) (lam := 3)
      (v := [1, -2, 1]) (by decide)
    rwa [show intVecReal 3 [1, -2, 1] = ![1, -2, 1] by
      ext i; fin_cases i <;> simp [intVecReal_apply]] at h
  have hnot : ¬ IsLambdaSoftGraph graph5_3 3 := by
    rw [show (3 : ℝ) = (((2 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 2 2]
    decide
  exact ⟨h3, hnot⟩

end ThreeSoftConnections

/-! ### Section 6.7: `4`-Soft Landscape Connections -/

section FourSoftConnections

/-- Replacing edge `(0, 1)` of `cycleGraph 4` (`5.7`) by a soft square yields `6.93`
(`ck.tex:1481-1483`). -/
def softSquareC4IsoGraph6_93 :
    softSquareGraph (SimpleGraph.cycleGraph 4) 0 1 ≃g graph6_93 where
  toFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 4 | Sum.inl 2 => 0 | Sum.inl 3 => 1
    | Sum.inr 0 => 3 | Sum.inr 1 => 5
  invFun
    | 0 => Sum.inl 2 | 1 => Sum.inl 3 | 2 => Sum.inl 0
    | 3 => Sum.inr 0 | 4 => Sum.inl 1 | 5 => Sum.inr 1
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (a | a) (b | b) <;> simp only [softSquareGraph_adj_inl_inl,
      softSquareGraph_adj_inl_inr, softSquareGraph_adj_inr_inl, softSquareGraph_adj_inr_inr,
      SimpleGraph.sdiff_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj] <;>
      fin_cases a <;> fin_cases b <;> decide

/-- Adding chord `(0, 2)` to `cycleGraph 4` (`5.7`) yields `graph5_5` (`K₄ - e`). -/
theorem cycleGraph4SupEdgeEqGraph5_5 :
    SimpleGraph.cycleGraph 4 ⊔ SimpleGraph.edge (0 : Fin 4) 2 = graph5_5 := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- Obtaining `4`-softness of `graph5_5` from `2`-softness of `cycleGraph 4` via the alternate
perfect matching `SimpleGraph.edge 0 2` on `![1, 0, -1, 0]` (`ck.tex:1480-1483`). -/
theorem isLapEigenvector_graph5_5_four_via_matching :
    IsLapEigenvector graph5_5 4 ![1, 0, -1, 0] ∧ IsLambdaSoftGraph graph5_5 4 := by
  have hc4 : IsLapEigenvector (SimpleGraph.cycleGraph 4) 2 ![1, 0, -1, 0] := by
    rw [← graph5_7_eq_cycleGraph]
    have h := isLapEigenvector_of_checkInt (n := 4) (es := crs5Edges 6) (lam := 2)
      (v := [1, 0, -1, 0]) (by decide)
    rwa [show intVecReal 4 [1, 0, -1, 0] = ![1, 0, -1, 0] by
      ext i; fin_cases i <;> simp [intVecReal_apply]] at h
  have halt : IsAlternatePerfectMatching (SimpleGraph.edge (0 : Fin 4) 2) ![1, 0, -1, 0] := by
    rw [isAlternatePerfectMatching_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv w hadj ↦ ?_, fun i j hadj ↦ ?_⟩
    · fin_cases v
      · exact ⟨2, by dsimp only; rw [SimpleGraph.edge_adj]; simp, fun w hw ↦ by
          dsimp only at hw; rw [SimpleGraph.edge_adj] at hw; fin_cases w <;> simp_all⟩
      · simp at hv
      · exact ⟨0, by dsimp only; rw [SimpleGraph.edge_adj]; simp, fun w hw ↦ by
          dsimp only at hw; rw [SimpleGraph.edge_adj] at hw; fin_cases w <;> simp_all⟩
      · simp at hv
    · rw [SimpleGraph.edge_adj] at hadj
      fin_cases v <;> fin_cases w <;> simp_all
    · rw [SimpleGraph.edge_adj] at hadj
      fin_cases i <;> fin_cases j <;> simp_all
  have hdisj : Disjoint (SimpleGraph.cycleGraph 4) (SimpleGraph.edge (0 : Fin 4) 2) := by
    rw [disjoint_iff]; ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, SimpleGraph.cycleGraph_adj,
      SimpleGraph.edge_adj, iff_false]
    fin_cases a <;> fin_cases b <;> decide
  have heig : IsLapEigenvector graph5_5 4 ![1, 0, -1, 0] := by
    rw [← cycleGraph4SupEdgeEqGraph5_5]
    convert isLapEigenvector_sup_of_isAlternatePerfectMatching hc4 halt hdisj
    norm_num
  exact ⟨heig, (isLambdaSoftGraph_iff _).mpr ⟨![1, 0, -1, 0], heig, 1, rfl⟩⟩

/-- Complete bipartite `K_{2,4}` is isomorphic to minimal `4`-soft graph `6.73`
(`ck.tex:1480-1483`). -/
def completeBipartite24IsoGraph6_73 :
    completeBipartiteGraph (Fin 2) (Fin 4) ≃g graph6_73 where
  toFun
    | Sum.inl 0 => 1 | Sum.inl 1 => 4
    | Sum.inr 0 => 0 | Sum.inr 1 => 2 | Sum.inr 2 => 3 | Sum.inr 3 => 5
  invFun
    | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inr 1
    | 3 => Sum.inr 2 | 4 => Sum.inl 1 | 5 => Sum.inr 3
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (a | a) (b | b) <;>
      simp only [completeBipartiteGraph_adj] <;>
      fin_cases a <;> fin_cases b <;> decide

end FourSoftConnections

/-! ### Section 6.8: `5`-Soft Landscape Connections -/

section FiveSoftConnections

/-- Adding the alternate matching `{(inl 0, inr 0), (inl 1, inr 1)}` between two copies of `C₃`
(`5.2`) yields minimal `5`-soft `6.70` (`ck.tex:1495-1497, 2288`). -/
def twoTrianglesMatchingIsoGraph6_70 :
    ((SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 3) ⊔
      (SimpleGraph.edge (Sum.inl 0) (Sum.inr 0) ⊔
        SimpleGraph.edge (Sum.inl 1) (Sum.inr 1))) ≃g graph6_70 where
  toFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inl 2 => 1
    | Sum.inr 0 => 5 | Sum.inr 1 => 3 | Sum.inr 2 => 4
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inl 2 | 2 => Sum.inl 1
    | 3 => Sum.inr 1 | 4 => Sum.inr 2 | 5 => Sum.inr 0
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (a | a) (b | b) <;> simp only [SimpleGraph.sup_adj, SimpleGraph.sum_adj,
      SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj] <;>
      fin_cases a <;> fin_cases b <;> decide

/-- Adding the alternate matching `{(0, 2), (3, 5)}` to `C₆` (`6.106`) equals `6.70`. -/
theorem cycleGraph6SupMatchingEqGraph6_70 :
    SimpleGraph.cycleGraph 6 ⊔
      (SimpleGraph.edge (0 : Fin 6) 2 ⊔ SimpleGraph.edge 3 5) = graph6_70 := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- Adding the alternate matching `{(0, 3), (1, 4)}` to `C₆` (`6.106`) equals `6.74`, shifting its
`1`-eigenvector `(1, 1, 0, -1, -1, 0)` to non-minimal `3`-soft `6.74`. -/
theorem cycleGraph6SupMatchingEqGraph6_74 :
    SimpleGraph.cycleGraph 6 ⊔
      (SimpleGraph.edge (0 : Fin 6) 3 ⊔ SimpleGraph.edge 1 4) = graph6_74 := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- `graph6_74` is `3`-soft via matching addition on `C₆` and non-minimal `3`-soft (properly
containing `C₆ = 6.106`). -/
theorem not_isLambdaSoftMinimal_graph6_74_three :
    IsLapEigenvector graph6_74 3 ![1, 1, 0, -1, -1, 0] ∧ IsLambdaSoftGraph graph6_74 3 ∧
      ¬ IsLambdaSoftMinimal graph6_74 3 := by
  let x : Fin 6 → ℝ := ![1, 1, 0, -1, -1, 0]
  let M : SimpleGraph (Fin 6) := SimpleGraph.edge (0 : Fin 6) 3 ⊔ SimpleGraph.edge 1 4
  have hc6 : IsLapEigenvector (SimpleGraph.cycleGraph 6) 1 x := by
    rw [← graph6_106_eq_cycleGraph]
    have h := isLapEigenvector_of_checkInt (n := 6) (es := crs6Edges 105) (lam := 1)
      (v := [1, 1, 0, -1, -1, 0]) (by decide)
    rw [show ((1 : ℤ) : ℝ) = 1 from Int.cast_one, show intVecReal 6 [1, 1, 0, -1, -1, 0] = x by
      ext i; fin_cases i <;> simp [intVecReal_apply, x]] at h
    exact h
  have hMadj : ∀ u v : Fin 6, M.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
    intro u v
    simp only [M, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    fin_cases u <;> fin_cases v <;> decide
  have halt : IsAlternatePerfectMatching M x := by
    rw [isAlternatePerfectMatching_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv w hadj ↦ ?_, fun i j hadj ↦ ?_⟩
    · fin_cases v
      · exact ⟨3, (hMadj 0 3).mpr (by decide), fun w hw ↦ by
          dsimp only at hw; rw [hMadj] at hw; fin_cases w <;> simp_all⟩
      · exact ⟨4, (hMadj 1 4).mpr (by decide), fun w hw ↦ by
          dsimp only at hw; rw [hMadj] at hw; fin_cases w <;> simp_all⟩
      · simp [x] at hv
      · exact ⟨0, (hMadj 3 0).mpr (by decide), fun w hw ↦ by
          dsimp only at hw; rw [hMadj] at hw; fin_cases w <;> simp_all⟩
      · exact ⟨1, (hMadj 4 1).mpr (by decide), fun w hw ↦ by
          dsimp only at hw; rw [hMadj] at hw; fin_cases w <;> simp_all⟩
      · simp [x] at hv
    · rw [hMadj] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [x] at hv
    · rw [hMadj] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [x]
  have hdisj : Disjoint (SimpleGraph.cycleGraph 6) M := by
    rw [disjoint_iff]; ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, SimpleGraph.cycleGraph_adj, hMadj,
      iff_false]
    fin_cases a <;> fin_cases b <;> decide
  have heig : IsLapEigenvector graph6_74 3 x := by
    rw [← cycleGraph6SupMatchingEqGraph6_74]
    convert isLapEigenvector_sup_of_isAlternatePerfectMatching hc6 halt hdisj
    norm_num
  have hnm : ¬ IsLambdaSoftMinimal graph6_74 3 := by
    rw [show (3 : ℝ) = (((2 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph6_iff 73 2]
    decide
  exact ⟨heig, (isLambdaSoftGraph_iff _).mpr ⟨x, heig, 2, rfl⟩, hnm⟩

end FiveSoftConnections

/-! ### Section 6.9: `6`-Soft Landscape Connections -/

section SixSoftConnections

/-- Inserting four soft nodes into `K₂` (`5.1`, `λ = 2`) yields minimal `6`-soft graph `6.37`
(`ck.tex:1510-1512, 2326`). -/
def insertSoftNodesK2_4IsoGraph6_37 :
    insertSoftNodesGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 4 ≃g graph6_37 where
  toFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 3
    | Sum.inr (_, 0) => 1 | Sum.inr (_, 1) => 2 | Sum.inr (_, 2) => 4 | Sum.inr (_, 3) => 5
  invFun :=
    let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩
    fun
      | 0 => Sum.inl 0 | 3 => Sum.inl 1
      | 1 => Sum.inr (e₀, 0) | 2 => Sum.inr (e₀, 1)
      | 4 => Sum.inr (e₀, 2) | 5 => Sum.inr (e₀, 3)
  left_inv := by
    let _ := k2EdgeSubsingleton
    rintro (a | ⟨e, k⟩)
    · fin_cases a <;> rfl
    · rw [Subsingleton.elim e ⟨s(0, 1), by simp⟩]
      fin_cases k <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    let _ := k2EdgeSubsingleton
    rintro (a | ⟨e₁, k₁⟩) (b | ⟨e₂, k₂⟩) <;>
      simp only [insertSoftNodesGraph_adj_inl_inl, insertSoftNodesGraph_adj_inl_inr,
        insertSoftNodesGraph_adj_inr_inl, insertSoftNodesGraph_adj_inr_inr]
    · fin_cases a <;> fin_cases b <;> decide
    · rw [Subsingleton.elim e₂ ⟨s(0, 1), by simp⟩]; clear e₂
      fin_cases a <;> fin_cases k₂ <;> simp only [Sym2.mem_iff] <;> decide
    · rw [Subsingleton.elim e₁ ⟨s(0, 1), by simp⟩]; clear e₁
      fin_cases k₁ <;> fin_cases b <;> simp only [Sym2.mem_iff] <;> decide
    · fin_cases k₁ <;> fin_cases k₂ <;>
        (simp only [Equiv.coe_fn_mk]; clear e₁ e₂; simp only [iff_false]; decide)

/-- Proper subgraph copy `graph6_9 ↪ graph6_2`, proving `6.2` is non-minimal `6`-soft
(refuting `ck.tex:1511`). -/
def copyGraph6_9ToGraph6_2 : SimpleGraph.Copy graph6_9 graph6_2 where
  toHom := ⟨id, by intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  injective' := Function.injective_id

/-- Explicit non-minimality of `6.2` at `λ = 6` via proper containment of `6.9` (`K_{2,2,2}`). -/
theorem not_isLambdaSoftMinimal_graph6_2_six :
    copyGraph6_9ToGraph6_2.toSubgraph ≠ ⊤ ∧ ¬ IsLambdaSoftMinimal graph6_2 6 := by
  have hne : copyGraph6_9ToGraph6_2.toSubgraph ≠ ⊤ := by
    intro htop
    let eIso : graph6_9 ≃g graph6_2 :=
      copyGraph6_9ToGraph6_2.isoToSubgraph.trans (htop ▸ SimpleGraph.Subgraph.topIso)
    have hcard : graph6_9.edgeFinset.card = graph6_2.edgeFinset.card := by
      refine Finset.card_bij (fun s _ ↦ Sym2.map eIso s) ?_ ?_ ?_
      · intro s hs
        induction s using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs ⊢
          exact eIso.map_rel_iff.mpr hs
      · intro _ _ _ _ heq
        exact Sym2.map.injective eIso.injective heq
      · intro t ht
        refine ⟨Sym2.map eIso.symm t, ?_, by simp [Sym2.map_map]⟩
        induction t using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at ht ⊢
          exact eIso.symm.map_rel_iff.mpr ht
    have h12 : graph6_9.edgeFinset.card = 12 := (crsGraph6_connected_and_card 8).2
    have h14 : graph6_2.edgeFinset.card = 14 := (crsGraph6_connected_and_card 1).2
    omega
  have hnm : ¬ IsLambdaSoftMinimal graph6_2 6 := by
    rw [show (6 : ℝ) = (((5 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph6_iff 1 5]
    decide
  exact ⟨hne, hnm⟩

end SixSoftConnections

/-! ### Section 6.11: Generator Constructions and Systematic `(λ + 1)`-Soft Rules -/

section Section611Connections

/-- Inserting `1` soft node on edge `(0, 2)` of `5.5` (`λ = 4`) produces minimal `5`-soft
`5.15` (`K_{3,1,1}`, `ck.tex:1582-1584`). -/
def insertSoftNodesGraph5_5_02IsoGraph5_15 :
    insertSoftNodesGraph graph5_5 (SimpleGraph.edge (0 : Fin 4) 2) 1 ≃g graph5_15 where
  toFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 0 | Sum.inl 2 => 4 | Sum.inl 3 => 1 | Sum.inr _ => 3
  invFun :=
    let e₀ : (SimpleGraph.edge (0 : Fin 4) 2).edgeSet := ⟨s(0, 2), by simp⟩
    fun
      | 0 => Sum.inl 1 | 1 => Sum.inl 3 | 2 => Sum.inl 0
      | 3 => Sum.inr (e₀, 0) | 4 => Sum.inl 2
  left_inv := by
    let _ := edgeSubsingleton (0 : Fin 4) 2
    rintro (a | ⟨e, k⟩)
    · fin_cases a <;> rfl
    · rw [Subsingleton.elim e ⟨s(0, 2), by simp⟩]
      fin_cases k; rfl
  right_inv := by decide
  map_rel_iff' := by
    let _ := edgeSubsingleton (0 : Fin 4) 2
    rintro (a | ⟨e₁, k₁⟩) (b | ⟨e₂, k₂⟩) <;>
      simp only [insertSoftNodesGraph_adj_inl_inl, insertSoftNodesGraph_adj_inl_inr,
        insertSoftNodesGraph_adj_inr_inl, insertSoftNodesGraph_adj_inr_inr]
    · fin_cases a <;> fin_cases b <;> decide
    · rw [Subsingleton.elim e₂ ⟨s(0, 2), by simp⟩]; clear e₂
      fin_cases a <;> fin_cases k₂ <;> simp only [Sym2.mem_iff] <;> decide
    · rw [Subsingleton.elim e₁ ⟨s(0, 2), by simp⟩]; clear e₁
      fin_cases k₁; fin_cases b <;> simp only [Sym2.mem_iff] <;> decide
    · fin_cases k₁; fin_cases k₂
      simp only [Equiv.coe_fn_mk]; clear e₁ e₂; simp only [iff_false]; decide

/-- Inserting `1` soft node between non-adjacent `(1, 3)` of `5.5` (`λ = 2`) yields non-minimal
`3`-soft `5.17` (`crsGraph5 16`). -/
def insertSoftNodesGraph5_5_13IsoGraph5_17 :
    insertSoftNodesGraph graph5_5 (SimpleGraph.edge (1 : Fin 4) 3) 1 ≃g crsGraph5 16 where
  toFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 4 | Sum.inl 3 => 3 | Sum.inr _ => 2
  invFun :=
    let e₀ : (SimpleGraph.edge (1 : Fin 4) 3).edgeSet := ⟨s(1, 3), by simp⟩
    fun
      | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr (e₀, 0)
      | 3 => Sum.inl 3 | 4 => Sum.inl 2
  left_inv := by
    let _ := edgeSubsingleton (1 : Fin 4) 3
    rintro (a | ⟨e, k⟩)
    · fin_cases a <;> rfl
    · rw [Subsingleton.elim e ⟨s(1, 3), by simp⟩]
      fin_cases k; rfl
  right_inv := by decide
  map_rel_iff' := by
    let _ := edgeSubsingleton (1 : Fin 4) 3
    rintro (a | ⟨e₁, k₁⟩) (b | ⟨e₂, k₂⟩) <;>
      simp only [insertSoftNodesGraph_adj_inl_inl, insertSoftNodesGraph_adj_inl_inr,
        insertSoftNodesGraph_adj_inr_inl, insertSoftNodesGraph_adj_inr_inr]
    · fin_cases a <;> fin_cases b <;> decide
    · rw [Subsingleton.elim e₂ ⟨s(1, 3), by simp⟩]; clear e₂
      fin_cases a <;> fin_cases k₂ <;> simp only [Sym2.mem_iff] <;> decide
    · rw [Subsingleton.elim e₁ ⟨s(1, 3), by simp⟩]; clear e₁
      fin_cases k₁; fin_cases b <;> simp only [Sym2.mem_iff] <;> decide
    · fin_cases k₁; fin_cases k₂
      simp only [Equiv.coe_fn_mk]; clear e₁ e₂; simp only [iff_false]; decide

/-- Cone of `5.5` (`K₄ - e`, `λ = 4`) is isomorphic to `5.11` (`K₅ - e`), which is non-minimal
`5`-soft (`ck.tex:1583-1584`). -/
def coneGraph5_5IsoGraph5_11 : SimpleGraph.coneGraph graph5_5 ≃g graph5_11 where
  toFun | none => 0 | some 0 => 2 | some 1 => 1 | some 2 => 3 | some 3 => 4
  invFun | 0 => none | 1 => some 1 | 2 => some 0 | 3 => some 2 | 4 => some 3
  left_inv := by rintro (_ | a) <;> [rfl; fin_cases a] <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;> simp only [SimpleGraph.coneGraph_adj]
    · simp
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Inserting `3` soft nodes into `K₂` (`5.1`, `λ = 2`) yields minimal `5`-soft `5.15` (`K_{3,1,1}`,
`ck.tex:1586`). -/
def insertSoftNodesK2_3IsoGraph5_15 :
    insertSoftNodesGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 3 ≃g graph5_15 where
  toFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 4
    | Sum.inr (_, 0) => 0 | Sum.inr (_, 1) => 1 | Sum.inr (_, 2) => 3
  invFun :=
    let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩
    fun
      | 0 => Sum.inr (e₀, 0) | 1 => Sum.inr (e₀, 1) | 2 => Sum.inl 0
      | 3 => Sum.inr (e₀, 2) | 4 => Sum.inl 1
  left_inv := by
    let _ := k2EdgeSubsingleton
    rintro (a | ⟨e, k⟩)
    · fin_cases a <;> rfl
    · rw [Subsingleton.elim e ⟨s(0, 1), by simp⟩]
      fin_cases k <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    let _ := k2EdgeSubsingleton
    rintro (a | ⟨e₁, k₁⟩) (b | ⟨e₂, k₂⟩) <;>
      simp only [insertSoftNodesGraph_adj_inl_inl, insertSoftNodesGraph_adj_inl_inr,
        insertSoftNodesGraph_adj_inr_inl, insertSoftNodesGraph_adj_inr_inr]
    · fin_cases a <;> fin_cases b <;> decide
    · rw [Subsingleton.elim e₂ ⟨s(0, 1), by simp⟩]; clear e₂
      fin_cases a <;> fin_cases k₂ <;> simp only [Sym2.mem_iff] <;> decide
    · rw [Subsingleton.elim e₁ ⟨s(0, 1), by simp⟩]; clear e₁
      fin_cases k₁ <;> fin_cases b <;> simp only [Sym2.mem_iff] <;> decide
    · fin_cases k₁ <;> fin_cases k₂ <;>
        (simp only [Equiv.coe_fn_mk]; clear e₁ e₂; simp only [iff_false]; decide)

/-- Cone of the `4`-star `S₄` (`λ = 4`) is also isomorphic to `5.15` (`K_{3,1,1}`,
`ck.tex:1586-1587`), showing that the three `ck.tex:1583-1587` recipes for `5.15` produce one
graph rather than three distinct minimal `5`-soft graphs. -/
def coneStar4IsoGraph5_15 : SimpleGraph.coneGraph (SimpleGraph.starGraph (0 : Fin 4)) ≃g
    graph5_15 where
  toFun | none => 2 | some 0 => 4 | some 1 => 0 | some 2 => 1 | some 3 => 3
  invFun | 0 => some 1 | 1 => some 2 | 2 => none | 3 => some 3 | 4 => some 0
  left_inv := by rintro (_ | a) <;> [rfl; fin_cases a] <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;> simp only [SimpleGraph.coneGraph_adj, SimpleGraph.starGraph_adj]
    · simp
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Cone of `5.7` (`C₄`, `λ = 4`) is isomorphic to minimal `5`-soft `5.13` (`K_{2,2,1}`). -/
def coneGraph5_7IsoGraph5_13 : SimpleGraph.coneGraph graph5_7 ≃g graph5_13 where
  toFun | none => 2 | some 0 => 0 | some 1 => 1 | some 2 => 3 | some 3 => 4
  invFun | 0 => some 0 | 1 => some 1 | 2 => none | 3 => some 2 | 4 => some 3
  left_inv := by rintro (_ | a) <;> [rfl; fin_cases a] <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;> simp only [SimpleGraph.coneGraph_adj]
    · simp
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Cone of `5.13` (`λ = 5`) is isomorphic to `6.4` (`crsGraph6 3`), which is non-minimal
`6`-soft. -/
def coneGraph5_13IsoGraph6_4 : SimpleGraph.coneGraph graph5_13 ≃g crsGraph6 3 where
  toFun | none => 1 | some 0 => 0 | some 1 => 2 | some 2 => 4 | some 3 => 3 | some 4 => 5
  invFun | 0 => some 0 | 1 => none | 2 => some 1 | 3 => some 3 | 4 => some 2 | 5 => some 4
  left_inv := by rintro (_ | a) <;> [rfl; fin_cases a] <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;> simp only [SimpleGraph.coneGraph_adj]
    · simp
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Cone of `5.15` (`λ = 5`) is isomorphic to `6.6` (`crsGraph6 5`), which is non-minimal
`6`-soft. -/
def coneGraph5_15IsoGraph6_6 : SimpleGraph.coneGraph graph5_15 ≃g crsGraph6 5 where
  toFun | none => 0 | some 0 => 1 | some 1 => 3 | some 2 => 2 | some 3 => 5 | some 4 => 4
  invFun | 0 => none | 1 => some 0 | 2 => some 2 | 3 => some 1 | 4 => some 4 | 5 => some 3
  left_inv := by rintro (_ | a) <;> [rfl; fin_cases a] <;> rfl
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;> simp only [SimpleGraph.coneGraph_adj]
    · simp
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- **Section 6.11 systematic `(λ + 1)`-soft generation rules (`ck.tex:1590-1595`)**:
(i) inserting `1` soft node between paired opposite-sign entries shifts `λ ↦ λ + 1` and yields
a `(λ + 1)`-soft graph;
(ii) adding a universal soft node (`coneGraph`, `λ ≠ 0`) shifts `λ ↦ λ + 1` and yields a
`(λ + 1)`-soft graph;
(iii) adding a disjoint alternate perfect matching to a `(λ - 1)`-soft graph yields a
`(λ + 1)`-soft graph. -/
theorem systematic_lambda_add_one_soft_rules :
    (∀ {V : Type*} [Fintype V] {G P : SimpleGraph V} [Fintype P.edgeSet] {lam : ℝ} {x : V → ℝ},
      IsLapEigenvector G lam x → IsAlternatePerfectMatching P x →
      IsLambdaSoftGraph (insertSoftNodesGraph G P 1) (lam + 1)) ∧
    (∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {lam : ℝ},
      IsLapEigenvalue G lam → lam ≠ 0 →
      IsLambdaSoftGraph (SimpleGraph.coneGraph G) (lam + 1)) ∧
    (∀ {V : Type*} [Fintype V] {G M : SimpleGraph V} {lam : ℝ} {x : V → ℝ} {s : V},
      IsLapEigenvector G (lam - 1) x → x s = 0 →
      IsAlternatePerfectMatching M x → Disjoint G M →
      IsLambdaSoftGraph (G ⊔ M) (lam + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ G P _ lam x hx hP
    simpa using isLambdaSoftGraph_insertSoftNodesGraph hx hP (k := 1) le_rfl
  · intro V _ G lam hlam hne
    exact isLambdaSoftGraph_coneGraph hlam hne
  · intro V _ G M lam x s hx hxs hM hdisj
    rw [isLambdaSoftGraph_iff]
    refine ⟨x, ?_, s, hxs⟩
    convert isLapEigenvector_sup_of_isAlternatePerfectMatching hx hM hdisj using 1
    ring

/-- The three systematic `(λ + 1)`-soft rules in `ck.tex:1590-1595` preserve `(λ + 1)`-softness
on concrete `5.x`/`6.x` graphs without preserving minimality:
rule (i) gives non-minimal `3`-soft `5.17` from `5.5`;
rule (ii) gives non-minimal `5`-soft `5.11` from `5.5` and non-minimal `6`-soft `6.4`, `6.6` from
`5.13`, `5.15`;
rule (iii) gives non-minimal `3`-soft `6.74` from `6.106 = C₆`. -/
theorem systematic_rules_nonminimal_witnesses :
    (IsLambdaSoftGraph (crsGraph5 16) 3 ∧ ¬ IsLambdaSoftMinimal (crsGraph5 16) 3) ∧
    (IsLambdaSoftGraph graph5_11 5 ∧ ¬ IsLambdaSoftMinimal graph5_11 5) ∧
    (IsLambdaSoftGraph (crsGraph6 3) 6 ∧ ¬ IsLambdaSoftMinimal (crsGraph6 3) 6) ∧
    (IsLambdaSoftGraph (crsGraph6 5) 6 ∧ ¬ IsLambdaSoftMinimal (crsGraph6 5) 6) ∧
    (IsLambdaSoftGraph graph6_74 3 ∧ ¬ IsLambdaSoftMinimal graph6_74 3) := by
  have h517s : IsLambdaSoftGraph (crsGraph5 16) 3 := by
    rw [show (3 : ℝ) = (((2 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 16 2]
    decide
  have h517nm : ¬ IsLambdaSoftMinimal (crsGraph5 16) 3 := by
    rw [show (3 : ℝ) = (((2 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph5_iff 16 2]
    decide
  have h511s : IsLambdaSoftGraph graph5_11 5 := by
    rw [show (5 : ℝ) = (((4 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph5_iff 10 4]
    decide
  have h511nm : ¬ IsLambdaSoftMinimal graph5_11 5 := by
    rw [show (5 : ℝ) = (((4 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph5_iff 10 4]
    decide
  have h64s : IsLambdaSoftGraph (crsGraph6 3) 6 := by
    rw [show (6 : ℝ) = (((5 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 3 5]
    decide
  have h64nm : ¬ IsLambdaSoftMinimal (crsGraph6 3) 6 := by
    rw [show (6 : ℝ) = (((5 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph6_iff 3 5]
    decide
  have h66s : IsLambdaSoftGraph (crsGraph6 5) 6 := by
    rw [show (6 : ℝ) = (((5 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftGraph_crsGraph6_iff 5 5]
    decide
  have h66nm : ¬ IsLambdaSoftMinimal (crsGraph6 5) 6 := by
    rw [show (6 : ℝ) = (((5 : Fin 6).1 + 1 : ℕ) : ℝ) by norm_num,
      isLambdaSoftMinimal_crsGraph6_iff 5 5]
    decide
  exact ⟨⟨h517s, h517nm⟩, ⟨h511s, h511nm⟩, ⟨h64s, h64nm⟩, ⟨h66s, h66nm⟩,
    not_isLambdaSoftMinimal_graph6_74_three.2⟩

end Section611Connections

end Papers.arxiv_2301_08369
