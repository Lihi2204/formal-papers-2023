module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2312_00235.SpanningTrees

/-!
# Lexicographic Simplex Orders, Order-Minimal Spanning Trees, and Leading Simplices

This module formalizes Section 3.4 (`lines 400–580`) of Fritz Grimpen and Anastasios Stefanou,
*Cofiltrations of spanning trees in multiparameter persistent homology* (`arXiv:2312.00235v2`,
<https://arxiv.org/abs/2312.00235v2>).

## Main declarations

- **Lexicographic order on subsets**:
  - `Papers.arxiv_2312_00235.SetLexLT`, `Papers.arxiv_2312_00235.SetLexLE`,
    `Papers.arxiv_2312_00235.setLexLinearOrder`: total order `≤_lex` on `Set α` for any
    well-ordered `(α, ≤)`.
  - `Papers.arxiv_2312_00235.subset_imp_setLexGE`: `A ⊆ B → SetLexLE B A`.
  - `Papers.arxiv_2312_00235.finThree_lex_chain`: `{0, 1} <_lex {0, 2} <_lex {1, 2}` on
    `Fin 3`.
- **Existence and uniqueness of order-minimal spanning trees**:
  - `Papers.arxiv_2312_00235.exists_homologicalSpanningTree_of_finite`: existence of at least
    one homological spanning tree for every finite simplicial complex over an integral domain.
  - `Papers.arxiv_2312_00235.IsOrderMinimalSpanningTree`,
    `Papers.arxiv_2312_00235.orderMinimalSpanningTree`,
    `Papers.arxiv_2312_00235.isHomologicalSpanningTree_orderMinimalSpanningTree`,
    `Papers.arxiv_2312_00235.isOrderMinimalSpanningTree_orderMinimalSpanningTree`,
    `Papers.arxiv_2312_00235.IsOrderMinimalSpanningTree.unique`: existence and uniqueness of
    the order-minimal spanning tree for a finite ordered simplicial complex `(X, ord)`.
  - `Papers.arxiv_2312_00235.triangleComplexF3`,
    `Papers.arxiv_2312_00235.triangleTreeT1`, `Papers.arxiv_2312_00235.triangleTreeT2`,
    `Papers.arxiv_2312_00235.triangleTreeT3`,
    `Papers.arxiv_2312_00235.isHomologicalSpanningTree_triangleComplexF3_iff`,
    `Papers.arxiv_2312_00235.triangleTrees_setLexLT`,
    `Papers.arxiv_2312_00235.isOrderMinimalSpanningTree_triangleTreeT2`,
    `Papers.arxiv_2312_00235.not_isOrderMinimalSpanningTree_triangleTreeT1`,
    `Papers.arxiv_2312_00235.triangleGradedLexOrder`,
    `Papers.arxiv_2312_00235.triangleGradedLexOrder_orderMinimal`: classification and
    lexicographic ordering of the three spanning trees of the hollow triangle `F_3`.
- **Edge-exchange characterization**:
  - `Papers.arxiv_2312_00235.IsOrderMinimalSpanningTree.le_of_isEdgeExchangePair`:
    `τ ≤ σ` for every edge-exchange pair `(σ, τ)` of an order-minimal spanning tree `T`.
  - `Papers.arxiv_2312_00235.isOrderMinimalSpanningTree_iff_no_edgeExchange`: `T` is
    order-minimal iff no edge-exchange pair `(σ, τ)` satisfies `σ ≤ τ`.
- **Leading simplices**:
  - `Papers.arxiv_2312_00235.leadingSimplex`: maximum simplex in the support of a nonzero
    `n`-chain.
  - `Papers.arxiv_2312_00235.leadingSimplex_notMem_of_isOrderMinimalSpanningTree`: for any
    nonzero `1`-cycle `z ∈ Z_1(X; k)` and order-minimal spanning tree `T`, `LS(z) ∈ X \ T`.

## Source correspondence

* `arXiv:2312.00235v2` (`stp.tex`, Section 3.4, lines 400–580):
  - Definition 3.6 & Remark 3.7 (lines 411–421): `SetLexLT`, `SetLexLE`.
  - Lemma 3.8 (`\label{lem:lex-is-total}`, lines 423–426) & Remark 3.9 (lines 428–430):
    `setLexLinearOrder`.
  - Example 3.10 & Figure 1 (`\label{fig:123-lex-order}`, lines 432–459): `finThree_lex_chain`,
    `subset_imp_setLexGE`.
  - Definition 3.11 (lines 468–470): `IsOrderMinimalSpanningTree`, `orderMinimalSpanningTree`.
  - Example 3.12 & Figure 2 (`\label{fig:triangle-st}`, lines 472–513): `triangleComplexF3`,
    `triangleTreeT1`, `triangleTreeT2`, `triangleTreeT3`,
    `isHomologicalSpanningTree_triangleComplexF3_iff`, `triangleTrees_setLexLT`,
    `isOrderMinimalSpanningTree_triangleTreeT2`,
    `not_isOrderMinimalSpanningTree_triangleTreeT1`, `triangleGradedLexOrder`,
    `triangleGradedLexOrder_orderMinimal`.
  - Lemma 3.13 (`\label{lem:min-edge-exchange}`, lines 515–528):
    `IsOrderMinimalSpanningTree.le_of_isEdgeExchangePair`.
  - Proposition 3.14 (`\label{prop:minimal-charact}`, lines 530–539):
    `isOrderMinimalSpanningTree_iff_no_edgeExchange`.
  - Definition 3.16 (lines 550–554): `leadingSimplex`.
  - Proposition 3.17 (`\label{prop:ls-complement}`, lines 556–580):
    `leadingSimplex_notMem_of_isOrderMinimalSpanningTree`.

## Formalization Notes

* **Labeling of the order-minimal spanning tree in Example 3.12 / Figure 2
  (`\label{fig:triangle-st}`, lines 472–513 of `stp.tex`, `arXiv:2312.00235v2`)**: In Figure 2,
  $T_1$ omits the dashed edge $\{v_1, v_2\}$ (so $T_1$ has edges $\{13, 23\}$) while $T_2$ omits
  $\{v_2, v_3\}$ (so $T_2$ has edges $\{12, 13\}$). Under any face-monotone simplex order extending
  $12 \prec 13 \prec 23$ (matching $\{1, 2\} <_{\mathrm{lex}} \{1, 3\} <_{\mathrm{lex}} \{2, 3\}$
  from Example 3.10), one has $T_2 <_{\mathrm{lex}} T_3 <_{\mathrm{lex}} T_1$
  (`triangleTrees_setLexLT`), so $T_2$ is the unique order-minimal spanning tree
  (`isOrderMinimalSpanningTree_triangleTreeT2`) rather than $T_1$
  (`not_isOrderMinimalSpanningTree_triangleTreeT1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section LexicographicSubsetOrder

variable {α : Type*} [LinearOrder α]

/-- Strict lexicographic order `A <_lex B` on subsets of a linearly ordered set: there exists
`x ∈ A \ B` such that `x ≤ y` for every `y ∈ (A \ B) ∪ (B \ A)`. -/
@[expose] def SetLexLT (A B : Set α) : Prop :=
  ∃ x ∈ A \ B, ∀ y ∈ (A \ B) ∪ (B \ A), x ≤ y

/-- Reflexive lexicographic order `A ≤_lex B` on subsets: `A = B` or `SetLexLT A B`. -/
@[expose] def SetLexLE (A B : Set α) : Prop :=
  A = B ∨ SetLexLT A B

/-- `SetLexLT` is irreflexive. -/
theorem setLexLT_irrefl (A : Set α) : ¬ SetLexLT A A := by
  rintro ⟨x, hx, _⟩
  exact hx.2 hx.1

/-- `SetLexLT` is asymmetric. -/
theorem setLexLT_asymm {A B : Set α} (hAB : SetLexLT A B) : ¬ SetLexLT B A := by
  rintro ⟨y, hy, hminB⟩
  obtain ⟨x, hx, hminA⟩ := hAB
  have hxy : x ≤ y := hminA y (Or.inr hy)
  have hyx : y ≤ x := hminB x (Or.inr hx)
  have heq : x = y := le_antisymm hxy hyx
  exact hx.2 (heq ▸ hy.1)

/-- `SetLexLT` implies `A ≠ B`. -/
theorem SetLexLT.ne {A B : Set α} (h : SetLexLT A B) : A ≠ B := by
  rintro rfl
  exact setLexLT_irrefl A h

/-- `SetLexLT` is transitive. -/
theorem setLexLT_trans {A B C : Set α} (hAB : SetLexLT A B) (hBC : SetLexLT B C) :
    SetLexLT A C := by
  obtain ⟨x, hxAB, hminAB⟩ := hAB
  obtain ⟨y, hyBC, hminBC⟩ := hBC
  by_cases hxy : x ≤ y
  · have hx_not_C : x ∉ C := by
      intro hxC
      have hyx : y ≤ x := hminBC x (Or.inr ⟨hxC, hxAB.2⟩)
      have heq : x = y := le_antisymm hxy hyx
      exact hxAB.2 (heq ▸ hyBC.1)
    refine ⟨x, ⟨hxAB.1, hx_not_C⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨hzA, hzC⟩ | ⟨hzC, hzA⟩
    · by_cases hzB : z ∈ B
      · exact hxy.trans (hminBC z (Or.inl ⟨hzB, hzC⟩))
      · exact hminAB z (Or.inl ⟨hzA, hzB⟩)
    · by_cases hzB : z ∈ B
      · exact hminAB z (Or.inr ⟨hzB, hzA⟩)
      · exact hxy.trans (hminBC z (Or.inr ⟨hzC, hzB⟩))
  · push Not at hxy
    have hyA : y ∈ A := by
      by_contra hy_not_A
      have hle : x ≤ y := hminAB y (Or.inr ⟨hyBC.1, hy_not_A⟩)
      exact not_le.mpr hxy hle
    refine ⟨y, ⟨hyA, hyBC.2⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨hzA, hzC⟩ | ⟨hzC, hzA⟩
    · by_cases hzB : z ∈ B
      · exact hminBC z (Or.inl ⟨hzB, hzC⟩)
      · exact hxy.le.trans (hminAB z (Or.inl ⟨hzA, hzB⟩))
    · by_cases hzB : z ∈ B
      · exact hxy.le.trans (hminAB z (Or.inr ⟨hzB, hzA⟩))
      · exact hminBC z (Or.inr ⟨hzC, hzB⟩)

/-- For a well-founded linear order on `α`, any two subsets of `α` are comparable under
`SetLexLT`. -/
theorem setLexLT_trichotomous (hwf : WellFounded (α := α) (· < ·)) (A B : Set α) :
    SetLexLT A B ∨ A = B ∨ SetLexLT B A := by
  by_cases hAB : A = B
  · exact Or.inr (Or.inl hAB)
  · have hdiff : ((A \ B) ∪ (B \ A)).Nonempty := by
      rw [Set.union_nonempty, Set.sdiff_nonempty, Set.sdiff_nonempty]
      by_contra hemp
      push Not at hemp
      exact hAB (Set.Subset.antisymm hemp.1 hemp.2)
    obtain ⟨m, hm, hmin⟩ := hwf.has_min ((A \ B) ∪ (B \ A)) hdiff
    have hle : ∀ y ∈ (A \ B) ∪ (B \ A), m ≤ y := fun y hy ↦
      not_lt.mp fun hlt ↦ hmin y hy hlt
    rcases hm with hmAB | hmBA
    · exact Or.inl ⟨m, hmAB, hle⟩
    · exact Or.inr (Or.inr ⟨m, hmBA, fun y hy ↦ hle y hy.symm⟩)

/-- `SetLexLE` defines a total order (`LinearOrder`) on `Set α` for any well-ordered `(α, ≤)`. -/
@[expose, instance_reducible] def setLexLinearOrder (hwf : WellFounded (α := α) (· < ·)) :
    LinearOrder (Set α) where
  le := SetLexLE
  lt := SetLexLT
  le_refl _ := Or.inl rfl
  le_trans A B C hAB hBC := by
    rcases hAB with rfl | hAB
    · exact hBC
    · rcases hBC with rfl | hBC
      · exact Or.inr hAB
      · exact Or.inr (setLexLT_trans hAB hBC)
  le_antisymm A B hAB hBA := by
    rcases hAB with rfl | hAB
    · rfl
    · rcases hBA with rfl | hBA
      · rfl
      · exact (setLexLT_asymm hAB hBA).elim
  le_total A B := by
    rcases setLexLT_trichotomous hwf A B with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge A B := by
    constructor
    · intro h
      exact ⟨Or.inr h, fun hBA ↦ by
        rcases hBA with heq | hBA
        · exact setLexLT_irrefl A (heq ▸ h)
        · exact setLexLT_asymm h hBA⟩
    · rintro ⟨rfl | hAB, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hAB
  min A B := @ite _ (SetLexLE A B) (Classical.propDecidable _) A B
  max A B := @ite _ (SetLexLE A B) (Classical.propDecidable _) B A
  min_def _ _ := rfl
  max_def _ _ := rfl
  toDecidableLE := Classical.decRel _

/-- If `A ⊆ B` in a well-ordered type `α`, then `SetLexLE B A` (`B ≤_lex A`). -/
theorem subset_imp_setLexGE (hwf : WellFounded (α := α) (· < ·)) {A B : Set α} (hAB : A ⊆ B) :
    SetLexLE B A := by
  by_cases heq : A = B
  · exact Or.inl heq.symm
  · have hdiff : (B \ A).Nonempty :=
      Set.sdiff_nonempty.mpr fun hBA ↦ heq (Set.Subset.antisymm hAB hBA)
    obtain ⟨m, hm, hmin⟩ := hwf.has_min (B \ A) hdiff
    refine Or.inr ⟨m, hm, fun y hy ↦ ?_⟩
    rcases hy with hyBA | hyAB
    · exact not_lt.mp fun hlt ↦ hmin y hyBA hlt
    · exact (hyAB.2 (hAB hyAB.1)).elim

/-- On `Fin 3` with `0 < 1 < 2`, `{0, 1} <_lex {0, 2} <_lex {1, 2}`. -/
theorem finThree_lex_chain :
    SetLexLT ({0, 1} : Set (Fin 3)) {0, 2} ∧ SetLexLT ({0, 2} : Set (Fin 3)) {1, 2} := by
  refine ⟨⟨1, by simp, fun y hy ↦ ?_⟩, ⟨0, by simp, fun y hy ↦ ?_⟩⟩
  · fin_cases y <;> simp at hy ⊢
  · fin_cases y <;> simp at hy ⊢

end LexicographicSubsetOrder

section OrderMinimalSpanningTrees

variable {V : Type u}

/-- Construct a `PreAbstractSimplicialComplex V` from a downward-closed `Finset` of nonempty
faces. -/
@[expose] def finsetToComplex (S : Finset (Finset V))
    (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S) :
    PreAbstractSimplicialComplex V where
  faces := ↑S
  isRelLowerSet_faces := fun {_} hσ ↦ hdown _ (Finset.mem_coe.mp hσ)

/-- Every finite simplicial complex `X` over an integral domain `k` admits at least one
homological spanning tree. -/
theorem exists_homologicalSpanningTree_of_finite [LinearOrder V]
    {X : PreAbstractSimplicialComplex V} (hXfin : X.faces.Finite)
    (k : Type v) [Ring k] [IsDomain k] :
    ∃ T : PreAbstractSimplicialComplex V, IsHomologicalSpanningTree X k T := by
  classical
  let Xfin : Finset (Finset V) := hXfin.toFinset
  have hXfin_iff : ∀ {σ : Finset V}, σ ∈ Xfin ↔ σ ∈ X := fun {_} ↦ hXfin.mem_toFinset
  let Good : Finset (Finset V) → Prop := fun S ↦
    S ⊆ Xfin ∧
    (∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S) ∧
    (∀ v : V, ({v} : Finset V) ∈ S ↔ ({v} : Finset V) ∈ X) ∧
    ∀ (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S),
      Function.Injective (simplicialBoundary (finsetToComplex S hdown) k 0)
  let cand : Finset (Finset (Finset V)) := Xfin.powerset.filter Good
  let S0 : Finset (Finset V) := Xfin.filter fun σ ↦ σ.card = 1
  have hS0_good : Good S0 := by
    refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro σ hσ
      simp only [S0, Finset.mem_filter, hXfin_iff] at hσ
      refine ⟨Finset.card_pos.mp (by omega), fun τ hτσ hτ ↦ ?_⟩
      have hcard : τ.card = 1 := by
        have h1 := Finset.card_le_card hτσ
        have h2 := Finset.card_pos.mpr hτ
        omega
      simp only [S0, Finset.mem_filter, hXfin_iff]
      exact ⟨X.isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτ, hcard⟩
    · intro v
      simp [S0, hXfin_iff]
    · intro hdown c₁ c₂ _
      ext e
      have hc := e.2.2
      have hmem : e.1 ∈ S0 := Finset.mem_coe.mp e.2.1
      simp only [S0, Finset.mem_filter] at hmem
      omega
  have hcand_ne : cand.Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS0_good.1, hS0_good⟩⟩
  obtain ⟨S, hS_cand, hS_max⟩ := Finset.exists_max_image cand (fun A ↦ A.card) hcand_ne
  obtain ⟨hS_sub, hS_down, hS_0, hS_inj⟩ := (Finset.mem_filter.mp hS_cand).2
  let T : PreAbstractSimplicialComplex V := finsetToComplex S hS_down
  have hTX : T ≤ X := fun σ hσ ↦ hXfin_iff.mp (hS_sub (Finset.mem_coe.mp hσ))
  have hT0 : ∀ v : V, ({v} : Finset V) ∈ T ↔ ({v} : Finset V) ∈ X := fun v ↦ by
    change ({v} : Finset V) ∈ (↑S : Set (Finset V)) ↔ _
    rw [Finset.mem_coe]
    exact hS_0 v
  have hinjT : Function.Injective (simplicialBoundary T k 0) := hS_inj hS_down
  have hB0 : Submodule.map (subcomplexChainIncl hTX k 0) (boundarySubmodule T k 0) =
      boundarySubmodule X k 0 := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hTX k 0)) d
      exact ⟨subcomplexChainIncl hTX k 1 d, hcomm⟩
    · rintro _ ⟨c, rfl⟩
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c₁ c₂ ih₁ ih₂ =>
        rw [map_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | single e a =>
        have hsingle : single e a = a • single e (1 : k) := by
          rw [smul_single, smul_eq_mul, mul_one]
        rw [hsingle, map_smul]
        refine Submodule.smul_mem _ a ?_
        let u₀ := Simplex.vertexEmbedding e 0
        let v₀ := Simplex.vertexEmbedding e 1
        have hu₀X : ({u₀} : Finset V) ∈ X :=
          X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 0)
        have hv₀X : ({v₀} : Finset V) ∈ X :=
          X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 1)
        have hu₀T : ({u₀} : Finset V) ∈ T := (hT0 u₀).mpr hu₀X
        have hv₀T : ({v₀} : Finset V) ∈ T := (hT0 v₀).mpr hv₀X
        by_cases heT : e.1 ∈ T
        · let eT : T.Simplex 1 := ⟨e.1, ⟨heT, e.2.2⟩⟩
          refine ⟨simplicialBoundary T k 0 (single eT 1), ⟨single eT 1, rfl⟩, ?_⟩
          have hcomm :
              simplicialBoundary X k 0 (subcomplexChainIncl hTX k 1 (single eT 1)) =
                subcomplexChainIncl hTX k 0 (simplicialBoundary T k 0 (single eT 1)) :=
            congrFun (congrArg DFunLike.coe
              (simplicialBoundary_comp_subcomplexChainIncl hTX k 0)) (single eT 1)
          rw [← hcomm, subcomplexChainIncl_single]
          rfl
        · -- `e.1 ∉ T`: adding `e.1` creates a `1`-cycle, so `u₀` and `v₀` are connected in `T`
          let S' : Finset (Finset V) := insert e.1 S
          have hS'_sub : S' ⊆ Xfin := Finset.insert_subset (hXfin_iff.mpr e.2.1) hS_sub
          have hS'_down : ∀ σ ∈ S', σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S' := by
            intro σ hσ
            rcases Finset.mem_insert.mp hσ with rfl | hσS
            · refine ⟨(X.isRelLowerSet_faces e.2.1).1, fun τ hτe hτ_ne ↦ ?_⟩
              have hle2 : τ.card ≤ 2 := (Finset.card_le_card hτe).trans e.2.2.le
              have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ_ne
              by_cases hc2 : τ.card = 2
              · exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le hτe (by omega)))
              · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
                have hwX : ({w} : Finset V) ∈ X :=
                  X.isRelLowerSet_faces.mem_of_le e.2.1 hτe hτ_ne
                exact Finset.mem_insert.mpr (Or.inr ((hS_0 w).mpr hwX))
            · obtain ⟨hne, hsub⟩ := hS_down σ hσS
              exact ⟨hne, fun τ hτσ hτ_ne ↦ Finset.mem_insert_of_mem (hsub τ hτσ hτ_ne)⟩
          have hS'_not_inj :
              ¬ Function.Injective (simplicialBoundary (finsetToComplex S' hS'_down) k 0) := by
            intro hinj'
            have hS'_good : Good S' := ⟨hS'_sub, hS'_down,
              fun v ↦ by
                rw [Finset.mem_insert, hS_0 v]
                exact ⟨fun h ↦ h.elim (fun heq ↦ by
                  have hc := congrArg Finset.card heq
                  simp [e.2.2] at hc) id, Or.inr⟩,
              fun _ ↦ hinj'⟩
            have hS'_cand : S' ∈ cand :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'_sub, hS'_good⟩
            have hle_card := hS_max S' hS'_cand
            have he_not_S : e.1 ∉ S := fun h ↦ heT (Finset.mem_coe.mpr h)
            rw [Finset.card_insert_of_notMem he_not_S] at hle_card
            omega
          let T' := finsetToComplex S' hS'_down
          have hTT' : T ≤ T' := fun σ hσ ↦
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hσ))
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, not_forall] at hS'_not_inj
          obtain ⟨z, hz⟩ := hS'_not_inj
          push Not at hz
          obtain ⟨hz_ker, hz_ne⟩ := hz
          rw [LinearMap.mem_ker] at hz_ker
          let e' : T'.Simplex 1 := ⟨e.1, ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), e.2.2⟩⟩
          let μ : k := z e'
          let zRest : SimplicialChain T' k 1 := z - single e' μ
          let zT : SimplicialChain T k 1 :=
            Finsupp.ofSupportFinite (fun f : T.Simplex 1 ↦ zRest (Simplex.mapOfLE hTT' f))
              ((zRest.support.finite_toSet.preimage
                (Simplex.mapOfLE_injective hTT').injOn).subset fun f hf ↦ by
                simp only [Function.mem_support, ne_eq] at hf
                exact Finsupp.mem_support_iff.mpr hf)
          have hμ_ne : μ ≠ 0 := by
            intro hμ0
            have hzT_eq : subcomplexChainIncl hTT' k 1 zT = z := by
              ext f
              by_cases hfT : f.1 ∈ T
              · let fT : T.Simplex 1 := ⟨f.1, ⟨hfT, f.2.2⟩⟩
                have hf_eq : Simplex.mapOfLE hTT' fT = f := Subtype.ext rfl
                rw [← hf_eq, subcomplexChainIncl_apply_of_mem]
                change zRest (Simplex.mapOfLE hTT' fT) = _
                rw [hf_eq]
                simp [zRest, hμ0]
              · have hf_e' : f = e' := by
                  apply Subtype.ext
                  have hfS' : f.1 ∈ S' := Finset.mem_coe.mp f.2.1
                  rcases Finset.mem_insert.mp hfS' with h | h
                  · exact h
                  · exact (hfT (Finset.mem_coe.mpr h)).elim
                subst hf_e'
                rw [subcomplexChainIncl_apply_of_notMem hTT' k zT heT]
                exact hμ0.symm
            have hzT_ker : simplicialBoundary T k 0 zT = 0 := by
              apply subcomplexChainIncl_injective hTT' k 0
              have hcomm :
                  simplicialBoundary T' k 0 (subcomplexChainIncl hTT' k 1 zT) =
                    subcomplexChainIncl hTT' k 0 (simplicialBoundary T k 0 zT) :=
                congrFun (congrArg DFunLike.coe
                  (simplicialBoundary_comp_subcomplexChainIncl hTT' k 0)) zT
              rw [← hcomm, hzT_eq, hz_ker, map_zero]
            have hzT0 : zT = 0 := hinjT (hzT_ker.trans (map_zero _).symm)
            apply hz_ne
            rw [← hzT_eq, hzT0, map_zero]
          have hincl_zT : subcomplexChainIncl hTT' k 1 zT = zRest := by
            ext f
            by_cases hfT : f.1 ∈ T
            · let fT : T.Simplex 1 := ⟨f.1, ⟨hfT, f.2.2⟩⟩
              have hf_eq : Simplex.mapOfLE hTT' fT = f := Subtype.ext rfl
              rw [← hf_eq, subcomplexChainIncl_apply_of_mem]
              change zRest (Simplex.mapOfLE hTT' fT) = _
              rw [hf_eq]
            · have hf_e' : f = e' := by
                apply Subtype.ext
                have hfS' : f.1 ∈ S' := Finset.mem_coe.mp f.2.1
                rcases Finset.mem_insert.mp hfS' with h | h
                · exact h
                · exact (hfT (Finset.mem_coe.mpr h)).elim
              subst hf_e'
              rw [subcomplexChainIncl_apply_of_notMem hTT' k zT heT]
              simp [zRest, μ]
          have hbd_zT : simplicialBoundary T k 0 zT =
              (-μ) • (single ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ 1 -
                single ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ 1) := by
            apply subcomplexChainIncl_injective hTT' k 0
            have hcomm :
                simplicialBoundary T' k 0 (subcomplexChainIncl hTT' k 1 zT) =
                  subcomplexChainIncl hTT' k 0 (simplicialBoundary T k 0 zT) :=
              congrFun (congrArg DFunLike.coe
                (simplicialBoundary_comp_subcomplexChainIncl hTT' k 0)) zT
            rw [← hcomm, hincl_zT]
            have hz_split : z = single e' μ + zRest := (add_sub_cancel _ _).symm
            have hbd_split : simplicialBoundary T' k 0 zRest =
                -simplicialBoundary T' k 0 (single e' μ) :=
              eq_neg_of_add_eq_zero_right (by rw [← map_add, ← hz_split, hz_ker])
            have he'_single : single e' μ = μ • single e' (1 : k) := by
              rw [smul_single, smul_eq_mul, mul_one]
            rw [hbd_split, he'_single, map_smul, simplicialBoundary_zero_single,
              map_smul, map_sub, subcomplexChainIncl_single, subcomplexChainIncl_single, neg_smul]
            have hemb0 : Simplex.vertexEmbedding e' 0 = u₀ := rfl
            have hemb1 : Simplex.vertexEmbedding e' 1 = v₀ := rfl
            have hf0 : Simplex.face e' 0 =
                Simplex.mapOfLE hTT' ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ := by
              apply Subtype.ext
              change e'.1.erase (Simplex.vertexEmbedding e' 0) = {v₀}
              rw [hemb0]
              exact Simplex.face_zero_one_val e
            have hf1 : Simplex.face e' 1 =
                Simplex.mapOfLE hTT' ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ := by
              apply Subtype.ext
              change e'.1.erase (Simplex.vertexEmbedding e' 1) = {u₀}
              rw [hemb1]
              exact Simplex.face_one_one_val e
            rw [hf0, hf1]
          have hconn : TreeConnected T u₀ v₀ :=
            treeConnected_of_boundary_zero_eq_smul_sub (neg_ne_zero.mpr hμ_ne) hu₀T hv₀T hbd_zT
          obtain ⟨p, hp_bd, _⟩ := exists_simple_path_chain k hconn
          refine ⟨simplicialBoundary T k 0 p, ⟨p, rfl⟩, ?_⟩
          have hpb := hp_bd hv₀T hu₀T
          rw [hpb, map_sub, subcomplexChainIncl_single,
            subcomplexChainIncl_single, simplicialBoundary_zero_single]
          congr 2
          · apply Subtype.ext
            rw [Simplex.face_zero_one_val]
            rfl
          · apply Subtype.ext
            rw [Simplex.face_one_one_val]
            rfl
  exact ⟨T, ⟨hTX, hT0, hinjT, hB0⟩⟩

/-- A homological spanning tree `T` of `(X, ord)` over `k` is order-minimal if
`SetLexLE T.faces T'.faces` for every homological spanning tree `T'` of `X`. -/
@[expose] def IsOrderMinimalSpanningTree (ord : LinearOrder (Finset V))
    (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (T : PreAbstractSimplicialComplex V) : Prop :=
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  IsHomologicalSpanningTree X k T ∧
    ∀ T' : PreAbstractSimplicialComplex V, IsHomologicalSpanningTree X k T' →
      SetLexLE T.faces T'.faces

/-- Uniqueness of the order-minimal spanning tree with respect to `SetLexLE`. -/
theorem IsOrderMinimalSpanningTree.unique {ord : LinearOrder (Finset V)}
    {X T₁ T₂ : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (h₁ : IsOrderMinimalSpanningTree ord X k T₁) (h₂ : IsOrderMinimalSpanningTree ord X k T₂) :
    T₁ = T₂ := by
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  have h12 : SetLexLE T₁.faces T₂.faces := h₁.2 T₂ h₂.1
  have h21 : SetLexLE T₂.faces T₁.faces := h₂.2 T₁ h₁.1
  rcases h12 with heq | hlt
  · exact PreAbstractSimplicialComplex.ext heq
  · rcases h21 with heq2 | hlt2
    · exact PreAbstractSimplicialComplex.ext heq2.symm
    · exact (setLexLT_asymm hlt hlt2).elim

/-- The canonical order-minimal spanning tree of a finite ordered simplicial complex `(X, ord)`
over an integral domain `k`. -/
@[expose] def orderMinimalSpanningTree {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : PreAbstractSimplicialComplex V)
    (hXfin : X.faces.Finite) (k : Type v) [Ring k] [IsDomain k] :
    PreAbstractSimplicialComplex V := by
  classical
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  let _ : LinearOrder (Set (Finset V)) := setLexLinearOrder hwo.wf
  let trees : Finset (Finset (Finset V)) :=
    hXfin.toFinset.powerset.filter fun S ↦
      ∃ (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S),
        IsHomologicalSpanningTree X k (finsetToComplex S hdown)
  have hne : trees.Nonempty := by
    obtain ⟨T, hT⟩ := exists_homologicalSpanningTree_of_finite hXfin k
    have hTfin : T.faces.Finite := hXfin.subset hT.le
    refine ⟨hTfin.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro σ hσ
      rw [hXfin.mem_toFinset]
      exact hT.le (hTfin.mem_toFinset.mp hσ)
    · have hdown : ∀ σ ∈ hTfin.toFinset,
          σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ hTfin.toFinset := by
        intro σ hσ
        rw [hTfin.mem_toFinset] at hσ
        refine ⟨(T.isRelLowerSet_faces hσ).1, fun τ hτσ hτ ↦ ?_⟩
        rw [hTfin.mem_toFinset]
        exact T.isRelLowerSet_faces.mem_of_le hσ hτσ hτ
      have heq : finsetToComplex hTfin.toFinset hdown = T :=
        PreAbstractSimplicialComplex.ext hTfin.coe_toFinset
      refine ⟨hdown, ?_⟩
      rw [heq]
      exact hT
  let Smin := (trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V)))).min'
    (hne.image _)
  have hSmin_mem : Smin ∈ trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V))) :=
    Finset.min'_mem _ _
  let S₀ := Classical.choose (Finset.mem_image.mp hSmin_mem)
  have hS₀_spec := Classical.choose_spec (Finset.mem_image.mp hSmin_mem)
  have hS₀_good := (Finset.mem_filter.mp hS₀_spec.1).2
  exact finsetToComplex S₀ (Classical.choose hS₀_good)

/-- `orderMinimalSpanningTree hwo X hXfin k` is a homological spanning tree of `X`. -/
theorem isHomologicalSpanningTree_orderMinimalSpanningTree {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : PreAbstractSimplicialComplex V)
    (hXfin : X.faces.Finite) (k : Type v) [Ring k] [IsDomain k] :
    let _ := vertexLinearOrderOfSimplexOrder ord
    IsHomologicalSpanningTree X k (orderMinimalSpanningTree hwo X hXfin k) := by
  classical
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  let _ : LinearOrder (Set (Finset V)) := setLexLinearOrder hwo.wf
  let trees : Finset (Finset (Finset V)) :=
    hXfin.toFinset.powerset.filter fun S ↦
      ∃ (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S),
        IsHomologicalSpanningTree X k (finsetToComplex S hdown)
  have hne : trees.Nonempty := by
    obtain ⟨T, hT⟩ := exists_homologicalSpanningTree_of_finite hXfin k
    have hTfin : T.faces.Finite := hXfin.subset hT.le
    refine ⟨hTfin.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro σ hσ; rw [hXfin.mem_toFinset]; exact hT.le (hTfin.mem_toFinset.mp hσ)
    · have hdown : ∀ σ ∈ hTfin.toFinset,
          σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ hTfin.toFinset := by
        intro σ hσ; rw [hTfin.mem_toFinset] at hσ
        exact ⟨(T.isRelLowerSet_faces hσ).1, fun τ hτσ hτ ↦
          hTfin.mem_toFinset.mpr (T.isRelLowerSet_faces.mem_of_le hσ hτσ hτ)⟩
      have heq : finsetToComplex hTfin.toFinset hdown = T :=
        PreAbstractSimplicialComplex.ext hTfin.coe_toFinset
      refine ⟨hdown, ?_⟩
      rw [heq]
      exact hT
  let Smin := (trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V)))).min'
    (hne.image _)
  have hSmin_mem : Smin ∈ trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V))) :=
    Finset.min'_mem _ _
  have hS₀_spec := Classical.choose_spec (Finset.mem_image.mp hSmin_mem)
  exact Classical.choose_spec (Finset.mem_filter.mp hS₀_spec.1).2

/-- `orderMinimalSpanningTree hwo X hXfin k` is order-minimal among all spanning trees of `X`. -/
theorem isOrderMinimalSpanningTree_orderMinimalSpanningTree {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : PreAbstractSimplicialComplex V)
    (hXfin : X.faces.Finite) (k : Type v) [Ring k] [IsDomain k] :
    IsOrderMinimalSpanningTree ord X k (orderMinimalSpanningTree hwo X hXfin k) := by
  classical
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  let _ : LinearOrder (Set (Finset V)) := setLexLinearOrder hwo.wf
  refine ⟨isHomologicalSpanningTree_orderMinimalSpanningTree hwo X hXfin k, fun T' hT' ↦ ?_⟩
  let trees : Finset (Finset (Finset V)) :=
    hXfin.toFinset.powerset.filter fun S ↦
      ∃ (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S),
        IsHomologicalSpanningTree X k (finsetToComplex S hdown)
  have hT'fin : T'.faces.Finite := hXfin.subset hT'.le
  have hT'_in : hT'fin.toFinset ∈ trees := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro σ hσ; rw [hXfin.mem_toFinset]; exact hT'.le (hT'fin.mem_toFinset.mp hσ)
    · have hdown : ∀ σ ∈ hT'fin.toFinset,
          σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ hT'fin.toFinset := by
        intro σ hσ; rw [hT'fin.mem_toFinset] at hσ
        exact ⟨(T'.isRelLowerSet_faces hσ).1, fun τ hτσ hτ ↦
          hT'fin.mem_toFinset.mpr (T'.isRelLowerSet_faces.mem_of_le hσ hτσ hτ)⟩
      have heq : finsetToComplex hT'fin.toFinset hdown = T' :=
        PreAbstractSimplicialComplex.ext hT'fin.coe_toFinset
      refine ⟨hdown, ?_⟩
      rw [heq]
      exact hT'
  have hT'_img : T'.faces ∈ trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V))) :=
    Finset.mem_image.mpr ⟨hT'fin.toFinset, hT'_in, hT'fin.coe_toFinset⟩
  have hne : (trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V)))).Nonempty :=
    ⟨T'.faces, hT'_img⟩
  have hfaces_eq : (orderMinimalSpanningTree hwo X hXfin k).faces =
      (trees.image (fun S : Finset (Finset V) ↦ (↑S : Set (Finset V)))).min' hne := by
    dsimp [orderMinimalSpanningTree, finsetToComplex]
    exact (Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem _ _))).2
  rw [hfaces_eq]
  exact Finset.min'_le _ _ hT'_img

/-- If `T` is an order-minimal spanning tree of `(X, ord)`, then for every edge-exchange pair
`(σ, τ)` of `T`, `τ ≤ σ`. -/
theorem IsOrderMinimalSpanningTree.le_of_isEdgeExchangePair {ord : LinearOrder (Finset V)}
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k] [Nontrivial k]
    (hT : IsOrderMinimalSpanningTree ord X k T) {σ τ : Finset V}
    (hex : let _ := vertexLinearOrderOfSimplexOrder ord; IsEdgeExchangePair X k T σ τ) :
    @LE.le (Finset V) ord.toLE τ σ := by
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  obtain ⟨hσX, hσ2, hσT, hτT, hτ2, hT'⟩ := hex
  let T' := edgeExchangeComplex T σ τ
  have hT1 : T.skeleton 1 = T := hT.1.skeleton_one_eq
  have hσ0 : ∀ v ∈ σ, ({v} : Finset V) ∈ T := fun v hv ↦
    (hT.1.zero_simplices_eq v).mpr (X.singleton_mem_of_mem hσX hv)
  have hmemT' : ∀ {η : Finset V}, η ∈ T' ↔ (η ∈ T ∧ η ≠ τ) ∨ η = σ :=
    fun {_} ↦ mem_edgeExchangeComplex_iff hT1 hσ2 hτ2 hσ0
  by_contra hlt
  have hgt : @LT.lt (Finset V) ord.toLT σ τ :=
    @lt_of_not_ge (Finset V) ord _ _ hlt
  have hdiff_eq : (T'.faces \ T.faces) ∪ (T.faces \ T'.faces) = {σ, τ} := by
    ext η
    change (η ∈ T' ∧ η ∉ T) ∨ (η ∈ T ∧ η ∉ T') ↔ η = σ ∨ η = τ
    simp only [hmemT']
    constructor
    · rintro (⟨⟨hηT, _⟩ | rfl, hη_not_T⟩ | ⟨hηT, hnot⟩)
      · exact (hη_not_T hηT).elim
      · exact Or.inl rfl
      · by_cases hητ : η = τ
        · exact Or.inr hητ
        · exact (hnot (Or.inl ⟨hηT, hητ⟩)).elim
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inr rfl, hσT⟩
      · refine Or.inr ⟨hτT, ?_⟩
        rintro (⟨_, hne⟩ | hστ)
        · exact hne rfl
        · exact hσT (hστ ▸ hτT)
  have hT'ltT : SetLexLT T'.faces T.faces := by
    refine ⟨σ, ⟨hmemT'.mpr (Or.inr rfl), hσT⟩, fun y hy ↦ ?_⟩
    rw [hdiff_eq] at hy
    rcases hy with hy1 | hy2
    · exact hy1 ▸ ord.le_refl σ
    · exact hy2 ▸ @le_of_lt (Finset V) ord.toPreorder _ _ hgt
  have hTleT' : SetLexLE T.faces T'.faces := hT.2 T' hT'
  rcases hTleT' with heq | hTltT'
  · exact hT'ltT.ne heq.symm
  · exact setLexLT_asymm hTltT' hT'ltT

/-- Over an integral domain `k`, a spanning tree `T` of a finite ordered simplicial complex
`(X, ord)` is order-minimal if and only if there is no edge-exchange pair `(σ, τ)` with
`σ ≤ τ`. -/
theorem isOrderMinimalSpanningTree_iff_no_edgeExchange {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) {X T : PreAbstractSimplicialComplex V}
    (hXfin : X.faces.Finite) {k : Type v} [Ring k] [IsDomain k]
    (hT : let _ := vertexLinearOrderOfSimplexOrder ord; IsHomologicalSpanningTree X k T) :
    IsOrderMinimalSpanningTree ord X k T ↔
      ¬ ∃ σ τ : Finset V,
        (let _ := vertexLinearOrderOfSimplexOrder ord; IsEdgeExchangePair X k T σ τ) ∧
          @LE.le (Finset V) ord.toLE σ τ := by
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  constructor
  · rintro hmin ⟨σ, τ, hex, hστ⟩
    have hτσ : @LE.le (Finset V) ord.toLE τ σ := hmin.le_of_isEdgeExchangePair hex
    have heq : σ = τ := ord.le_antisymm _ _ hστ hτσ
    exact hex.2.2.1 (heq ▸ hex.2.2.2.1)
  · intro hno
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    let Tmin := orderMinimalSpanningTree hwo X hXfin k
    have hmin : IsOrderMinimalSpanningTree ord X k Tmin :=
      isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo X hXfin k
    suffices hTeq : T = Tmin by
      rw [hTeq]
      exact hmin.2 T' hT'
    by_contra hne
    have hle : SetLexLE Tmin.faces T.faces := hmin.2 T hT
    have hlt : SetLexLT Tmin.faces T.faces := hle.resolve_left fun h ↦
      hne (PreAbstractSimplicialComplex.ext h.symm)
    obtain ⟨σ₀, hσ₀_diff, hσ₀_min⟩ := hlt
    have hσ₀_Tmin : σ₀ ∈ Tmin := hσ₀_diff.1
    have hσ₀_not_T : σ₀ ∉ T := hσ₀_diff.2
    have hσ₀_X : σ₀ ∈ X := hmin.1.le hσ₀_Tmin
    have hσ₀_card : σ₀.card = 2 := by
      have hle2 : σ₀.card ≤ 2 :=
        (PreAbstractSimplicialComplex.skeleton_eq_self_iff.mp hmin.1.skeleton_one_eq) σ₀ hσ₀_Tmin
      have hpos : 1 ≤ σ₀.card := Finset.card_pos.mpr (Tmin.isRelLowerSet_faces hσ₀_Tmin).1
      by_cases hc1 : σ₀.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        exact (hσ₀_not_T ((hT.zero_simplices_eq v).mpr hσ₀_X)).elim
      · omega
    let σ : X.Simplex 1 := ⟨σ₀, ⟨hσ₀_X, hσ₀_card⟩⟩
    obtain ⟨c, hz, _⟩ := hT.existsUnique_treeChain_sub_mem_cycles (single σ 1)
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm] at hz
    have hex_τ : ∃ τ : T.Simplex 1, τ ∈ c.support ∧ τ.1 ∉ Tmin := by
      by_contra hall
      push Not at hall
      let σ_min : Tmin.Simplex 1 := ⟨σ₀, ⟨hσ₀_Tmin, hσ₀_card⟩⟩
      classical
      let c_min : SimplicialChain Tmin k 1 :=
        Finsupp.ofSupportFinite (fun e : Tmin.Simplex 1 ↦
          if he : e.1 ∈ T then c ⟨e.1, ⟨he, e.2.2⟩⟩ else 0)
          (((c.support.image Subtype.val).finite_toSet.preimage
            (f := fun e : Tmin.Simplex 1 ↦ e.1) (fun _ _ _ _ h ↦ Subtype.ext h)).subset
              fun e he ↦ by
            rw [Function.mem_support] at he
            split_ifs at he with heT
            · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨⟨e.1, ⟨heT, e.2.2⟩⟩, Finsupp.mem_support_iff.mpr he, rfl⟩)
            · exact (he rfl).elim)
      have hincl_eq : subcomplexChainIncl hmin.1.le k 1 c_min =
          subcomplexChainIncl hT.le k 1 c := by
        ext e
        by_cases heT : e.1 ∈ T
        · have h1 : subcomplexChainIncl hT.le k 1 c e = c ⟨e.1, ⟨heT, e.2.2⟩⟩ := by
            have hmap : Simplex.mapOfLE hT.le ⟨e.1, ⟨heT, e.2.2⟩⟩ = e := Subtype.ext rfl
            conv_lhs => rw [← hmap]
            exact subcomplexChainIncl_apply_of_mem hT.le k c ⟨e.1, ⟨heT, e.2.2⟩⟩
          rw [h1]
          by_cases heTmin : e.1 ∈ Tmin
          · have h2 : subcomplexChainIncl hmin.1.le k 1 c_min e =
                c_min ⟨e.1, ⟨heTmin, e.2.2⟩⟩ := by
              have hmap : Simplex.mapOfLE hmin.1.le ⟨e.1, ⟨heTmin, e.2.2⟩⟩ = e := Subtype.ext rfl
              conv_lhs => rw [← hmap]
              exact subcomplexChainIncl_apply_of_mem hmin.1.le k c_min ⟨e.1, ⟨heTmin, e.2.2⟩⟩
            rw [h2]
            change (if he : e.1 ∈ T then c ⟨e.1, ⟨he, e.2.2⟩⟩ else 0) = _
            simp [heT]
          · rw [subcomplexChainIncl_apply_of_notMem hmin.1.le k c_min heTmin]
            by_contra hc_ne
            exact heTmin (hall ⟨e.1, ⟨heT, e.2.2⟩⟩ (Finsupp.mem_support_iff.mpr (Ne.symm hc_ne)))
        · rw [subcomplexChainIncl_apply_of_notMem hT.le k c heT]
          by_cases heTmin : e.1 ∈ Tmin
          · have h2 : subcomplexChainIncl hmin.1.le k 1 c_min e =
                c_min ⟨e.1, ⟨heTmin, e.2.2⟩⟩ := by
              have hmap : Simplex.mapOfLE hmin.1.le ⟨e.1, ⟨heTmin, e.2.2⟩⟩ = e := Subtype.ext rfl
              conv_lhs => rw [← hmap]
              exact subcomplexChainIncl_apply_of_mem hmin.1.le k c_min ⟨e.1, ⟨heTmin, e.2.2⟩⟩
            rw [h2]
            change (if he : e.1 ∈ T then c ⟨e.1, ⟨he, e.2.2⟩⟩ else 0) = 0
            simp [heT]
          · rw [subcomplexChainIncl_apply_of_notMem hmin.1.le k c_min heTmin]
      have hcycle_min : simplicialBoundary Tmin k 0 (c_min - single σ_min 1) = 0 := by
        apply subcomplexChainIncl_injective hmin.1.le k 0
        have hcomm_min := congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hmin.1.le k 0)) (c_min - single σ_min 1)
        simp only [LinearMap.comp_apply] at hcomm_min
        have hmap_σ : Simplex.mapOfLE hmin.1.le σ_min = σ := Subtype.ext rfl
        rw [← hcomm_min, map_sub, hincl_eq, subcomplexChainIncl_single, hmap_σ, map_sub,
          hcomm, hz, sub_self, map_zero]
      have hdiff0 : c_min - single σ_min 1 = 0 :=
        hmin.1.boundary_one_injective (hcycle_min.trans (map_zero _).symm)
      have hcoeff := congrFun (congrArg DFunLike.coe hdiff0) σ_min
      rw [Finsupp.sub_apply, Finsupp.zero_apply, sub_eq_zero] at hcoeff
      have hcmin_sigma : c_min σ_min = 0 := by
        change (if he : σ₀ ∈ T then c ⟨σ₀, ⟨he, hσ₀_card⟩⟩ else 0) = 0
        simp [hσ₀_not_T]
      rw [hcmin_sigma, single_eq_same] at hcoeff
      exact zero_ne_one hcoeff
    obtain ⟨τ, hτ_supp, hτ_not_Tmin⟩ := hex_τ
    have hex_pair : IsEdgeExchangePair X k T σ₀ τ.1 :=
      ⟨hσ₀_X, hσ₀_card, hσ₀_not_T, τ.2.1, τ.2.2, hT.edgeExchange σ hσ₀_not_T c hz.symm hτ_supp⟩
    have hle_στ : @LE.le (Finset V) ord.toLE σ₀ τ.1 :=
      hσ₀_min τ.1 (Or.inr ⟨τ.2.1, hτ_not_Tmin⟩)
    exact hno ⟨σ₀, τ.1, hex_pair, hle_στ⟩

/-- The leading simplex `LS(c)` of a nonzero `n`-chain `c : SimplicialChain X k n` is the maximum
simplex (with respect to the simplex linear order `ord`) in `c.support`. -/
@[expose] def leadingSimplex (ord : LinearOrder (Finset V)) {X : PreAbstractSimplicialComplex V}
    {k : Type v} [Semiring k] {n : ℕ} {c : SimplicialChain X k n} (hc : c ≠ 0) :
    Finset V :=
  let _ := ord
  (c.support.image Subtype.val).max' ((Finsupp.support_nonempty_iff.mpr hc).image _)

/-- Every simplex in `c.support` is `≤ leadingSimplex ord hc`. -/
theorem le_leadingSimplex_of_mem_support {ord : LinearOrder (Finset V)}
    {X : PreAbstractSimplicialComplex V} {k : Type v} [Semiring k] {n : ℕ}
    {c : SimplicialChain X k n} (hc : c ≠ 0) {σ : X.Simplex n} (hσ : σ ∈ c.support) :
    @LE.le (Finset V) ord.toLE σ.1 (leadingSimplex ord hc) :=
  @Finset.le_max' (Finset V) ord (c.support.image Subtype.val) σ.1
    (Finset.mem_image_of_mem Subtype.val hσ)

/-- There exists `σ ∈ c.support` with `σ.1 = leadingSimplex ord hc`. -/
theorem exists_mem_support_leadingSimplex {ord : LinearOrder (Finset V)}
    {X : PreAbstractSimplicialComplex V} {k : Type v} [Semiring k] {n : ℕ}
    {c : SimplicialChain X k n} (hc : c ≠ 0) :
    ∃ σ ∈ c.support, σ.1 = leadingSimplex ord hc :=
  Finset.mem_image.mp (@Finset.max'_mem (Finset V) ord _ _)

/-- `leadingSimplex ord hc` belongs to `X`. -/
theorem leadingSimplex_mem {ord : LinearOrder (Finset V)} {X : PreAbstractSimplicialComplex V}
    {k : Type v} [Semiring k] {n : ℕ} {c : SimplicialChain X k n} (hc : c ≠ 0) :
    leadingSimplex ord hc ∈ X := by
  obtain ⟨σ, _, hσ_eq⟩ := exists_mem_support_leadingSimplex hc
  exact hσ_eq ▸ σ.2.1

/-- Let `T` be an order-minimal spanning tree of `(X, ord)` over an integral domain `k`. For
every nonzero `1`-cycle `z ∈ Z_1(X; k)`, `LS(z) ∈ X \ T`. -/
theorem leadingSimplex_notMem_of_isOrderMinimalSpanningTree {ord : LinearOrder (Finset V)}
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k] [IsDomain k]
    (hT : IsOrderMinimalSpanningTree ord X k T)
    {z : SimplicialChain X k 1}
    (hz : let _ := vertexLinearOrderOfSimplexOrder ord; z ∈ cycleSubmodule X k 1)
    (hz_ne : z ≠ 0) :
    leadingSimplex ord hz_ne ∉ T := by
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  classical
  let S : Finset (X.Simplex 1) := z.support.filter fun σ ↦ σ.1 ∉ T
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz_in_T : z ∈ subcomplexChainSubmodule hT.1.le k 1 := by
      rw [mem_subcomplexChainSubmodule_iff hT.1.le]
      intro σ hσ
      by_contra hnot
      have : σ ∈ S := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hσ, hnot⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    obtain ⟨cT, hcT⟩ := hz_in_T
    have hbd0 : simplicialBoundary X k 0 (subcomplexChainIncl hT.1.le k 1 cT) = 0 := by
      rw [hcT]
      exact LinearMap.mem_ker.mp hz
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT.1.le k 0)) cT
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm] at hbd0
    have hcT0 : cT = 0 := hT.1.boundary_one_injective
      (subcomplexChainIncl_injective hT.1.le k 0 (hbd0.trans (map_zero _).symm))
    apply hz_ne
    rw [← hcT, hcT0, map_zero]
  let cTree : X.Simplex 1 → SimplicialChain T k 1 := fun σ ↦
    (hT.1.existsUnique_treeChain_sub_mem_cycles (single σ 1)).choose
  have hcTree_bd : ∀ σ : X.Simplex 1,
      subcomplexChainIncl hT.1.le k 0 (simplicialBoundary T k 0 (cTree σ)) =
        simplicialBoundary X k 0 (single σ 1) := by
    intro σ
    have hspec : single σ 1 - subcomplexChainIncl hT.1.le k 1 (cTree σ) ∈ cycleSubmodule X k 1 :=
      (hT.1.existsUnique_treeChain_sub_mem_cycles (single σ 1)).choose_spec.1
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hspec
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT.1.le k 0)) (cTree σ)
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    exact hspec.symm
  let zApprox : SimplicialChain X k 1 :=
    ∑ σ ∈ S, z σ • (single σ 1 - subcomplexChainIncl hT.1.le k 1 (cTree σ))
  have hz_eq : z = zApprox := by
    have hdiff_in_T : z - zApprox ∈ subcomplexChainSubmodule hT.1.le k 1 := by
      rw [mem_subcomplexChainSubmodule_iff hT.1.le]
      intro e he
      by_contra he_not_T
      have he_approx : zApprox e = z e := by
        dsimp [zApprox]
        rw [finsetSum_apply]
        by_cases heS : e ∈ S
        · rw [Finset.sum_eq_single e]
          · simp [subcomplexChainIncl_apply_of_notMem hT.1.le k (cTree e) he_not_T]
          · intro σ _ hσe
            simp [Ne.symm hσe,
              subcomplexChainIncl_apply_of_notMem hT.1.le k (cTree σ) he_not_T]
          · intro h; exact (h heS).elim
        · have hze0 : z e = 0 := by
            by_contra hne
            exact heS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, he_not_T⟩)
          rw [hze0]
          apply Finset.sum_eq_zero
          intro σ hσS
          have hσe : σ ≠ e := fun h ↦ heS (h ▸ hσS)
          simp [hσe,
            subcomplexChainIncl_apply_of_notMem hT.1.le k (cTree σ) he_not_T]
      exact he (by simp [he_approx])
    obtain ⟨cT, hcT⟩ := hdiff_in_T
    have hbd_approx : simplicialBoundary X k 0 zApprox = 0 := by
      dsimp [zApprox]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro σ _
      rw [map_smul, map_sub]
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hT.1.le k 0)) (cTree σ)
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hcTree_bd σ, sub_self, smul_zero]
    have hbd0 : simplicialBoundary X k 0 (subcomplexChainIncl hT.1.le k 1 cT) = 0 := by
      rw [hcT, map_sub, LinearMap.mem_ker.mp hz, hbd_approx, sub_zero]
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT.1.le k 0)) cT
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm] at hbd0
    have hcT0 : cT = 0 := hT.1.boundary_one_injective
      (subcomplexChainIncl_injective hT.1.le k 0 (hbd0.trans (map_zero _).symm))
    have hdiff0 : z - zApprox = 0 := by
      rw [← hcT, hcT0, map_zero]
    exact sub_eq_zero.mp hdiff0
  let S_vals : Finset (Finset V) := S.image Subtype.val
  have hS_vals_ne : S_vals.Nonempty := hS_ne.image Subtype.val
  let maxVal : Finset V := S_vals.max' hS_vals_ne
  obtain ⟨σstar, hσstar_S, hσstar_val⟩ := Finset.mem_image.mp (Finset.max'_mem S_vals hS_vals_ne)
  have hσstar_not_T : σstar.1 ∉ T := (Finset.mem_filter.mp hσstar_S).2
  have hσstar_supp : σstar ∈ z.support := by
    rw [hz_eq]
    have hz_star : zApprox σstar = z σstar := by
      dsimp [zApprox]
      rw [finsetSum_apply, Finset.sum_eq_single σstar]
      · simp [subcomplexChainIncl_apply_of_notMem hT.1.le k (cTree σstar) hσstar_not_T]
      · intro σ _ hσσ
        simp [Ne.symm hσσ,
          subcomplexChainIncl_apply_of_notMem hT.1.le k (cTree σ) hσstar_not_T]
      · intro h; exact (h hσstar_S).elim
    rw [Finsupp.mem_support_iff, hz_star]
    exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hσstar_S).1
  have hle_maxVal : @LE.le (Finset V) ord.toLE (leadingSimplex ord hz_ne) σstar.1 := by
    obtain ⟨e, he_supp, he_val⟩ := exists_mem_support_leadingSimplex hz_ne
    rw [← he_val]
    by_cases heT : e.1 ∈ T
    · rw [hz_eq, Finsupp.mem_support_iff] at he_supp
      dsimp [zApprox] at he_supp
      rw [finsetSum_apply] at he_supp
      obtain ⟨σ, hσS, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he_supp
      have hσ_not_T : σ.1 ∉ T := (Finset.mem_filter.mp hσS).2
      have he_ne_σ : e ≠ σ := fun h ↦ hσ_not_T (h ▸ heT)
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, single_apply, he_ne_σ.symm,
        ↓reduceIte, zero_sub, smul_eq_mul, mul_neg, ne_eq, neg_eq_zero, mul_eq_zero,
        not_or] at hterm
      let eT : T.Simplex 1 := ⟨e.1, ⟨heT, e.2.2⟩⟩
      have he_eq : Simplex.mapOfLE hT.1.le eT = e := Subtype.ext rfl
      rw [← he_eq, subcomplexChainIncl_apply_of_mem] at hterm
      have heT_supp : eT ∈ (cTree σ).support := Finsupp.mem_support_iff.mpr hterm.2
      have hex_pair : IsEdgeExchangePair X k T σ.1 e.1 :=
        ⟨σ.2.1, σ.2.2, hσ_not_T, heT, e.2.2,
          hT.1.edgeExchange σ hσ_not_T (cTree σ) (hcTree_bd σ) heT_supp⟩
      have he_le_σ : @LE.le (Finset V) ord.toLE e.1 σ.1 :=
        hT.le_of_isEdgeExchangePair hex_pair
      have hσ_le_star : @LE.le (Finset V) ord.toLE σ.1 σstar.1 := by
        rw [hσstar_val]
        exact Finset.le_max' S_vals σ.1 (Finset.mem_image_of_mem Subtype.val hσS)
      exact ord.le_trans e.1 σ.1 σstar.1 he_le_σ hσ_le_star
    · have heS : e ∈ S := Finset.mem_filter.mpr ⟨he_supp, heT⟩
      rw [hσstar_val]
      exact Finset.le_max' S_vals e.1 (Finset.mem_image_of_mem Subtype.val heS)
  have hge_maxVal : @LE.le (Finset V) ord.toLE σstar.1 (leadingSimplex ord hz_ne) :=
    le_leadingSimplex_of_mem_support hz_ne hσstar_supp
  have hls_eq : leadingSimplex ord hz_ne = σstar.1 :=
    ord.le_antisymm _ _ hle_maxVal hge_maxVal
  rw [hls_eq]
  exact hσstar_not_T

end OrderMinimalSpanningTrees

section TriangleExample

private def triangleFacesF3 : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

private def triangleFacesT1 : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 2}, {1, 2}}

private def triangleFacesT2 : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {0, 2}}

private def triangleFacesT3 : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {1, 2}}

/-- The hollow triangle simplicial complex `F_3` on `Fin 3` with vertices `{0}, {1}, {2}` and
edges `{0, 1}, {0, 2}, {1, 2}`. -/
def triangleComplexF3 : PreAbstractSimplicialComplex (Fin 3) :=
  finsetToComplex triangleFacesF3 (by decide)

/-- Spanning tree `T_1` of `triangleComplexF3` omitting edge `{0, 1}` (edges `{0, 2}` and
`{1, 2}`). -/
def triangleTreeT1 : PreAbstractSimplicialComplex (Fin 3) :=
  finsetToComplex triangleFacesT1 (by decide)

/-- Spanning tree `T_2` of `triangleComplexF3` omitting edge `{1, 2}` (edges `{0, 1}` and
`{0, 2}`). -/
def triangleTreeT2 : PreAbstractSimplicialComplex (Fin 3) :=
  finsetToComplex triangleFacesT2 (by decide)

/-- Spanning tree `T_3` of `triangleComplexF3` omitting edge `{0, 2}` (edges `{0, 1}` and
`{1, 2}`). -/
def triangleTreeT3 : PreAbstractSimplicialComplex (Fin 3) :=
  finsetToComplex triangleFacesT3 (by decide)

private lemma isHomologicalSpanningTree_triangleTreeT2 (k : Type v) [Ring k] :
    IsHomologicalSpanningTree triangleComplexF3 k triangleTreeT2 := by
  have hle : triangleTreeT2 ≤ triangleComplexF3 := fun σ hσ ↦ by
    change σ ∈ (↑triangleFacesT2 : Set (Finset (Fin 3))) at hσ
    change σ ∈ (↑triangleFacesF3 : Set (Finset (Fin 3)))
    rw [Finset.mem_coe] at hσ ⊢
    revert σ hσ; decide
  have h0 : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ triangleTreeT2 ↔
      ({v} : Finset (Fin 3)) ∈ triangleComplexF3 := fun v ↦ by
    change ({v} : Finset (Fin 3)) ∈ (↑triangleFacesT2 : Set (Finset (Fin 3))) ↔
      ({v} : Finset (Fin 3)) ∈ (↑triangleFacesF3 : Set (Finset (Fin 3)))
    rw [Finset.mem_coe, Finset.mem_coe]
    fin_cases v <;> decide
  have hemb_pair : ∀ (K : PreAbstractSimplicialComplex (Fin 3)) (a b : Fin 3) (hab : a < b)
      (e : K.Simplex 1), e.1 = {a, b} →
      Simplex.vertexEmbedding e 0 = a ∧ Simplex.vertexEmbedding e 1 = b := by
    intro K a b hab e he
    have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
      (Simplex.vertexEmbedding e).strictMono (by decide)
    have h0m : Simplex.vertexEmbedding e 0 ∈ ({a, b} : Finset (Fin 3)) :=
      he ▸ Simplex.vertexEmbedding_mem e 0
    have h1m : Simplex.vertexEmbedding e 1 ∈ ({a, b} : Finset (Fin 3)) :=
      he ▸ Simplex.vertexEmbedding_mem e 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1 <;> simp_all [lt_asymm hab]
  have he01T : ({0, 1} : Finset (Fin 3)) ∈ triangleTreeT2 :=
    Finset.mem_coe.mpr (by decide : ({0, 1} : Finset (Fin 3)) ∈ triangleFacesT2)
  have he02T : ({0, 2} : Finset (Fin 3)) ∈ triangleTreeT2 :=
    Finset.mem_coe.mpr (by decide : ({0, 2} : Finset (Fin 3)) ∈ triangleFacesT2)
  let e01 : triangleTreeT2.Simplex 1 := ⟨{0, 1}, ⟨he01T, by decide⟩⟩
  let e02 : triangleTreeT2.Simplex 1 := ⟨{0, 2}, ⟨he02T, by decide⟩⟩
  obtain ⟨h01_0, h01_1⟩ := hemb_pair triangleTreeT2 0 1 (by decide) e01 rfl
  obtain ⟨h02_0, h02_1⟩ := hemb_pair triangleTreeT2 0 2 (by decide) e02 rfl
  have hinj : Function.Injective (simplicialBoundary triangleTreeT2 k 0) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc_sum : c = single e01 (c e01) + single e02 (c e02) := by
      ext e
      have he_cases : e = e01 ∨ e = e02 := by
        obtain ⟨σ, hσT, hcard⟩ := e
        have hmem : σ ∈ triangleFacesT2 := Finset.mem_coe.mp hσT
        have h2 : ∀ s ∈ triangleFacesT2, s.card = 2 → s = {0, 1} ∨ s = {0, 2} := by decide
        rcases h2 σ hmem hcard with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases he_cases with rfl | rfl <;>
        simp [e01, e02, show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
          show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]
    rw [hc_sum, map_add, simplicialBoundary_zero_single, simplicialBoundary_zero_single] at hc
    have hv1 : ({1} : Finset (Fin 3)) ∈ triangleTreeT2 :=
      Finset.mem_coe.mpr (by decide : ({1} : Finset (Fin 3)) ∈ triangleFacesT2)
    have hv2 : ({2} : Finset (Fin 3)) ∈ triangleTreeT2 :=
      Finset.mem_coe.mpr (by decide : ({2} : Finset (Fin 3)) ∈ triangleFacesT2)
    have hc1 := congrFun (congrArg DFunLike.coe hc) ⟨{1}, ⟨hv1, by decide⟩⟩
    have hc2 := congrFun (congrArg DFunLike.coe hc) ⟨{2}, ⟨hv2, by decide⟩⟩
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply, single_apply,
      Subtype.ext_iff, Simplex.face_zero_one_val, Simplex.face_one_one_val,
      h01_0, h01_1, h02_0, h02_1] at hc1 hc2
    simp only [show ({0} : Finset (Fin 3)) ≠ {1} by decide,
      show ({2} : Finset (Fin 3)) ≠ {1} by decide,
      show ({1} : Finset (Fin 3)) ≠ {2} by decide,
      show ({0} : Finset (Fin 3)) ≠ {2} by decide, ↓reduceIte, sub_zero, add_zero,
      zero_add] at hc1 hc2
    rw [hc_sum, hc1, hc2]
    simp
  have hB0 : Submodule.map (subcomplexChainIncl hle k 0) (boundarySubmodule triangleTreeT2 k 0) =
      boundarySubmodule triangleComplexF3 k 0 := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨subcomplexChainIncl hle k 1 d,
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hle k 0)) d⟩
    · rintro _ ⟨d, rfl⟩
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d₁ d₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | single x a =>
        have hx_smul : single x a = a • single x 1 := by rw [smul_single, smul_eq_mul, mul_one]
        rw [hx_smul, map_smul]
        refine Submodule.smul_mem _ a ?_
        have hx_cases : x.1 = {0, 1} ∨ x.1 = {0, 2} ∨ x.1 = {1, 2} :=
          (by decide : ∀ s ∈ triangleFacesF3, s.card = 0 + 1 + 1 →
            s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2}) x.1 (Finset.mem_coe.mp x.2.1) x.2.2
        rcases hx_cases with hx01 | hx02 | hx12
        · refine ⟨simplicialBoundary triangleTreeT2 k 0 (single e01 1), ⟨single e01 1, rfl⟩, ?_⟩
          have hcomm := congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl hle k 0)) (single e01 1)
          simp only [LinearMap.comp_apply, subcomplexChainIncl_single] at hcomm
          have hmap : Simplex.mapOfLE hle e01 = x := Subtype.ext hx01.symm
          rw [← hcomm, hmap]
        · refine ⟨simplicialBoundary triangleTreeT2 k 0 (single e02 1), ⟨single e02 1, rfl⟩, ?_⟩
          have hcomm := congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl hle k 0)) (single e02 1)
          simp only [LinearMap.comp_apply, subcomplexChainIncl_single] at hcomm
          have hmap : Simplex.mapOfLE hle e02 = x := Subtype.ext hx02.symm
          rw [← hcomm, hmap]
        · let c12 : SimplicialChain triangleTreeT2 k 1 := single e02 1 - single e01 1
          refine ⟨simplicialBoundary triangleTreeT2 k 0 c12, ⟨c12, rfl⟩, ?_⟩
          obtain ⟨hx_0, hx_1⟩ := hemb_pair triangleComplexF3 1 2 (by decide) x hx12
          have hcomm := congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl hle k 0)) c12
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm]
          simp only [c12, map_sub, subcomplexChainIncl_single, simplicialBoundary_zero_single]
          ext w
          simp only [Finsupp.sub_apply, single_apply, Subtype.ext_iff,
            Simplex.face_zero_one_val, Simplex.face_one_one_val]
          have hm02_0 : Simplex.vertexEmbedding (Simplex.mapOfLE hle e02) 0 = 0 := h02_0
          have hm02_1 : Simplex.vertexEmbedding (Simplex.mapOfLE hle e02) 1 = 2 := h02_1
          have hm01_0 : Simplex.vertexEmbedding (Simplex.mapOfLE hle e01) 0 = 0 := h01_0
          have hm01_1 : Simplex.vertexEmbedding (Simplex.mapOfLE hle e01) 1 = 1 := h01_1
          rw [hm02_0, hm02_1, hm01_0, hm01_1, hx_0, hx_1]
          have hw_cases : w.1 = {0} ∨ w.1 = {1} ∨ w.1 = {2} :=
            (by decide : ∀ s : Finset (Fin 3), s.card = 0 + 1 →
              s = {0} ∨ s = {1} ∨ s = {2}) w.1 w.2.2
          rcases hw_cases with hw | hw | hw <;> rw [hw] <;> simp
  exact ⟨hle, h0, hinj, hB0⟩

/-- Over any integral domain `k`, the homological spanning trees of `triangleComplexF3` are
precisely `triangleTreeT1`, `triangleTreeT2`, and `triangleTreeT3`. -/
theorem isHomologicalSpanningTree_triangleComplexF3_iff (k : Type v) [Ring k] [IsDomain k]
    (T : PreAbstractSimplicialComplex (Fin 3)) :
    IsHomologicalSpanningTree triangleComplexF3 k T ↔
      T = triangleTreeT1 ∨ T = triangleTreeT2 ∨ T = triangleTreeT3 := by
  have hT2 : IsHomologicalSpanningTree triangleComplexF3 k triangleTreeT2 :=
    isHomologicalSpanningTree_triangleTreeT2 k
  let x12 : triangleComplexF3.Simplex 1 :=
    ⟨{1, 2}, ⟨Finset.mem_coe.mpr (by decide), by decide⟩⟩
  have hx12_not : x12.1 ∉ triangleTreeT2 := by
    change ({1, 2} : Finset (Fin 3)) ∉ (↑triangleFacesT2 : Set (Finset (Fin 3)))
    rw [Finset.mem_coe]; decide
  let e01 : triangleTreeT2.Simplex 1 :=
    ⟨{0, 1}, ⟨Finset.mem_coe.mpr (by decide), by decide⟩⟩
  let e02 : triangleTreeT2.Simplex 1 :=
    ⟨{0, 2}, ⟨Finset.mem_coe.mpr (by decide), by decide⟩⟩
  let c12 : SimplicialChain triangleTreeT2 k 1 := single e02 1 - single e01 1
  have hc12_bd : subcomplexChainIncl hT2.le k 0 (simplicialBoundary triangleTreeT2 k 0 c12) =
      simplicialBoundary triangleComplexF3 k 0 (single x12 1) := by
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT2.le k 0)) c12
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    ext w
    have hemb : ∀ (K : PreAbstractSimplicialComplex (Fin 3)) (a b : Fin 3) (hab : a < b)
        (e : K.Simplex 1), e.1 = {a, b} →
        Simplex.vertexEmbedding e 0 = a ∧ Simplex.vertexEmbedding e 1 = b := by
      intro K a b hab e he
      have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
        (Simplex.vertexEmbedding e).strictMono (by decide)
      have h0m : Simplex.vertexEmbedding e 0 ∈ ({a, b} : Finset (Fin 3)) :=
        he ▸ Simplex.vertexEmbedding_mem e 0
      have h1m : Simplex.vertexEmbedding e 1 ∈ ({a, b} : Finset (Fin 3)) :=
        he ▸ Simplex.vertexEmbedding_mem e 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
      rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1 <;> simp_all [lt_asymm hab]
    obtain ⟨h01_0, h01_1⟩ := hemb triangleComplexF3 0 1 (by decide)
      (Simplex.mapOfLE hT2.le e01) rfl
    obtain ⟨h02_0, h02_1⟩ := hemb triangleComplexF3 0 2 (by decide)
      (Simplex.mapOfLE hT2.le e02) rfl
    obtain ⟨hx_0, hx_1⟩ := hemb triangleComplexF3 1 2 (by decide) x12 rfl
    simp only [c12, map_sub, subcomplexChainIncl_single, simplicialBoundary_zero_single,
      Finsupp.sub_apply, single_apply, Subtype.ext_iff,
      Simplex.face_zero_one_val, Simplex.face_one_one_val,
      h01_0, h01_1, h02_0, h02_1, hx_0, hx_1]
    have hw_cases : w.1 = {0} ∨ w.1 = {1} ∨ w.1 = {2} :=
      (by decide : ∀ s : Finset (Fin 3), s.card = 0 + 1 →
        s = {0} ∨ s = {1} ∨ s = {2}) w.1 w.2.2
    rcases hw_cases with hw | hw | hw <;> rw [hw] <;> simp
  have he01_supp : e01 ∈ c12.support := by
    rw [Finsupp.mem_support_iff]
    have hne : e02 ≠ e01 := fun h ↦ by
      have hv : ({0, 2} : Finset (Fin 3)) = {0, 1} := congrArg Subtype.val h
      revert hv; decide
    simp [c12, hne]
  have he02_supp : e02 ∈ c12.support := by
    rw [Finsupp.mem_support_iff]
    have hne : e01 ≠ e02 := fun h ↦ by
      have hv : ({0, 1} : Finset (Fin 3)) = {0, 2} := congrArg Subtype.val h
      revert hv; decide
    simp [c12, hne]
  have hT1_eq : edgeExchangeComplex triangleTreeT2 x12.1 e01.1 = triangleTreeT1 := by
    apply PreAbstractSimplicialComplex.ext
    ext η
    change η ∈ edgeExchangeComplex triangleTreeT2 x12.1 e01.1 ↔ η ∈ triangleTreeT1
    rw [mem_edgeExchangeComplex_iff hT2.skeleton_one_eq (by decide) (by decide)
      (fun v _ ↦ (hT2.zero_simplices_eq v).mpr (Finset.mem_coe.mpr (by fin_cases v <;> decide)))]
    change ((η ∈ triangleFacesT2 ∧ η ≠ {0, 1}) ∨ η = {1, 2}) ↔ η ∈ triangleFacesT1
    revert η; decide
  have hT3_eq : edgeExchangeComplex triangleTreeT2 x12.1 e02.1 = triangleTreeT3 := by
    apply PreAbstractSimplicialComplex.ext
    ext η
    change η ∈ edgeExchangeComplex triangleTreeT2 x12.1 e02.1 ↔ η ∈ triangleTreeT3
    rw [mem_edgeExchangeComplex_iff hT2.skeleton_one_eq (by decide) (by decide)
      (fun v _ ↦ (hT2.zero_simplices_eq v).mpr (Finset.mem_coe.mpr (by fin_cases v <;> decide)))]
    change ((η ∈ triangleFacesT2 ∧ η ≠ {0, 2}) ∨ η = {1, 2}) ↔ η ∈ triangleFacesT3
    revert η; decide
  have hT1 : IsHomologicalSpanningTree triangleComplexF3 k triangleTreeT1 :=
    hT1_eq ▸ hT2.edgeExchange x12 hx12_not c12 hc12_bd he01_supp
  have hT3 : IsHomologicalSpanningTree triangleComplexF3 k triangleTreeT3 :=
    hT3_eq ▸ hT2.edgeExchange x12 hx12_not c12 hc12_bd he02_supp
  constructor
  · intro hT
    have hv0 : ({0} : Finset (Fin 3)) ∈ T :=
      (hT.zero_simplices_eq 0).mpr (Finset.mem_coe.mpr (by decide))
    have hv1 : ({1} : Finset (Fin 3)) ∈ T :=
      (hT.zero_simplices_eq 1).mpr (Finset.mem_coe.mpr (by decide))
    have hv2 : ({2} : Finset (Fin 3)) ∈ T :=
      (hT.zero_simplices_eq 2).mpr (Finset.mem_coe.mpr (by decide))
    have hnot_all : ¬ (({0, 1} : Finset (Fin 3)) ∈ T ∧ ({0, 2} : Finset (Fin 3)) ∈ T ∧
        ({1, 2} : Finset (Fin 3)) ∈ T) := by
      rintro ⟨h01, h02, h12⟩
      have hTeq : T = triangleComplexF3 := by
        apply le_antisymm hT.le
        intro σ hσ
        have hcases : σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 2} :=
          (by decide : ∀ s ∈ triangleFacesF3,
            s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2})
            σ (Finset.mem_coe.mp hσ)
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      subst hTeq
      let z : SimplicialChain triangleComplexF3 k 1 :=
        single x12 1 - subcomplexChainIncl hT2.le k 1 c12
      have hz_bd : simplicialBoundary triangleComplexF3 k 0 z = 0 := by
        have hcomm := congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT2.le k 0)) c12
        simp only [LinearMap.comp_apply] at hcomm
        rw [map_sub, hcomm, hc12_bd, sub_self]
      have hz0 : z = 0 := hT.boundary_one_injective (hz_bd.trans (map_zero _).symm)
      have hc := congrFun (congrArg DFunLike.coe hz0) x12
      rw [Finsupp.sub_apply, Finsupp.zero_apply, single_eq_same,
        subcomplexChainIncl_apply_of_notMem hT2.le k c12 hx12_not, sub_zero] at hc
      exact one_ne_zero hc
    have hconn01 : TreeConnected T 0 1 :=
      (hT.treeConnected_iff (Finset.mem_coe.mpr (by decide)) (Finset.mem_coe.mpr (by decide))).mpr
        (Relation.ReflTransGen.single ⟨by decide, Finset.mem_coe.mpr (by decide)⟩)
    have hconn02 : TreeConnected T 0 2 :=
      (hT.treeConnected_iff (Finset.mem_coe.mpr (by decide)) (Finset.mem_coe.mpr (by decide))).mpr
        (Relation.ReflTransGen.single ⟨by decide, Finset.mem_coe.mpr (by decide)⟩)
    have hconn10 : TreeConnected T 1 0 :=
      (hT.treeConnected_iff (Finset.mem_coe.mpr (by decide)) (Finset.mem_coe.mpr (by decide))).mpr
        (Relation.ReflTransGen.single ⟨by decide, Finset.mem_coe.mpr (by decide)⟩)
    have hinc : ∀ {a b : Fin 3}, a ≠ b → TreeConnected T a b →
        ∃ c : Fin 3, b ≠ c ∧ ({b, c} : Finset (Fin 3)) ∈ T := by
      intro a b hab hconn
      cases hconn with
      | refl => exact (hab rfl).elim
      | tail _ hadj => exact ⟨_, hadj.1.symm, by simpa [Finset.pair_comm] using hadj.2⟩
    obtain ⟨w1, hw1_ne, hw1_mem⟩ := hinc (by decide : (0 : Fin 3) ≠ 1) hconn01
    obtain ⟨w2, hw2_ne, hw2_mem⟩ := hinc (by decide : (0 : Fin 3) ≠ 2) hconn02
    obtain ⟨w0, hw0_ne, hw0_mem⟩ := hinc (by decide : (1 : Fin 3) ≠ 0) hconn10
    have hed0 : ({0, 1} : Finset (Fin 3)) ∈ T ∨ ({0, 2} : Finset (Fin 3)) ∈ T := by
      fin_cases w0
      · exact (hw0_ne rfl).elim
      · exact Or.inl hw0_mem
      · exact Or.inr hw0_mem
    have hed1 : ({0, 1} : Finset (Fin 3)) ∈ T ∨ ({1, 2} : Finset (Fin 3)) ∈ T := by
      fin_cases w1
      · exact Or.inl (by simpa [Finset.pair_comm] using hw1_mem)
      · exact (hw1_ne rfl).elim
      · exact Or.inr hw1_mem
    have hed2 : ({0, 2} : Finset (Fin 3)) ∈ T ∨ ({1, 2} : Finset (Fin 3)) ∈ T := by
      fin_cases w2
      · exact Or.inl (by simpa [Finset.pair_comm] using hw2_mem)
      · exact Or.inr (by simpa [Finset.pair_comm] using hw2_mem)
      · exact (hw2_ne rfl).elim
    have hfaces_sub : ∀ σ ∈ T, σ = {0} ∨ σ = {1} ∨ σ = {2} ∨
        σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 2} := fun σ hσ ↦
      (by decide : ∀ s ∈ triangleFacesF3,
        s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2})
        σ (Finset.mem_coe.mp (hT.le hσ))
    by_cases h01 : ({0, 1} : Finset (Fin 3)) ∈ T
    · by_cases h02 : ({0, 2} : Finset (Fin 3)) ∈ T
      · have hnot12 : ({1, 2} : Finset (Fin 3)) ∉ T := fun h12 ↦ hnot_all ⟨h01, h02, h12⟩
        refine Or.inr (Or.inl (PreAbstractSimplicialComplex.ext ?_))
        ext σ
        change σ ∈ T ↔ σ ∈ (↑triangleFacesT2 : Set (Finset (Fin 3)))
        rw [Finset.mem_coe]
        constructor
        · intro hσ
          rcases hfaces_sub σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
          · decide
          · exact (hnot12 hσ).elim
        · intro hσ
          have hc : σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1} ∨ σ = {0, 2} :=
            (by decide : ∀ s ∈ triangleFacesT2,
              s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2}) σ hσ
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
      · have h12 : ({1, 2} : Finset (Fin 3)) ∈ T := hed2.resolve_left h02
        refine Or.inr (Or.inr (PreAbstractSimplicialComplex.ext ?_))
        ext σ
        change σ ∈ T ↔ σ ∈ (↑triangleFacesT3 : Set (Finset (Fin 3)))
        rw [Finset.mem_coe]
        constructor
        · intro hσ
          rcases hfaces_sub σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
          · exact (h02 hσ).elim
          · decide
        · intro hσ
          have hc : σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1} ∨ σ = {1, 2} :=
            (by decide : ∀ s ∈ triangleFacesT3,
              s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {1, 2}) σ hσ
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have h02 : ({0, 2} : Finset (Fin 3)) ∈ T := hed0.resolve_left h01
      have h12 : ({1, 2} : Finset (Fin 3)) ∈ T := hed1.resolve_left h01
      refine Or.inl (PreAbstractSimplicialComplex.ext ?_)
      ext σ
      change σ ∈ T ↔ σ ∈ (↑triangleFacesT1 : Set (Finset (Fin 3)))
      rw [Finset.mem_coe]
      constructor
      · intro hσ
        rcases hfaces_sub σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact (h01 hσ).elim
        · decide
        · decide
      · intro hσ
        have hc : σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 2} ∨ σ = {1, 2} :=
          (by decide : ∀ s ∈ triangleFacesT1,
            s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 2} ∨ s = {1, 2}) σ hσ
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rintro (rfl | rfl | rfl)
    · exact hT1
    · exact hT2
    · exact hT3

/-- Under any linear order `ord` on `Finset (Fin 3)` satisfying `{0, 1} < {0, 2} < {1, 2}`, the
three spanning trees of `triangleComplexF3` satisfy `T_2 <_lex T_3 <_lex T_1`. -/
theorem triangleTrees_setLexLT (ord : LinearOrder (Finset (Fin 3)))
    (h01_02 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 1} {0, 2})
    (h02_12 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 2} {1, 2}) :
    @SetLexLT (Finset (Fin 3)) ord triangleTreeT2.faces triangleTreeT3.faces ∧
      @SetLexLT (Finset (Fin 3)) ord triangleTreeT3.faces triangleTreeT1.faces := by
  let _ := ord
  have hdiff23 : (triangleTreeT2.faces \ triangleTreeT3.faces) ∪
      (triangleTreeT3.faces \ triangleTreeT2.faces) = {{0, 2}, {1, 2}} := by
    ext η
    change ((η ∈ triangleFacesT2 ∧ η ∉ triangleFacesT3) ∨
      (η ∈ triangleFacesT3 ∧ η ∉ triangleFacesT2)) ↔ η = {0, 2} ∨ η = {1, 2}
    revert η; decide
  have hdiff31 : (triangleTreeT3.faces \ triangleTreeT1.faces) ∪
      (triangleTreeT1.faces \ triangleTreeT3.faces) = {{0, 1}, {0, 2}} := by
    ext η
    change ((η ∈ triangleFacesT3 ∧ η ∉ triangleFacesT1) ∨
      (η ∈ triangleFacesT1 ∧ η ∉ triangleFacesT3)) ↔ η = {0, 1} ∨ η = {0, 2}
    revert η; decide
  refine ⟨⟨{0, 2}, ⟨Finset.mem_coe.mpr (by decide),
      fun h ↦ absurd (Finset.mem_coe.mp h) (by decide)⟩, fun y hy ↦ ?_⟩,
    ⟨{0, 1}, ⟨Finset.mem_coe.mpr (by decide),
      fun h ↦ absurd (Finset.mem_coe.mp h) (by decide)⟩, fun y hy ↦ ?_⟩⟩
  · rw [hdiff23] at hy
    rcases hy with rfl | rfl
    · exact ord.le_refl _
    · exact @le_of_lt (Finset (Fin 3)) ord.toPreorder _ _ h02_12
  · rw [hdiff31] at hy
    rcases hy with rfl | rfl
    · exact ord.le_refl _
    · exact @le_of_lt (Finset (Fin 3)) ord.toPreorder _ _ h01_02

/-- Under any simplex linear order `ord` on `Fin 3` satisfying `{0, 1} < {0, 2} < {1, 2}`,
`triangleTreeT2` is the unique order-minimal spanning tree of `triangleComplexF3` over any
integral domain `k`. -/
theorem isOrderMinimalSpanningTree_triangleTreeT2 (ord : LinearOrder (Finset (Fin 3)))
    (h01_02 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 1} {0, 2})
    (h02_12 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 2} {1, 2})
    (k : Type v) [Ring k] [IsDomain k] :
    IsOrderMinimalSpanningTree ord triangleComplexF3 k triangleTreeT2 := by
  let _ := ord
  obtain ⟨hlt23, hlt31⟩ := triangleTrees_setLexLT ord h01_02 h02_12
  have hT2_std : IsHomologicalSpanningTree triangleComplexF3 k triangleTreeT2 :=
    isHomologicalSpanningTree_triangleTreeT2 k
  refine ⟨IsHomologicalSpanningTree.of_linearOrder inferInstance
      (vertexLinearOrderOfSimplexOrder ord) hT2_std,
    fun T' hT' ↦ ?_⟩
  have hT'_std : IsHomologicalSpanningTree triangleComplexF3 k T' :=
    IsHomologicalSpanningTree.of_linearOrder
      (vertexLinearOrderOfSimplexOrder ord) inferInstance hT'
  rcases (isHomologicalSpanningTree_triangleComplexF3_iff k T').mp hT'_std with rfl | rfl | rfl
  · exact Or.inr (setLexLT_trans hlt23 hlt31)
  · exact Or.inl rfl
  · exact Or.inr hlt23

/-- Under any simplex linear order `ord` on `Fin 3` satisfying `{0, 1} < {0, 2} < {1, 2}`,
`triangleTreeT1` (the spanning tree omitting `{0, 1}`) is not order-minimal over any integral
domain `k`. -/
theorem not_isOrderMinimalSpanningTree_triangleTreeT1 (ord : LinearOrder (Finset (Fin 3)))
    (h01_02 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 1} {0, 2})
    (h02_12 : @LT.lt (Finset (Fin 3)) ord.toLT {0, 2} {1, 2})
    (k : Type v) [Ring k] [IsDomain k] :
    ¬ IsOrderMinimalSpanningTree ord triangleComplexF3 k triangleTreeT1 := by
  let _ := ord
  intro hT1_min
  have hT2_min := isOrderMinimalSpanningTree_triangleTreeT2 ord h01_02 h02_12 k
  have heq : triangleTreeT1 = triangleTreeT2 := hT1_min.unique hT2_min
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ triangleTreeT2 :=
    Finset.mem_coe.mpr (by decide)
  rw [← heq] at h01_mem
  exact absurd (Finset.mem_coe.mp h01_mem) (by decide)

private structure LexSetFin3 where
  val : Set (Fin 3)

private instance : LinearOrder LexSetFin3 :=
  let _ : LinearOrder (Set (Fin 3)) :=
    setLexLinearOrder (Finite.wellFounded_of_trans_of_irrefl (α := Fin 3) (· < ·))
  LinearOrder.lift' LexSetFin3.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg LexSetFin3.mk h

/-- Face-monotone graded lexicographic simplex order on `Finset (Fin 3)` induced by cardinality and
`setLexLinearOrder`, satisfying `{0, 1} < {0, 2} < {1, 2}`. -/
@[instance_reducible]
def triangleGradedLexOrder : LinearOrder (Finset (Fin 3)) :=
  LinearOrder.lift'
    (fun s : Finset (Fin 3) ↦ toLex (s.card, LexSetFin3.mk (↑s : Set (Fin 3))))
    fun _ _ h ↦ Finset.coe_injective (congrArg LexSetFin3.val (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

/-- Under `triangleGradedLexOrder`, `triangleTreeT2` is the unique order-minimal spanning tree of
`triangleComplexF3` while `triangleTreeT1` is not order-minimal. -/
theorem triangleGradedLexOrder_orderMinimal (k : Type v) [Ring k] [IsDomain k] :
    IsSimplicialWellOrder (Fin 3) triangleGradedLexOrder ∧
      IsOrderMinimalSpanningTree triangleGradedLexOrder triangleComplexF3 k triangleTreeT2 ∧
      ¬ IsOrderMinimalSpanningTree triangleGradedLexOrder triangleComplexF3 k triangleTreeT1 := by
  let _ : LinearOrder (Finset (Fin 3)) := triangleGradedLexOrder
  have hmono : IsFaceMonotoneOrder (Fin 3) triangleGradedLexOrder := fun {σ τ} hστ ↦ by
    change toLex (σ.card, LexSetFin3.mk ↑σ) ≤ toLex (τ.card, LexSetFin3.mk ↑τ)
    by_cases heq : σ = τ
    · subst heq; exact le_rfl
    · exact le_of_lt (Prod.Lex.left _ _
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, heq⟩)))
  have hwf : IsSimplicialWellOrder (Fin 3) triangleGradedLexOrder :=
    isSimplicialWellOrder_of_finite triangleGradedLexOrder hmono
  have h01_02 : @LT.lt (Finset (Fin 3)) triangleGradedLexOrder.toLT {0, 1} {0, 2} := by
    change toLex (({0, 1} : Finset (Fin 3)).card, LexSetFin3.mk ↑({0, 1} : Finset (Fin 3))) <
      toLex (({0, 2} : Finset (Fin 3)).card, LexSetFin3.mk ↑({0, 2} : Finset (Fin 3)))
    refine Prod.Lex.lt_iff.mpr (Or.inr ⟨by decide, ?_⟩)
    change SetLexLT (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ↑({0, 2} : Finset (Fin 3))
    simpa using finThree_lex_chain.1
  have h02_12 : @LT.lt (Finset (Fin 3)) triangleGradedLexOrder.toLT {0, 2} {1, 2} := by
    change toLex (({0, 2} : Finset (Fin 3)).card, LexSetFin3.mk ↑({0, 2} : Finset (Fin 3))) <
      toLex (({1, 2} : Finset (Fin 3)).card, LexSetFin3.mk ↑({1, 2} : Finset (Fin 3)))
    refine Prod.Lex.lt_iff.mpr (Or.inr ⟨by decide, ?_⟩)
    change SetLexLT (↑({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ↑({1, 2} : Finset (Fin 3))
    simpa using finThree_lex_chain.2
  exact ⟨hwf, isOrderMinimalSpanningTree_triangleTreeT2 triangleGradedLexOrder h01_02 h02_12 k,
    not_isOrderMinimalSpanningTree_triangleTreeT1 triangleGradedLexOrder h01_02 h02_12 k⟩

end TriangleExample

end Papers.arxiv_2312_00235
