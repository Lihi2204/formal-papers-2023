module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Stability.OrdinalMorleyRank
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.QuantifierElimination
public import Papers.arxiv_2309_00991.StabilityRanks
public import Papers.arxiv_2309_00991.OmegaStability

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Language Bridges and Graph Steiner Invariants (`arXiv:2309.00991v1`, §3.2)

Shared `Language.graph` $\leftrightarrow$ `distLang` ordinal Morley rank and saturation bridges,
connected-component / convex-Steiner invariants (`nonConnComponentCount`, `connSteinerRank`,
`exactTupleRank`), finite distance-specification invariance (`finDistSpec`,
`sameTupleTypeOver_of_eq_invariants`), and lower-bound formulas for avoided-branch spheres
(`avoidBranchSphereFormula`, `ordMorleyRankGeIn_avoidBranchSphere_T_infty`) in models of
$\mathcal{T}_\infty$.

## Main declarations

* `nonConnComponentCount`, `connSteinerRank`, `exactTupleRank`
* `finDistSpec`, `realize_finDistSpec_iff`, `sameTupleTypeOver_of_eq_invariants`
* `avoidBranchSphereFormula`, `realize_avoidBranchSphereFormula_iff`,
  `ordMorleyRankGeIn_avoidBranchSphere_T_infty`
* `ordMorleyRankGeIn_graph_iff_dist`, `hasOrdMorleyRankIn_graph_iff_dist`,
  `dividesOver_graph_to_distLang`, `typeOrdMorleyRankGeIn_graph_iff_dist`,
  `isTypeSaturated_graph_iff_distLang`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.2 (`L846–933`).

## Formalization notes

* See `Papers/arxiv_2309_00991/MorleyRank.lean` and `Papers/arxiv_2309_00991/README.md`
  (`## Formalization Notes`) for the Lemma 3.12 / Theorem 3.13 connectedness analysis.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal Ordinal

/-! ## Section 1: Language Bridges and Graph Steiner Invariants -/

private noncomputable def definableSetGraphEquivDist {V : Type*} (G : SimpleGraph V)
    (α : Type*) :
    @Language.DefinableSet Language.graph V G.structure Set.univ α ≃o
      @Language.DefinableSet distLang V (distStructure G) Set.univ α where
  toFun s := ⟨s.1, (definable_graph_iff_definable_distLang G Set.univ s.1).mp s.2⟩
  invFun s := ⟨s.1, (definable_graph_iff_definable_distLang G Set.univ s.1).mpr s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Equivalence of `Formula.OrdMorleyRankGeIn` between `Language.graph` and `distLang`
for formulas with identical realizations over `G`. -/
theorem ordMorleyRankGeIn_graph_iff_dist {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd) {α : Type*}
    {φ : Language.graph[[V]].Formula α} {ψ : distLang[[V]].Formula α}
    (hiff : ∀ a : α → V, (let _ := Sg; φ.Realize a) ↔ (let _ := Sd; ψ.Realize a))
    (γ : Ordinal.{0}) :
    (let _ := Sg; φ.OrdMorleyRankGeIn V γ) ↔ (let _ := Sd; ψ.OrdMorleyRankGeIn V γ) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [Formula.ordMorleyRankGeIn_iff, Formula.ordMorleyRankGeIn_iff]
  have heq : definableSetGraphEquivDist G α (φ.toDefinableSet V) = ψ.toDefinableSet V := by
    refine SetLike.ext fun a ↦ ?_
    exact hiff a
  rw [← heq]
  exact (OrderIso.ordMorleyRankGe_iff (definableSetGraphEquivDist G α)).symm

/-- Equivalence of `Formula.HasOrdMorleyRankIn` between `Language.graph` and `distLang`
for formulas with identical realizations over `G`. -/
theorem hasOrdMorleyRankIn_graph_iff_dist {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd) {α : Type*}
    {φ : Language.graph[[V]].Formula α} {ψ : distLang[[V]].Formula α}
    (hiff : ∀ a : α → V, (let _ := Sg; φ.Realize a) ↔ (let _ := Sd; ψ.Realize a))
    (γ : Ordinal.{0}) :
    (let _ := Sg; φ.HasOrdMorleyRankIn V γ) ↔ (let _ := Sd; ψ.HasOrdMorleyRankIn V γ) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  exact and_congr (ordMorleyRankGeIn_graph_iff_dist G rfl rfl hiff γ)
    (not_congr (ordMorleyRankGeIn_graph_iff_dist G rfl rfl hiff (γ + 1)))

private noncomputable def distToGraphWithConst {V : Type*} (A : Set V) {α : Type*}
    (ψ : distLang[[A]].Formula α) : Language.graph[[A]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (distToGraphFormula (BoundedFormula.constantsVarsEquiv ψ))

private lemma realize_distToGraphWithConst {V : Type*} (G : SimpleGraph V) (A : Set V)
    {α : Type*} (ψ : distLang[[A]].Formula α) (w : α → V) :
    @Formula.Realize Language.graph[[A]] V
      (@withConstantsStructure Language.graph V G.structure A _) α
      (distToGraphWithConst A ψ) w ↔
      @Formula.Realize distLang[[A]] V
        (@withConstantsStructure distLang V (distStructure G) A _) α ψ w := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have h1 : (distToGraphWithConst A ψ).Realize w ↔
      Formula.Realize (distToGraphFormula (BoundedFormula.constantsVarsEquiv ψ))
        (Sum.elim (Subtype.val : ↥A → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [distToGraphWithConst]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize]
    exact Eq.to_iff (congrArg (Formula.Realize _) (by ext (a | i) <;> rfl))
  have h2 : ψ.Realize w ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim (Subtype.val : ↥A → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    rfl
  exact h1.trans ((realize_distToGraphFormula G _ _).trans h2.symm)

private noncomputable def graphToDistWithConst {V : Type*} (A : Set V) {α : Type*}
    (φ : Language.graph[[A]].Formula α) : distLang[[A]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (graphToDistLHom.onFormula (BoundedFormula.constantsVarsEquiv φ))

private lemma realize_graphToDistWithConst {V : Type*} (G : SimpleGraph V) (A : Set V)
    {α : Type*} (φ : Language.graph[[A]].Formula α) (w : α → V) :
    @Formula.Realize distLang[[A]] V
      (@withConstantsStructure distLang V (distStructure G) A _) α
      (graphToDistWithConst A φ) w ↔
      @Formula.Realize Language.graph[[A]] V
        (@withConstantsStructure Language.graph V G.structure A _) α φ w := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have h1 : (graphToDistWithConst A φ).Realize w ↔
      Formula.Realize (graphToDistLHom.onFormula (BoundedFormula.constantsVarsEquiv φ))
        (Sum.elim (Subtype.val : ↥A → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [graphToDistWithConst]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize]
    exact Eq.to_iff (congrArg (Formula.Realize _) (by ext (a | i) <;> rfl))
  have h2 : φ.Realize w ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
        (Sum.elim (Subtype.val : ↥A → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    rfl
  exact h1.trans ((realize_onFormula_graphToDistLHom G _ _).trans h2.symm)

/-- Equivalence of `SameTupleTypeOver` between `Language.graph` and `distLang` over `G`. -/
theorem sameTupleTypeOver_graph_iff_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd)
    (A : Set V) {β : Type*} (b₁ b₂ : β → V) :
    (let _ := Sg; Language.graph.SameTupleTypeOver A b₁ b₂) ↔
      (let _ := Sd; distLang.SameTupleTypeOver A b₁ b₂) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [sameTupleTypeOver_iff, sameTupleTypeOver_iff]
  exact ⟨fun h ψ ↦ (realize_distToGraphWithConst G A ψ b₁).symm.trans
    ((h (distToGraphWithConst A ψ)).trans (realize_distToGraphWithConst G A ψ b₂)),
    fun h φ ↦ (realize_graphToDistWithConst G A φ b₁).symm.trans
      ((h (graphToDistWithConst A φ)).trans (realize_graphToDistWithConst G A φ b₂))⟩

/-- Preservation of `Formula.DividesOver` from `Language.graph` to `distLang` along
`graphToDistLHom`. -/
theorem dividesOver_graph_to_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd)
    {α β : Type*} {φ : Language.graph.Formula (α ⊕ β)} {A : Set V} {b : β → V}
    (hdiv : let _ := Sg; φ.DividesOver V A b) :
    let _ := Sd; (graphToDistLHom.onFormula φ).DividesOver V A b := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rcases Formula.dividesOver_iff.mp hdiv with ⟨k, hk2, seq, htp, hinc⟩
  refine Formula.dividesOver_iff.mpr ⟨k, hk2, seq,
    fun i ↦ (sameTupleTypeOver_graph_iff_distLang G rfl rfl A (seq i) b).mp (htp i), ?_⟩
  rw [Formula.isKInconsistentIn_iff] at hinc ⊢
  intro J hJ ⟨a, ha⟩
  exact hinc J hJ ⟨a, fun i hi ↦ (realize_onFormula_graphToDistLHom G φ _).mp (ha i hi)⟩

/-- Equivalence of complete-type `OrdMorleyRankGeIn` between `Language.graph` and `distLang`
over `G`. -/
theorem typeOrdMorleyRankGeIn_graph_iff_dist {V : Type*} (G : SimpleGraph V)
    [Nonempty V] {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd)
    {α : Type*} (A : Set V) (b : α → V) (γ : Ordinal.{0}) :
    (let _ := Sg; ((Language.graph[[A]].completeTheory V).typeOf b).OrdMorleyRankGeIn V A γ) ↔
      (let _ := Sd; ((distLang[[A]].completeTheory V).typeOf b).OrdMorleyRankGeIn V A γ) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula,
    Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula]
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · rw [Theory.CompleteType.formula_mem_typeOf] at hψ
    have hreal : ∀ w : α → V, (distToGraphWithConst A ψ).toAmbient.Realize w ↔
        ψ.toAmbient.Realize w := fun w ↦ by
      rw [Formula.realize_toAmbient, Formula.realize_toAmbient]
      exact realize_distToGraphWithConst G A ψ w
    have hmem : Formula.equivSentence (distToGraphWithConst A ψ) ∈
        (Language.graph[[A]].completeTheory V).typeOf b := by
      rw [Theory.CompleteType.formula_mem_typeOf]
      exact (realize_distToGraphWithConst G A ψ b).mpr hψ
    exact (ordMorleyRankGeIn_graph_iff_dist G rfl rfl hreal γ).mp (h _ hmem)
  · rw [Theory.CompleteType.formula_mem_typeOf] at hφ
    have hreal : ∀ w : α → V, φ.toAmbient.Realize w ↔
        (graphToDistWithConst A φ).toAmbient.Realize w := fun w ↦ by
      rw [Formula.realize_toAmbient, Formula.realize_toAmbient]
      exact (realize_graphToDistWithConst G A φ w).symm
    have hmem : Formula.equivSentence (graphToDistWithConst A φ) ∈
        (distLang[[A]].completeTheory V).typeOf b := by
      rw [Theory.CompleteType.formula_mem_typeOf]
      exact (realize_graphToDistWithConst G A φ b).mpr hφ
    exact (ordMorleyRankGeIn_graph_iff_dist G rfl rfl hreal γ).mpr (h _ hmem)

/-- Equivalence of $\kappa$-type-saturation between `Language.graph` and `distLang` over `G`. -/
theorem isTypeSaturated_graph_iff_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd) (κ : Cardinal.{_}) :
    (let _ := Sg; Language.graph.IsTypeSaturated V κ) ↔
      (let _ := Sd; distLang.IsTypeSaturated V κ) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [isTypeSaturated_iff, isTypeSaturated_iff]
  classical
  refine ⟨fun hsat A hA Φ hfin ↦ ?_, fun hsat A hA Φ hfin ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hsat A hA (distToGraphWithConst A '' Φ) fun Δ hΔ ↦ by
      let Δ₀ : Finset (distLang[[A]].Formula Unit) :=
        Δ.attach.image fun χ ↦ Classical.choose (hΔ χ.2)
      obtain ⟨d, hd⟩ := hfin Δ₀ fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨χ, -, rfl⟩
        exact (Classical.choose_spec (hΔ χ.2)).1
      refine ⟨d, fun χ hχ ↦ ?_⟩
      rw [← (Classical.choose_spec (hΔ hχ)).2, realize_distToGraphWithConst]
      exact hd _ (Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩)
    exact ⟨c, fun ψ hψ ↦ (realize_distToGraphWithConst G A ψ _).mp (hc _ ⟨ψ, hψ, rfl⟩)⟩
  · obtain ⟨c, hc⟩ := hsat A hA (graphToDistWithConst A '' Φ) fun Δ hΔ ↦ by
      let Δ₀ : Finset (Language.graph[[A]].Formula Unit) :=
        Δ.attach.image fun χ ↦ Classical.choose (hΔ χ.2)
      obtain ⟨d, hd⟩ := hfin Δ₀ fun φ hφ ↦ by
        rcases Finset.mem_image.mp hφ with ⟨χ, -, rfl⟩
        exact (Classical.choose_spec (hΔ χ.2)).1
      refine ⟨d, fun χ hχ ↦ ?_⟩
      rw [← (Classical.choose_spec (hΔ hχ)).2, realize_graphToDistWithConst]
      exact hd _ (Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩)
    exact ⟨c, fun φ hφ ↦ (realize_graphToDistWithConst G A φ _).mp (hc _ ⟨φ, hφ, rfl⟩)⟩

/-- Number of connected components of `G` that meet `Set.range b` and are disjoint from
`connClosure G A`. -/
noncomputable def nonConnComponentCount {V : Type*} (G : SimpleGraph V) (A : Set V)
    {n : ℕ} (b : Fin n → V) : ℕ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
    fun i ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤).card

/-- Unfolding lemma for `nonConnComponentCount`. -/
theorem nonConnComponentCount_def {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) :
    nonConnComponentCount G A b =
      let _ := Classical.propDecidable
      ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
        fun i ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤).card := by
  rfl

/-- Steiner-tree rank $k_A(\bar{b}) = |\mathrm{conv}(A \cup (\mathrm{range}(\bar{b}) \cap
\mathrm{conn}(A))) \setminus \mathrm{conv}(A)|$. -/
noncomputable def connSteinerRank {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) : ℕ :=
  (convClosure G (A ∪ (Set.range b ∩ connClosure G A)) \ convClosure G A).ncard

/-- Unfolding lemma for `connSteinerRank`. -/
theorem connSteinerRank_def {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) :
    connSteinerRank G A b =
      (convClosure G (A ∪ (Set.range b ∩ connClosure G A)) \ convClosure G A).ncard := by
  rfl

/-- Exact SU-rank and Morley rank $\omega \cdot m + k_A(\bar{b})$ of a tuple `b : Fin n → V`
over a finite set `A` in saturated models of $\mathcal{T}_\infty$. -/
noncomputable def exactTupleRank {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) : Ordinal.{0} :=
  ω * (nonConnComponentCount G A b : Ordinal.{0}) + (connSteinerRank G A b : Ordinal.{0})

/-- Unfolding lemma for `exactTupleRank`. -/
theorem exactTupleRank_def {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ} (b : Fin n → V) :
    exactTupleRank G A b =
      ω * (nonConnComponentCount G A b : Ordinal.{0}) +
        (connSteinerRank G A b : Ordinal.{0}) := by
  rfl

@[simp]
theorem nonConnComponentCount_zero {V : Type*} (G : SimpleGraph V) (A : Set V)
    (b : Fin 0 → V) : nonConnComponentCount G A b = 0 := by
  simp [nonConnComponentCount]

@[simp]
theorem connSteinerRank_zero {V : Type*} (G : SimpleGraph V) (A : Set V) (b : Fin 0 → V) :
    connSteinerRank G A b = 0 := by
  simp [connSteinerRank]

@[simp]
theorem exactTupleRank_zero {V : Type*} (G : SimpleGraph V) (A : Set V) (b : Fin 0 → V) :
    exactTupleRank G A b = 0 := by
  simp [exactTupleRank]

/-! ## Section 1b: Convex Closure, Distance Specifications, and Steiner Invariants -/

/-- Splitting cardinality of `Z \ X` across `X ⊆ Y ⊆ Z` for finite `Z`. -/
theorem ncard_sdiff_split {α : Type*} {X Y Z : Set α} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (hZ : Z.Finite) : (Z \ X).ncard = (Y \ X).ncard + (Z \ Y).ncard := by
  have hunion : Z \ X = (Y \ X) ∪ (Z \ Y) := by
    ext x; constructor
    · rintro ⟨hxZ, hxX⟩; by_cases hxY : x ∈ Y
      · exact Or.inl ⟨hxY, hxX⟩
      · exact Or.inr ⟨hxZ, hxY⟩
    · rintro (⟨hxY, hxX⟩ | ⟨hxZ, hxY⟩)
      · exact ⟨hYZ hxY, hxX⟩
      · exact ⟨hxZ, fun hxX ↦ hxY (hXY hxX)⟩
  have hdisj : Disjoint (Y \ X) (Z \ Y) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  rw [hunion, Set.ncard_union_eq hdisj (hZ.subset (Set.sdiff_subset.trans hYZ))
    (hZ.subset Set.sdiff_subset)]

/-- Convex closure after inserting a vertex at infinite distance from `A`. -/
theorem convClosure_insert_of_edist_eq_top {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} {v : V} (hv : ∀ a ∈ A, G.edist v a = ⊤) :
    convClosure G (insert v A) = insert v (convClosure G A) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨a₁, ha₁, a₂, ha₂, hxp⟩ := mem_convClosure_iff.mp hx
    rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
    · rw [pathSet_self hG, Set.mem_singleton_iff] at hxp
      exact hxp ▸ Set.mem_insert _ _
    · exact False.elim (lt_irrefl (⊤ : ℕ∞) (hv a₂ ha₂ ▸ edist_lt_top_of_mem_pathSet hxp))
    · rw [pathSet_comm] at hxp
      exact False.elim (lt_irrefl (⊤ : ℕ∞) (hv a₁ ha₁ ▸ edist_lt_top_of_mem_pathSet hxp))
    · exact Set.mem_insert_of_mem v (mem_convClosure_iff.mpr ⟨a₁, ha₁, a₂, ha₂, hxp⟩)
  · rintro x (rfl | hx)
    · exact subset_convClosure G _ (Set.mem_insert x A)
    · exact convClosure_mono (Set.subset_insert v A) hx

/-- Convex closure after inserting a vertex at finite distance to `convClosure G A`. -/
theorem convClosure_insert_of_edistToSet_lt_top {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} {v c : V} (hc : c ∈ convClosure G A)
    (hmin : G.edistToSet v (convClosure G A) = G.edist v c)
    (hlt : G.edistToSet v (convClosure G A) < ⊤) :
    convClosure G (insert v A) = convClosure G A ∪ pathSet G c v ∧
      convClosure G A ∩ pathSet G c v = {c} := by
  have hv_c : G.edist v c < ⊤ := hmin ▸ hlt
  have hinter : convClosure G A ∩ pathSet G c v = {c} := by
    rw [Set.inter_comm, pathSet_comm]
    exact pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hmin hlt
  refine ⟨Subset.antisymm ?_ ?_, hinter⟩
  · have hcov : insert v A ⊆ convClosure G A ∪ pathSet G c v := by
      rintro x (rfl | hx)
      · exact Or.inr (right_mem_pathSet_of_edist_lt_top (by rwa [SimpleGraph.edist_comm]))
      · exact Or.inl (subset_convClosure G A hx)
    refine (convClosure_mono hcov).trans fun x hx ↦ ?_
    obtain ⟨u₁, hu₁, u₂, hu₂, hxp⟩ := mem_convClosure_iff.mp hx
    have step : ∀ {p q : V}, p ∈ convClosure G A → q ∈ pathSet G c v →
        G.edist p q < ⊤ → pathSet G p q ⊆ convClosure G A ∪ pathSet G c v := by
      intro p q hp hq hpq
      have hcv : G.edist c v < ⊤ := by rwa [SimpleGraph.edist_comm]
      have hcq : G.edist c q < ⊤ :=
        lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hq).1.symm ▸ hcv)
      have hpc : G.edist p c < ⊤ := lt_of_le_of_lt G.edist_triangle
        (ENat.add_lt_top.mpr ⟨hpq, by rwa [SimpleGraph.edist_comm]⟩)
      have hsub1 : pathSet G p c ⊆ convClosure G A := fun y hy ↦
        convClosure_idem hG A ▸ mem_convClosure_iff.mpr ⟨p, hp, c, hc, hy⟩
      have hsub2 : pathSet G c q ⊆ pathSet G c v := fun y hy ↦
        convClosure_pathSet hG c v ▸ mem_convClosure_iff.mpr
          ⟨c, left_mem_pathSet_of_edist_lt_top hcv, q, hq, hy⟩
      rw [(edist_eq_add_and_pathSet_eq_union_of_inter_subset hG hpc hcq
        fun y ⟨hy1, hy2⟩ ↦ hinter.subset ⟨hsub1 hy1, hsub2 hy2⟩).2.1]
      exact Set.union_subset (hsub1.trans Set.subset_union_left)
        (hsub2.trans Set.subset_union_right)
    rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂
    · exact Or.inl (convClosure_idem hG A ▸ mem_convClosure_iff.mpr ⟨u₁, hu₁, u₂, hu₂, hxp⟩)
    · exact step hu₁ hu₂ (edist_lt_top_of_mem_pathSet hxp) hxp
    · rw [pathSet_comm] at hxp
      exact step hu₂ hu₁ (edist_lt_top_of_mem_pathSet hxp) hxp
    · exact Or.inr (convClosure_pathSet hG c v ▸ mem_convClosure_iff.mpr ⟨u₁, hu₁, u₂, hu₂, hxp⟩)
  · rintro x (hx | hx)
    · exact convClosure_mono (Set.subset_insert v A) hx
    · exact convClosure_idem hG (insert v A) ▸ mem_convClosure_iff.mpr
        ⟨c, convClosure_mono (Set.subset_insert v A) hc,
          v, subset_convClosure G _ (Set.mem_insert v A), hx⟩

/-- Exact vertex growth of `convClosure G (insert v A) \ convClosure G A`. -/
theorem ncard_convClosure_insert_sdiff {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (A : Set V) {v : V} (hlt : G.edistToSet v (convClosure G A) < ⊤) :
    (convClosure G (insert v A) \ convClosure G A).ncard =
      (G.edistToSet v (convClosure G A)).toNat := by
  obtain ⟨c, ⟨hc, hmin⟩, _⟩ :=
    existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG A) hlt
  obtain ⟨hconv, hinter⟩ := convClosure_insert_of_edistToSet_lt_top hG hc hmin hlt
  have hsdiff : convClosure G (insert v A) \ convClosure G A = pathSet G c v \ {c} := by
    rw [hconv, Set.union_sdiff_left, ← hinter]
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hcv_lt : G.edist c v < ⊤ := by rwa [SimpleGraph.edist_comm, ← hmin]
  have hadd1 := Set.ncard_sdiff_singleton_add_one
    (left_mem_pathSet_of_edist_lt_top hcv_lt) (finite_pathSet hG c v)
  rw [ncard_pathSet_eq_dist_add_one hG hcv_lt] at hadd1
  have hdist_eq : G.dist c v = (G.edistToSet v (convClosure G A)).toNat := by
    obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top hcv_lt.ne
    have hcoe : G.edist c v = (G.dist c v : ℕ∞) := w.reachable.coe_dist_eq_edist.symm
    rw [hmin, SimpleGraph.edist_comm, hcoe]; rfl
  rw [hsdiff]; omega

/-- Intersection of `convClosure G (A ∪ S)` with `connClosure G A`. -/
theorem convClosure_inter_connClosure {V : Type*} {G : SimpleGraph V} (A S : Set V) :
    convClosure G (A ∪ S) ∩ connClosure G A =
      convClosure G (A ∪ (S ∩ connClosure G A)) := by
  classical
  refine Subset.antisymm ?_ ?_
  · rintro v ⟨hv_conv, hv_conn⟩
    obtain ⟨a, ha, hva⟩ := mem_connClosure_iff.mp hv_conn
    obtain ⟨x₁, hx₁, x₂, hx₂, hvp⟩ := mem_convClosure_iff.mp hv_conv
    obtain ⟨p, _, hvp'⟩ := mem_pathSet_iff.mp hvp
    have hx₁v : G.edist x₁ v < ⊤ :=
      lt_of_le_of_lt (p.takeUntil v hvp').edist_le (ENat.natCast_lt_top _)
    have hvx₂ : G.edist v x₂ < ⊤ :=
      lt_of_le_of_lt (p.dropUntil v hvp').edist_le (ENat.natCast_lt_top _)
    have hmem : ∀ {x}, x ∈ A ∪ S → G.edist x v < ⊤ → x ∈ A ∪ (S ∩ connClosure G A) := by
      rintro x (hxA | hxS) hxv
      · exact Or.inl hxA
      · exact Or.inr ⟨hxS, mem_connClosure_iff.mpr
          ⟨a, ha, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hxv, hva⟩)⟩⟩
    exact mem_convClosure_iff.mpr
      ⟨x₁, hmem hx₁ hx₁v, x₂, hmem hx₂ (by rwa [SimpleGraph.edist_comm]), hvp⟩
  · intro v hv
    refine ⟨convClosure_mono (Set.union_subset_union_right A Set.inter_subset_left) hv, ?_⟩
    obtain ⟨x₁, hx₁, _, _, hvp⟩ := mem_convClosure_iff.mp hv
    obtain ⟨p, _, hvp'⟩ := mem_pathSet_iff.mp hvp
    have hvx₁ : G.edist v x₁ < ⊤ := by
      rw [SimpleGraph.edist_comm]
      exact lt_of_le_of_lt (p.takeUntil v hvp').edist_le (ENat.natCast_lt_top _)
    obtain ⟨a, ha, hx₁a⟩ : ∃ a ∈ A, G.edist x₁ a < ⊤ :=
      hx₁.elim (fun h ↦ ⟨x₁, h, by simp⟩) (fun ⟨_, h⟩ ↦ mem_connClosure_iff.mp h)
    exact mem_connClosure_iff.mpr
      ⟨a, ha, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hvx₁, hx₁a⟩)⟩

/-- Equality of pairwise and base distances implies `SameTupleTypeOver` in models of `T_infty`. -/
theorem sameTupleTypeOver_of_edist_eq {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) (C : Set V) {n : ℕ} {b₀ b₁ : Fin n → V}
    (hbb : ∀ i j, G.edist (b₀ i) (b₀ j) = G.edist (b₁ i) (b₁ j))
    (hbc : ∀ i, ∀ c ∈ C, G.edist (b₀ i) c = G.edist (b₁ i) c) :
    Language.graph.SameTupleTypeOver C b₀ b₁ := by
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [sameTupleTypeOver_iff]; intro ψ
  classical
  let φ' : Language.graph.Formula (↥C ⊕ Fin n) := BoundedFormula.constantsVarsEquiv ψ
  let S : Finset ↥C := φ'.freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
  let e : ↥S ≃ Fin S.card := S.equivFin
  let idx : ↥φ'.freeVarFinset → Fin S.card ⊕ Fin n := fun z ↦ match z with
    | ⟨.inl c, hc⟩ => .inl (e ⟨c, Finset.mem_biUnion.mpr ⟨.inl c, hc, Finset.mem_singleton_self c⟩⟩)
    | ⟨.inr i, _⟩ => .inr i
  let φ₀ : Language.graph.Formula (Fin S.card ⊕ Fin n) := φ'.restrictFreeVar idx
  obtain ⟨θ, hθ_qf, hθ_iff⟩ := exists_isQF_distLang_of_graphBoundedFormula φ₀
  have hreal : ∀ w : Fin n → V, ψ.Realize w ↔
      @BoundedFormula.Realize distLang V (distStructure G) (Fin S.card ⊕ Fin n) 0 θ
        (Sum.elim (fun k ↦ (e.symm k).1.1) w) default := fun w ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    have hres : φ'.Realize (Sum.elim (fun c : ↥C ↦ (Language.graph.con c : V)) w) ↔
        φ₀.Realize (Sum.elim (fun k ↦ (e.symm k).1.1) w) := by
      dsimp only [φ₀, Formula.Realize]
      exact (BoundedFormula.realize_restrictFreeVar (φ := φ') (f := idx)
        (v := Sum.elim (fun k ↦ (e.symm k).1.1) w) (xs := (default : Fin 0 → V))
        (Sum.elim (fun c : ↥C ↦ (Language.graph.con c : V)) w) fun z ↦ by
          rcases z with ⟨c | i, hc⟩
          · dsimp only [idx, Sum.elim_inl]
            exact congrArg (fun x : ↥S ↦ (x.1.1 : V)) (e.symm_apply_apply _)
          · rfl).symm
    exact hres.trans (hθ_iff V G hM _ default)
  rw [hreal b₀, hreal b₁]
  refine realize_qf_distLang_congr_of_edist_eq G G θ hθ_qf ?_
  rintro ((k₁ | i₁) | f₁) ((k₂ | i₂) | f₂)
  · rfl
  · dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [SimpleGraph.edist_comm, @SimpleGraph.edist_comm _ G _ (b₁ i₂)]
    exact hbc i₂ _ (e.symm k₁).1.2
  · exact Fin.elim0 f₂
  · exact hbc i₁ _ (e.symm k₂).1.2
  · exact hbb i₁ i₂
  · exact Fin.elim0 f₂
  · exact Fin.elim0 f₁
  · exact Fin.elim0 f₁
  · exact Fin.elim0 f₁

/-- Finite distance specification formula of `b : Fin n → V` over finite `A`. -/
noncomputable def finDistSpec {V : Type*} (G : SimpleGraph V) (A : Set V)
    (hA : A.Finite) {n : ℕ} (b : Fin n → V) : Language.graph[[A]].Formula (Fin n) :=
  let _ := Classical.propDecidable
  (Formula.iInf fun p : Fin n × Fin n ↦
    if G.edist (b p.1) (b p.2) < ⊤ then
      (Language.graph.lhomWithConstants A).onFormula
        (graphDistFormula (G.dist (b p.1) (b p.2)) p.1 p.2)
    else ⊤) ⊓
  (Formula.iInf fun p : Fin n × hA.toFinset ↦
    if G.edist (b p.1) p.2.1 < ⊤ then
      BoundedFormula.constantsVarsEquiv.symm
        (graphDistFormula (G.dist (b p.1) p.2.1)
          (.inl ⟨p.2.1, hA.mem_toFinset.mp p.2.2⟩) (.inr p.1))
    else ⊤)

/-- Realization characterization of `finDistSpec`. -/
theorem realize_finDistSpec_iff {V : Type*} (G : SimpleGraph V) (A : Set V)
    (hA : A.Finite) {n : ℕ} (b b' : Fin n → V) :
    @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure A _) _
        (finDistSpec G A hA b) b' ↔
      (∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j)) ∧
      (∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a) := by
  let _ : Language.graph.Structure V := G.structure
  let _ := Classical.propDecidable
  simp only [finDistSpec, Formula.realize_inf, Formula.realize_iInf]
  have hed_coe : ∀ {u v : V}, G.edist u v < ⊤ → G.edist u v = (G.dist u v : ℕ∞) := fun h ↦
    (exists_walk_of_edist_ne_top h.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm
  refine and_congr ⟨fun h i j hij ↦ ?_, fun h ⟨i, j⟩ ↦ ?_⟩
    ⟨fun h i a ha hia ↦ ?_, fun h ⟨i, ⟨a, ha⟩⟩ ↦ ?_⟩
  · have hp := h (i, j)
    simp only [hij, ↓reduceIte, LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq] at hp
    exact hp.trans (hed_coe hij).symm
  · split_ifs with hij
    · rw [LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq]
      exact (h i j hij).trans (hed_coe hij)
    · simp
  · have hp := h (i, ⟨a, hA.mem_toFinset.mpr ha⟩)
    simp only [hia, ↓reduceIte] at hp
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      _root_.Equiv.apply_symm_apply, ← Formula.Realize, realize_graphDistFormula_iff_edist_eq,
      SimpleGraph.edist_comm] at hp
    exact hp.trans (hed_coe hia).symm
  · split_ifs with hia
    · rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
        _root_.Equiv.apply_symm_apply, ← Formula.Realize, realize_graphDistFormula_iff_edist_eq,
        SimpleGraph.edist_comm]
      exact (h i a (hA.mem_toFinset.mp ha) hia).trans (hed_coe hia)
    · simp

/-- Monotonicity of `nonConnComponentCount` along extensions preserving finite distances. -/
theorem nonConnComponentCount_le_of_finDist {V : Type*} (G : SimpleGraph V)
    {A C : Set V} (hAC : A ⊆ C) {n : ℕ} {b b' : Fin n → V}
    (h1 : ∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j))
    (h2 : ∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a) :
    nonConnComponentCount G C b' ≤ nonConnComponentCount G A b ∧
      (nonConnComponentCount G C b' = nonConnComponentCount G A b →
        (∀ i, b' i ∉ connClosure G C ↔ b i ∉ connClosure G A) ∧
        (∀ i j, b i ∉ connClosure G A → b j ∉ connClosure G A →
          (G.edist (b' i) (b' j) < ⊤ ↔ G.edist (b i) (b j) < ⊤))) := by
  let _ := Classical.propDecidable
  rw [nonConnComponentCount_def, nonConnComponentCount_def]
  let cl (f : Fin n → V) (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j ↦ G.edist (f i) (f j) < ⊤
  let SA : Finset (Fin n) := Finset.univ.filter fun i ↦ b i ∉ connClosure G A
  let SC' : Finset (Fin n) := Finset.univ.filter fun i ↦ b' i ∉ connClosure G C
  have hsub_S : SC' ⊆ SA := fun i hi ↦ by
    simp only [SC', SA, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hmem; obtain ⟨a, ha, hba⟩ := mem_connClosure_iff.mp hmem
    exact hi (mem_connClosure_iff.mpr ⟨a, hAC ha, (h2 i a ha hba).symm ▸ hba⟩)
  let g : Finset (Fin n) → Finset (Fin n) := fun T ↦ T.biUnion (cl b')
  have hg_cl : ∀ i : Fin n, g (cl b i) = cl b' i := fun i ↦ Finset.ext fun k ↦ by
    simp only [g, cl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hij, hjk⟩ ↦ lt_of_le_of_lt G.edist_triangle
      (ENat.add_lt_top.mpr ⟨(h1 i j hij).symm ▸ hij, hjk⟩), fun hik ↦ ⟨i, by simp, hik⟩⟩
  have hsub_img : SC'.image (cl b') ⊆ (SA.image (cl b)).image g := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨cl b i, Finset.mem_image_of_mem _ (hsub_S hi), hg_cl i⟩
  change (SC'.image (cl b')).card ≤ (SA.image (cl b)).card ∧
    ((SC'.image (cl b')).card = (SA.image (cl b)).card → _)
  refine ⟨(Finset.card_le_card hsub_img).trans Finset.card_image_le, fun heq ↦ ?_⟩
  have heq_img : SC'.image (cl b') = (SA.image (cl b)).image g :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [heq]; exact Finset.card_image_le)
  have hinj : Set.InjOn g (SA.image (cl b)) := by
    rw [← Finset.card_image_iff]
    exact le_antisymm Finset.card_image_le (by rw [← heq_img, heq])
  have hSA_eq : ∀ i : Fin n, b' i ∉ connClosure G C ↔ b i ∉ connClosure G A := fun i ↦ by
    refine ⟨fun hni ↦ by simpa [SA] using hsub_S (by simpa [SC'] using hni), fun hni ↦ ?_⟩
    have hmem : cl b' i ∈ SC'.image (cl b') := by
      rw [heq_img, ← hg_cl i]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (by simpa [SA] using hni))
    rcases Finset.mem_image.mp hmem with ⟨i', hi', hii'⟩
    have hi'i : G.edist (b' i') (b' i) < ⊤ := by
      have hself : i ∈ cl b' i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      rw [← hii'] at hself
      exact (Finset.mem_filter.mp hself).2
    intro hmem'; obtain ⟨c, hc, hic⟩ := mem_connClosure_iff.mp hmem'
    exact (Finset.mem_filter.mp hi').2 (mem_connClosure_iff.mpr
      ⟨c, hc, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hi'i, hic⟩)⟩)
  refine ⟨hSA_eq, fun i j hi hj ↦ ⟨fun hij' ↦ ?_, fun hij ↦ (h1 i j hij).symm ▸ hij⟩⟩
  have hcl_eq : cl b' i = cl b' j := Finset.ext fun k ↦ by
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik ↦ lt_of_le_of_lt G.edist_triangle
      (ENat.add_lt_top.mpr ⟨by rwa [SimpleGraph.edist_comm], hik⟩),
      fun hjk ↦ lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hij', hjk⟩)⟩
  have hcl_b : cl b i = cl b j := hinj (Finset.mem_image_of_mem _ (by simpa [SA] using hi))
    (Finset.mem_image_of_mem _ (by simpa [SA] using hj)) (by rw [hg_cl, hg_cl, hcl_eq])
  have hj_mem : j ∈ cl b j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  rw [← hcl_b] at hj_mem
  exact (Finset.mem_filter.mp hj_mem).2

private lemma edist_pair_eq_of_finDist {V : Type*} (G : SimpleGraph V)
    {A : Set V} {n : ℕ} {b b' : Fin n → V}
    (h1 : ∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j))
    (h2 : ∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a) :
    (∀ i, b i ∈ connClosure G A → ∀ a ∈ A, G.edist (b' i) a = G.edist (b i) a) ∧
    (∀ i j, b i ∈ connClosure G A → b j ∈ connClosure G A →
      G.edist (b' i) (b' j) = G.edist (b i) (b j)) := by
  refine ⟨fun i hi a ha ↦ ?_, fun i j hi hj ↦ ?_⟩
  · obtain ⟨a₀, ha₀, hia₀⟩ := mem_connClosure_iff.mp hi
    by_cases hlt : G.edist (b i) a < ⊤
    · exact h2 i a ha hlt
    · have htop : G.edist (b i) a = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
      have htop' : G.edist (b' i) a = ⊤ := by_contra fun hne ↦ by
        have ha₀a : G.edist a₀ a < ⊤ := lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
          ⟨by rw [SimpleGraph.edist_comm, h2 i a₀ ha₀ hia₀]; exact hia₀, lt_top_iff_ne_top.mpr hne⟩)
        exact (lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hia₀, ha₀a⟩)).ne htop
      exact htop'.trans htop.symm
  · obtain ⟨a₁, ha₁, hia₁⟩ := mem_connClosure_iff.mp hi
    obtain ⟨a₂, ha₂, hja₂⟩ := mem_connClosure_iff.mp hj
    by_cases hlt : G.edist (b i) (b j) < ⊤
    · exact h1 i j hlt
    · have htop : G.edist (b i) (b j) = ⊤ := eq_top_iff.mpr (not_lt.mp hlt)
      have htop' : G.edist (b' i) (b' j) = ⊤ := by_contra fun hne ↦ by
        have ha₁a₂ : G.edist a₁ a₂ < ⊤ := lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
          ⟨by rw [SimpleGraph.edist_comm, h2 i a₁ ha₁ hia₁]; exact hia₁,
            lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
              ⟨lt_top_iff_ne_top.mpr hne, by rw [h2 j a₂ ha₂ hja₂]; exact hja₂⟩)⟩)
        exact (lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hia₁,
          lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
            ⟨ha₁a₂, by rw [SimpleGraph.edist_comm]; exact hja₂⟩)⟩)).ne htop
      exact htop'.trans htop.symm

private lemma edistToSet_insert_le_of_finDist {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A C : Set V} (hAC : A ⊆ C) {n : ℕ} {b b' : Fin n → V}
    (h1 : ∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j))
    (h2 : ∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, b j ∈ connClosure G A)
    {i : Fin n} (hi : b i ∈ connClosure G A) :
    G.edistToSet (b' i) (convClosure G (C ∪ b' '' (S : Set (Fin n)))) ≤
      G.edistToSet (b i) (convClosure G (A ∪ b '' (S : Set (Fin n)))) := by
  classical
  obtain ⟨hba, hbb⟩ := edist_pair_eq_of_finDist G h1 h2
  obtain ⟨a₀, ha₀, hia₀⟩ := mem_connClosure_iff.mp hi
  have hlt : G.edistToSet (b i) (convClosure G (A ∪ b '' (S : Set (Fin n)))) < ⊤ :=
    lt_of_le_of_lt (G.edistToSet_le_of_mem (subset_convClosure G _ (Or.inl ha₀))) hia₀
  obtain ⟨z, ⟨hz_conv, hz_min⟩, _⟩ :=
    existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG _) hlt
  obtain ⟨u₁, hu₁, u₂, hu₂, hzp⟩ := mem_convClosure_iff.mp hz_conv
  let liftPt (u : V) : V :=
    if u ∈ A then u
    else if h : ∃ j ∈ S, b j = u then b' (Classical.choose h) else u
  have hpt : ∀ u ∈ A ∪ b '' (S : Set (Fin n)),
      liftPt u ∈ C ∪ b' '' (S : Set (Fin n)) ∧
      G.edist (b' i) (liftPt u) = G.edist (b i) u ∧
      ∀ v ∈ A ∪ b '' (S : Set (Fin n)), G.edist (liftPt u) (liftPt v) = G.edist u v := by
    have hspec : ∀ w ∈ A ∪ b '' (S : Set (Fin n)),
        (w ∈ A ∧ liftPt w = w) ∨ (∃ j ∈ S, b j = w ∧ liftPt w = b' j) := fun w hw ↦ by
      by_cases hwA : w ∈ A
      · exact Or.inl ⟨hwA, by simp [liftPt, hwA]⟩
      · rcases hw with hwA' | ⟨j, hj, rfl⟩
        · exact absurd hwA' hwA
        · have hex : ∃ j' ∈ S, b j' = b j := ⟨j, hj, rfl⟩
          have hs := Classical.choose_spec hex
          exact Or.inr ⟨Classical.choose hex, hs.1, hs.2, by simp [liftPt, hwA, hex]⟩
    intro u hu
    rcases hspec u hu with ⟨huA, hlu⟩ | ⟨j₁, hj₁, hbj₁, hlu⟩
    · refine ⟨by rw [hlu]; exact Or.inl (hAC huA), ?_, fun v hv ↦ ?_⟩
      · rw [hlu]; exact hba i hi u huA
      · rcases hspec v hv with ⟨hvA, hlv⟩ | ⟨j₂, hj₂, hbv, hlv⟩
        · rw [hlu, hlv]
        · rw [hlu, hlv, ← hbv, SimpleGraph.edist_comm, @SimpleGraph.edist_comm _ G u (b j₂)]
          exact hba j₂ (hS j₂ hj₂) u huA
    · refine ⟨Or.inr ⟨j₁, hj₁, hlu.symm⟩, ?_, fun v hv ↦ ?_⟩
      · rw [hlu, ← hbj₁]; exact hbb i j₁ hi (hS j₁ hj₁)
      · rcases hspec v hv with ⟨hvA, hlv⟩ | ⟨j₂, hj₂, hbv, hlv⟩
        · rw [hlu, hlv, ← hbj₁]; exact hba j₁ (hS j₁ hj₁) v hvA
        · rw [hlu, hlv, ← hbj₁, ← hbv]; exact hbb j₁ j₂ (hS j₁ hj₁) (hS j₂ hj₂)
  obtain ⟨hu₁', hbu₁, hu₁₂⟩ := hpt u₁ hu₁
  obtain ⟨hu₂', hbu₂, -⟩ := hpt u₂ hu₂
  have hd_lt : G.edist u₁ u₂ < ⊤ := edist_lt_top_of_mem_pathSet hzp
  have hzu₁ : G.edist z u₁ < ⊤ := by
    rw [SimpleGraph.edist_comm]
    exact lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hzp).1.symm ▸ hd_lt)
  have hzu₂ : G.edist z u₂ < ⊤ :=
    lt_of_le_of_lt le_add_self ((pathSet_split_of_mem hG hzp).1.symm ▸ hd_lt)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hd_lt.ne
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp
    (lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hz_min ▸ hlt, hzu₁⟩)).ne
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp
    (lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hz_min ▸ hlt, hzu₂⟩)).ne
  have hsub_P : pathSet G u₁ u₂ ⊆ convClosure G (A ∪ b '' (S : Set (Fin n))) := fun y hy ↦
    convClosure_idem hG _ ▸ mem_convClosure_iff.mpr
      ⟨u₁, subset_convClosure G _ hu₁, u₂, subset_convClosure G _ hu₂, hy⟩
  have hsub_P' : pathSet G (liftPt u₁) (liftPt u₂) ⊆
      convClosure G (C ∪ b' '' (S : Set (Fin n))) := fun y hy ↦
    convClosure_idem hG _ ▸ mem_convClosure_iff.mpr
      ⟨liftPt u₁, subset_convClosure G _ hu₁', liftPt u₂, subset_convClosure G _ hu₂', hy⟩
  calc G.edistToSet (b' i) (convClosure G (C ∪ b' '' (S : Set (Fin n))))
      ≤ G.edistToSet (b' i) (pathSet G (liftPt u₁) (liftPt u₂)) :=
        G.le_edistToSet_iff.mpr fun y hy ↦ G.edistToSet_le_of_mem (hsub_P' hy)
    _ = ((k₁ + k₂ - d) / 2 : ℕ) := (edistToSet_pathSet_eq_of_edist_pair hG
        ((hu₁₂ u₂ hu₂).trans hd.symm) (hbu₁.trans hk₁.symm) (hbu₂.trans hk₂.symm)).2.2.2.2
    _ = G.edistToSet (b i) (pathSet G u₁ u₂) :=
        (edistToSet_pathSet_eq_of_edist_pair hG hd.symm hk₁.symm hk₂.symm).2.2.2.2.symm
    _ = G.edistToSet (b i) (convClosure G (A ∪ b '' (S : Set (Fin n)))) :=
        (le_antisymm (G.edistToSet_le_of_mem hzp) (hz_min.symm.trans_le
          (G.le_edistToSet_iff.mpr fun y hy ↦ G.edistToSet_le_of_mem (hsub_P hy)))).trans
          hz_min.symm

/-- Steiner-rank monotonicity under extensions preserving finite distances. -/
theorem connSteinerRank_sdiff_le_of_finDist {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A C : Set V} (hA : A.Finite) (hC : C.Finite) (hAC : A ⊆ C)
    {n : ℕ} {b b' : Fin n → V}
    (h1 : ∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j))
    (h2 : ∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a)
    (T₀ : Finset (Fin n)) (hT₀ : ∀ i ∈ T₀, b i ∈ connClosure G A) :
    ∀ T : Finset (Fin n), (∀ i ∈ T, b i ∈ connClosure G A) →
      (convClosure G (C ∪ b' '' ((T₀ ∪ T : Finset (Fin n)) : Set (Fin n))) \
        convClosure G (C ∪ b' '' (T₀ : Set (Fin n)))).ncard ≤
      (convClosure G (A ∪ b '' ((T₀ ∪ T : Finset (Fin n)) : Set (Fin n))) \
        convClosure G (A ∪ b '' (T₀ : Set (Fin n)))).ncard := by
  classical
  intro T hT
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hjT ih =>
    have hj := hT j (Finset.mem_insert_self j T)
    have hT' : ∀ i ∈ T, b i ∈ connClosure G A := fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    let A₀ := A ∪ b '' (T₀ : Set (Fin n))
    let A₁ := A ∪ b '' ((T₀ ∪ T : Finset (Fin n)) : Set (Fin n))
    let A₂ := A ∪ b '' ((T₀ ∪ insert j T : Finset (Fin n)) : Set (Fin n))
    let C₀ := C ∪ b' '' (T₀ : Set (Fin n))
    let C₁ := C ∪ b' '' ((T₀ ∪ T : Finset (Fin n)) : Set (Fin n))
    let C₂ := C ∪ b' '' ((T₀ ∪ insert j T : Finset (Fin n)) : Set (Fin n))
    have hins : ∀ (S : Set V) (f : Fin n → V),
        S ∪ f '' ((T₀ ∪ insert j T : Finset (Fin n)) : Set (Fin n)) =
          insert (f j) (S ∪ f '' ((T₀ ∪ T : Finset (Fin n)) : Set (Fin n))) := fun S f ↦ by
      ext x; simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_union,
        Finset.mem_insert, Set.mem_insert_iff]
      exact ⟨fun h ↦ h.elim (fun hS ↦ Or.inr (Or.inl hS)) fun ⟨k, hk, hkx⟩ ↦
          hk.elim (fun h0 ↦ Or.inr (Or.inr ⟨k, Or.inl h0, hkx⟩)) fun hk' ↦
            hk'.elim (fun hkj ↦ Or.inl (hkj ▸ hkx.symm))
              fun hT ↦ Or.inr (Or.inr ⟨k, Or.inr hT, hkx⟩),
        fun h ↦ h.elim (fun hxj ↦ Or.inr ⟨j, Or.inr (Or.inl rfl), hxj.symm⟩) fun h' ↦
          h'.elim Or.inl fun ⟨k, hk, hkx⟩ ↦ Or.inr ⟨k, hk.elim Or.inl (Or.inr ∘ Or.inr), hkx⟩⟩
    have hsplitA := ncard_sdiff_split
      (convClosure_mono (Set.union_subset_union_right A (Set.image_mono (by simp))))
      (convClosure_mono (Set.union_subset_union_right A (Set.image_mono (by simp))))
      (finite_convClosure hG (hA.union ((Finset.finite_toSet _).image b)))
      (X := convClosure G A₀) (Y := convClosure G A₁) (Z := convClosure G A₂)
    have hsplitC := ncard_sdiff_split
      (convClosure_mono (Set.union_subset_union_right C (Set.image_mono (by simp))))
      (convClosure_mono (Set.union_subset_union_right C (Set.image_mono (by simp))))
      (finite_convClosure hG (hC.union ((Finset.finite_toSet _).image b')))
      (X := convClosure G C₀) (Y := convClosure G C₁) (Z := convClosure G C₂)
    obtain ⟨a₀, ha₀, hja₀⟩ := mem_connClosure_iff.mp hj
    have hltA : G.edistToSet (b j) (convClosure G A₁) < ⊤ :=
      lt_of_le_of_lt (G.edistToSet_le_of_mem (subset_convClosure G _ (Or.inl ha₀))) hja₀
    have hstep := edistToSet_insert_le_of_finDist hG hAC h1 h2 (T₀ ∪ T)
      (fun i hi ↦ (Finset.mem_union.mp hi).elim (hT₀ i) (hT' i)) hj
    have hltC : G.edistToSet (b' j) (convClosure G C₁) < ⊤ := lt_of_le_of_lt hstep hltA
    have hstep_nat : (G.edistToSet (b' j) (convClosure G C₁)).toNat ≤
        (G.edistToSet (b j) (convClosure G A₁)).toNat := by
      refine ENat.toNat_le_of_le_natCast (hstep.trans ?_)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hltA.ne
      rw [← hk]; simp
    change (convClosure G C₂ \ convClosure G C₀).ncard ≤ (convClosure G A₂ \ convClosure G A₀).ncard
    rw [hsplitC, hsplitA, show convClosure G C₂ = convClosure G (insert (b' j) C₁) from
        congrArg _ (hins C b'),
      show convClosure G A₂ = convClosure G (insert (b j) A₁) from congrArg _ (hins A b),
      ncard_convClosure_insert_sdiff hG C₁ hltC, ncard_convClosure_insert_sdiff hG A₁ hltA]
    exact Nat.add_le_add (ih hT') hstep_nat

/-- Equal distance specifications and `(nonConnComponentCount, connSteinerRank)` invariants yield
the same complete type over `C` in models of `T_infty`. -/
theorem sameTupleTypeOver_of_eq_invariants {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {A C : Set V} (hA : A.Finite) (hC : C.Finite) (hAC : A ⊆ C) {n : ℕ} {b b₀ b₁ : Fin n → V}
    (hb₀ : @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure A _) _
      (finDistSpec G A hA b) b₀)
    (hb₁ : @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure A _) _
      (finDistSpec G A hA b) b₁)
    (hm₀ : nonConnComponentCount G C b₀ = nonConnComponentCount G A b)
    (hm₁ : nonConnComponentCount G C b₁ = nonConnComponentCount G A b)
    (hk₀ : connSteinerRank G C b₀ = connSteinerRank G A b)
    (hk₁ : connSteinerRank G C b₁ = connSteinerRank G A b) :
    Language.graph.SameTupleTypeOver C b₀ b₁ := by
  classical
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp (hSg ▸ hM)).1
  obtain ⟨h0_1, h0_2⟩ := (realize_finDistSpec_iff G A hA b b₀).mp hb₀
  obtain ⟨h1_1, h1_2⟩ := (realize_finDistSpec_iff G A hA b b₁).mp hb₁
  obtain ⟨h0_not, h0_inf⟩ := (nonConnComponentCount_le_of_finDist G hAC h0_1 h0_2).2 hm₀
  obtain ⟨h1_not, h1_inf⟩ := (nonConnComponentCount_le_of_finDist G hAC h1_1 h1_2).2 hm₁
  have h0_conn : ∀ i, b₀ i ∈ connClosure G C ↔ b i ∈ connClosure G A :=
    fun i ↦ not_iff_not.mp (h0_not i)
  have h1_conn : ∀ i, b₁ i ∈ connClosure G C ↔ b i ∈ connClosure G A :=
    fun i ↦ not_iff_not.mp (h1_not i)
  obtain ⟨-, h0_bb⟩ := edist_pair_eq_of_finDist G h0_1 h0_2
  obtain ⟨-, h1_bb⟩ := edist_pair_eq_of_finDist G h1_1 h1_2
  have hbb_eq : ∀ i j, G.edist (b₀ i) (b₀ j) = G.edist (b₁ i) (b₁ j) := fun i j ↦ by
    by_cases hi : b i ∈ connClosure G A <;> by_cases hj : b j ∈ connClosure G A
    · exact (h0_bb i j hi hj).trans (h1_bb i j hi hj).symm
    · have htop : ∀ (b' : Fin n → V), (b' i ∈ connClosure G C ↔ b i ∈ connClosure G A) →
          (b' j ∉ connClosure G C ↔ b j ∉ connClosure G A) → G.edist (b' i) (b' j) = ⊤ :=
        fun b' hci hnj ↦ by_contra fun hne ↦ by
          obtain ⟨c, hc, hic⟩ := mem_connClosure_iff.mp (hci.mpr hi)
          exact (hnj.mpr hj) (mem_connClosure_iff.mpr ⟨c, hc, lt_of_le_of_lt G.edist_triangle
            (ENat.add_lt_top.mpr ⟨by rw [SimpleGraph.edist_comm]; exact lt_top_iff_ne_top.mpr hne,
              hic⟩)⟩)
      exact (htop b₀ (h0_conn i) (h0_not j)).trans (htop b₁ (h1_conn i) (h1_not j)).symm
    · have htop : ∀ (b' : Fin n → V), (b' j ∈ connClosure G C ↔ b j ∈ connClosure G A) →
          (b' i ∉ connClosure G C ↔ b i ∉ connClosure G A) → G.edist (b' i) (b' j) = ⊤ :=
        fun b' hcj hni ↦ by_contra fun hne ↦ by
          obtain ⟨c, hc, hjc⟩ := mem_connClosure_iff.mp (hcj.mpr hj)
          exact (hni.mpr hi) (mem_connClosure_iff.mpr
            ⟨c, hc, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
              ⟨lt_top_iff_ne_top.mpr hne, hjc⟩)⟩)
      exact (htop b₀ (h0_conn j) (h0_not i)).trans (htop b₁ (h1_conn j) (h1_not i)).symm
    · by_cases hij : G.edist (b i) (b j) < ⊤
      · exact (h0_1 i j hij).trans (h1_1 i j hij).symm
      · exact (eq_top_iff.mpr (not_lt.mp fun hlt ↦ hij ((h0_inf i j hi hj).mp hlt))).trans
          (eq_top_iff.mpr (not_lt.mp fun hlt ↦ hij ((h1_inf i j hi hj).mp hlt))).symm
  let Ifin : Finset (Fin n) := Finset.univ.filter fun i ↦ b i ∈ connClosure G A
  have hIfin_eq : ∀ (b' : Fin n → V) (S : Set V),
      (∀ i, b' i ∈ connClosure G S ↔ b i ∈ connClosure G A) →
      S ∪ (Set.range b' ∩ connClosure G S) = S ∪ b' '' (Ifin : Set (Fin n)) := fun b' S hiff ↦ by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Finset.mem_coe, Ifin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨⟨i, hi⟩, hx⟩ ↦ Or.inr ⟨i, (hiff i).mp (hi ▸ hx), hi⟩,
      fun h ↦ h.elim Or.inl fun ⟨i, hi, hix⟩ ↦ Or.inr ⟨⟨i, hix⟩, hix ▸ (hiff i).mpr hi⟩⟩
  have hbc_step : ∀ (b' : Fin n → V),
      (∀ i j, G.edist (b i) (b j) < ⊤ → G.edist (b' i) (b' j) = G.edist (b i) (b j)) →
      (∀ i, ∀ a ∈ A, G.edist (b i) a < ⊤ → G.edist (b' i) a = G.edist (b i) a) →
      (∀ i, b' i ∈ connClosure G C ↔ b i ∈ connClosure G A) →
      connSteinerRank G C b' = connSteinerRank G A b →
      ∀ i, b i ∈ connClosure G A → ∀ {z : V}, z ∈ convClosure G A →
        G.edistToSet (b i) (convClosure G A) = G.edist (b i) z →
        G.edistToSet (b i) (convClosure G A) < ⊤ →
        ∀ c ∈ C, G.edist (b' i) c = G.edist (b i) z + G.edist z c := by
    intro b' hb'1 hb'2 hb'conn hb'k i hi z hz_conv hz_min hltA c hc
    have hz_eq_b' : G.edist (b' i) z = G.edist (b i) z := by
      obtain ⟨a₁, ha₁, a₂, ha₂, hzp⟩ := mem_convClosure_iff.mp hz_conv
      have hd_lt : G.edist a₁ a₂ < ⊤ := edist_lt_top_of_mem_pathSet hzp
      have hza₁ : G.edist z a₁ < ⊤ := by
        rw [SimpleGraph.edist_comm]
        exact lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hzp).1.symm ▸ hd_lt)
      have hbi_a₁ : G.edist (b i) a₁ < ⊤ :=
        lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hz_min ▸ hltA, hza₁⟩)
      have hbi_a₂ : G.edist (b i) a₂ < ⊤ :=
        lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hbi_a₁, hd_lt⟩)
      obtain ⟨hb'a, _⟩ := edist_pair_eq_of_finDist G hb'1 hb'2
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hd_lt.ne
      obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hbi_a₁.ne
      obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hbi_a₂.ne
      have hp := edistToSet_pathSet_eq_of_edist_pair hG hd.symm hk₁.symm hk₂.symm
      obtain ⟨e, ⟨he_p, _, _, he_iff⟩, _⟩ := exists_center_in_pathSet_of_bounds hG hd.symm
        hp.2.1 hp.2.2.1 hp.1 hp.2.2.2.1
      have hbi_e := (he_iff (b i)).mp ⟨hk₁.symm, hk₂.symm⟩
      have hb'i_e := (he_iff (b' i)).mp
        ⟨(hb'a i hi a₁ ha₁).trans hk₁.symm, (hb'a i hi a₂ ha₂).trans hk₂.symm⟩
      rw [edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂) he_p
          (hb'i_e.1 ▸ ENat.natCast_lt_top _) hb'i_e.2 z hzp,
        edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂) he_p
          (hbi_e.1 ▸ ENat.natCast_lt_top _) hbi_e.2 z hzp, hb'i_e.1, hbi_e.1]
    have hbi_dist_eq : G.edistToSet (b' i) (convClosure G C) =
        G.edistToSet (b i) (convClosure G A) := by
      have hle_b' := edistToSet_insert_le_of_finDist hG hAC hb'1 hb'2 ∅ (by simp) hi
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hle_b'
      by_contra hne
      have hlt_strict := lt_of_le_of_ne hle_b' hne
      have hltC : G.edistToSet (b' i) (convClosure G C) < ⊤ := lt_trans hlt_strict hltA
      have hnat_strict : (G.edistToSet (b' i) (convClosure G C)).toNat <
          (G.edistToSet (b i) (convClosure G A)).toNat := by
        obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp hltC.ne
        obtain ⟨r₂, hr₂⟩ := ENat.ne_top_iff_exists.mp hltA.ne
        rw [← hr₁, ← hr₂] at hlt_strict ⊢; exact Nat.cast_lt.mp hlt_strict
      have hi_mem : i ∈ Ifin := by simpa [Ifin] using hi
      have hrest := connSteinerRank_sdiff_le_of_finDist hG hA hC hAC hb'1 hb'2 {i}
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hi) (Ifin.erase i)
        (fun j hj ↦ by simpa [Ifin] using Finset.mem_of_mem_erase hj)
      rw [Finset.singleton_union, Finset.insert_erase hi_mem] at hrest
      have hins : ∀ (S : Set V) (f : Fin n → V),
          S ∪ f '' (({i} : Finset (Fin n)) : Set (Fin n)) = insert (f i) S := fun S f ↦ by
        ext x; simp only [Set.mem_union, Set.mem_image, Finset.coe_singleton,
          Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff]; tauto
      have hsplit : ∀ (S : Set V) (hS : S.Finite) (f : Fin n → V),
          (∀ j, f j ∈ connClosure G S ↔ b j ∈ connClosure G A) →
          connSteinerRank G S f = (convClosure G (insert (f i) S) \ convClosure G S).ncard +
            (convClosure G (S ∪ f '' (Ifin : Set (Fin n))) \
              convClosure G (insert (f i) S)).ncard := fun S hS f hf ↦ by
        rw [connSteinerRank_def, hIfin_eq f S hf, ← hins S f]
        exact ncard_sdiff_split (convClosure_mono Set.subset_union_left)
          (convClosure_mono (Set.union_subset_union_right S (Set.image_mono
            (Finset.singleton_subset_set_iff.mpr hi_mem))))
          (finite_convClosure hG (hS.union ((Finset.finite_toSet _).image f)))
      have hsplitA := hsplit A hA b (fun _ ↦ Iff.rfl)
      have hsplitC := hsplit C hC b' hb'conn
      rw [hins A b, hins C b'] at hrest
      rw [ncard_convClosure_insert_sdiff hG C hltC] at hsplitC
      rw [ncard_convClosure_insert_sdiff hG A hltA] at hsplitA
      omega
    have hz_C : z ∈ convClosure G C := convClosure_mono hAC hz_conv
    have hmin_C : G.edistToSet (b' i) (convClosure G C) = G.edist (b' i) z :=
      hbi_dist_eq.trans (hz_min.trans hz_eq_b'.symm)
    have hlt_C : G.edistToSet (b' i) (convClosure G C) < ⊤ := hbi_dist_eq ▸ hltA
    rw [edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG C) hz_C (hmin_C ▸ hlt_C)
      (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hz_C hmin_C hlt_C) c
      (subset_convClosure G C hc), hz_eq_b']
  exact sameTupleTypeOver_of_edist_eq G hSg hM C hbb_eq fun i c hc ↦ by
    by_cases hi : b i ∈ connClosure G A
    · obtain ⟨a₀, ha₀, hia₀⟩ := mem_connClosure_iff.mp hi
      have hltA : G.edistToSet (b i) (convClosure G A) < ⊤ :=
        lt_of_le_of_lt (G.edistToSet_le_of_mem (subset_convClosure G A ha₀)) hia₀
      obtain ⟨z, ⟨hz_conv, hz_min⟩, _⟩ :=
        existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG A) hltA
      exact (hbc_step b₀ h0_1 h0_2 h0_conn hk₀ i hi hz_conv hz_min hltA c hc).trans
        (hbc_step b₁ h1_1 h1_2 h1_conn hk₁ i hi hz_conv hz_min hltA c hc).symm
    · exact (eq_top_iff.mpr (not_lt.mp fun hlt ↦ (h0_not i).mpr hi
        (mem_connClosure_iff.mpr ⟨c, hc, hlt⟩))).trans
        (eq_top_iff.mpr (not_lt.mp fun hlt ↦ (h1_not i).mpr hi
          (mem_connClosure_iff.mpr ⟨c, hc, hlt⟩))).symm

/-! ## Section 2: Sharp Theorem 3.13 ($\mathrm{SU} = \mathrm{RM} = \omega \cdot m + k_A$) -/

/-- Uniqueness of the first neighbor on the path from `c` to `y` in an acyclic graph. -/
theorem first_step_unique_in_pathSet_local {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {c y w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c y) (hw₂ : w₂ ∈ pathSet G c y) : w₁ = w₂ := by
  have hy : G.edist c y < ⊤ := edist_lt_top_of_mem_pathSet hw₁
  obtain ⟨p, _, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
  have hcy : G.edist c y = G.dist c y := p.reachable.coe_dist_eq_edist.symm
  have h1 : 1 ≤ G.dist c y := Nat.cast_le.mp (by
    rw [← hcy, Nat.cast_one, ← edist_eq_one_iff_adj.mpr ha₁]
    exact le_self_add.trans (pathSet_split_of_mem hG hw₁).1.le)
  exact (existsUnique_mem_pathSet_edist hG hcy h1).1.unique
    ⟨hw₁, edist_eq_one_iff_adj.mpr ha₁⟩ ⟨hw₂, edist_eq_one_iff_adj.mpr ha₂⟩

/-- First-order formula cutting out `G.avoidBranchSphere c ℓ C` over finite convex `C`. -/
noncomputable def avoidBranchSphereFormula {V : Type*} (G : SimpleGraph V)
    (C : Set V) (hC : C.Finite) (c : V) (hc : c ∈ C) (ℓ : ℕ) :
    Language.graph[[C]].Formula (Fin 1) :=
  let _ := Classical.propDecidable
  BoundedFormula.constantsVarsEquiv.symm
    (graphDistFormula ℓ (.inl ⟨c, hc⟩) (.inr 0) ⊓
      Formula.iInf fun v : hC.toFinset ↦
        if G.edist c v.1 < ⊤ then
          graphDistFormula (ℓ + G.dist c v.1) (.inl ⟨v.1, hC.mem_toFinset.mp v.2⟩) (.inr 0)
        else ⊤)

/-- Realization characterization of `avoidBranchSphereFormula`. -/
theorem realize_avoidBranchSphereFormula_iff {V : Type*} (G : SimpleGraph V)
    (hG : G.IsAcyclic) {C : Set V} (hC : C.Finite) (hconv : convClosure G C = C)
    {c : V} (hc : c ∈ C) (ℓ : ℕ) (x : Fin 1 → V) :
    @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure C _) _
      (avoidBranchSphereFormula G C hC c hc ℓ) x ↔ x 0 ∈ G.avoidBranchSphere c ℓ C := by
  let _ : Language.graph.Structure V := G.structure
  let _ := Classical.propDecidable
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  dsimp only [avoidBranchSphereFormula]
  rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize]
  simp only [Formula.realize_inf, Formula.realize_iInf, realize_graphDistFormula_iff_edist_eq,
    Sum.elim_inl, Sum.elim_inr]
  have hed_coe : ∀ {u v : V}, G.edist u v < ⊤ → G.edist u v = (G.dist u v : ℕ∞) := fun h ↦
    (exists_walk_of_edist_ne_top h.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm
  refine ⟨fun ⟨hcx, hall⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hxc : G.edist (x 0) c = ℓ := by rwa [SimpleGraph.edist_comm]
    refine (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mp ⟨hxc, ?_⟩
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hvp, hvC⟩ ↦ ?_, fun hvc ↦ ?_⟩
    · have hsplit := (pathSet_split_of_mem hG hvp).1
      have hlt_vc : G.edist v c < ⊤ :=
        lt_of_le_of_lt le_add_self (hsplit.symm ▸ hxc ▸ ENat.natCast_lt_top ℓ)
      have hlt_cv : G.edist c v < ⊤ := by rwa [SimpleGraph.edist_comm]
      have hv_real := hall ⟨v, hC.mem_toFinset.mpr hvC⟩
      dsimp only at hv_real
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_cv h, realize_graphDistFormula_iff_edist_eq,
        Sum.elim_inl, Sum.elim_inr] at hv_real
      change G.edist v (x 0) = ↑(ℓ + G.dist c v) at hv_real
      have hxv_lt : G.edist (x 0) v < ⊤ := by
        rw [SimpleGraph.edist_comm, hv_real]; exact ENat.natCast_lt_top _
      rw [hed_coe hxv_lt, hed_coe hlt_vc, hxc, ← Nat.cast_add, Nat.cast_inj] at hsplit
      have hvx_eq : G.dist (x 0) v = ℓ + G.dist c v := Nat.cast_injective <| by
        rw [← hed_coe hxv_lt, SimpleGraph.edist_comm, hv_real]
      rw [hvx_eq, @SimpleGraph.dist_comm _ G c v] at hsplit
      have hvc0 : G.dist v c = 0 :=
        (Nat.add_eq_zero_iff.mp
          (Nat.add_left_cancel (by
            rw [Nat.add_assoc] at hsplit; exact hsplit.trans (Nat.add_zero ℓ).symm))).1
      exact edist_eq_zero_iff.mp ((hed_coe hlt_vc).trans (by rw [hvc0, Nat.cast_zero]))
    · rw [hvc]
      exact ⟨right_mem_pathSet_of_edist_lt_top (hxc ▸ ENat.natCast_lt_top ℓ), hc⟩
  · obtain ⟨hxc, hinter⟩ := (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mpr hx
    refine ⟨by rwa [SimpleGraph.edist_comm], fun v ↦ ?_⟩
    split_ifs with hlt
    · rw [realize_graphDistFormula_iff_edist_eq, Sum.elim_inl, Sum.elim_inr]
      have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG hconv hc
        (hxc ▸ ENat.natCast_lt_top ℓ) hinter v.1 (hC.mem_toFinset.mp v.2)
      change G.edist (↑v) (x 0) = ↑(ℓ + G.dist c ↑v)
      rw [SimpleGraph.edist_comm, hadd, hxc, hed_coe hlt, ← Nat.cast_add]
    · simp

/-- Inserting a new neighbor of `c ∈ C` preserves convex closure when `convClosure G C = C`. -/
theorem convClosure_insert_neighbor {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : Set V} (hconv : convClosure G C = C) {c w : V} (hc : c ∈ C) (hadj : G.Adj c w)
    (hw : w ∉ C) : convClosure G (insert w C) = insert w C := by
  have hlt : G.edistToSet w (convClosure G C) < ⊤ := by
    rw [hconv]
    exact lt_of_le_of_lt (G.edistToSet_le_of_mem hc)
      ((edist_eq_one_iff_adj.mpr hadj.symm) ▸ ENat.one_lt_top)
  have hmin : G.edistToSet w (convClosure G C) = G.edist w c := by
    rw [hconv]
    refine le_antisymm (G.edistToSet_le_of_mem hc) (G.le_edistToSet_iff.mpr fun v hv ↦ ?_)
    rw [edist_eq_one_iff_adj.mpr hadj.symm]
    by_contra hlt1
    have h0 : G.edist w v = 0 := by
      have : G.edist w v < 1 := not_le.mp hlt1
      cases hed : G.edist w v using ENat.recTopCoe with
      | top => simp [hed] at this
      | coe d =>
        rw [hed] at this
        have hd1 : d < 1 := by exact_mod_cast this
        exact congrArg Nat.cast (by omega : d = 0)
    exact hw (edist_eq_zero_iff.mp h0 ▸ hv)
  have hci := (convClosure_insert_of_edistToSet_lt_top hG (hconv.symm ▸ hc) hmin hlt).1
  rw [hconv] at hci; rw [hci]
  ext x; simp only [Set.mem_union, Set.mem_insert_iff]
  refine ⟨fun h ↦ h.elim Or.inr fun hx ↦ ?_, fun h ↦ h.elim (fun hxw ↦
      Or.inr (by
        rw [hxw]
        exact right_mem_pathSet_of_edist_lt_top
          ((edist_eq_one_iff_adj.mpr hadj).trans_lt ENat.one_lt_top)))
    Or.inl⟩
  have hsp := (pathSet_split_of_mem hG hx).1
  rw [edist_eq_one_iff_adj.mpr hadj] at hsp
  have hcx : G.edist c x < ⊤ := lt_of_le_of_lt le_self_add (hsp.symm ▸ ENat.one_lt_top)
  have hxw : G.edist x w < ⊤ := lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.one_lt_top)
  obtain ⟨dc, hdc⟩ := ENat.ne_top_iff_exists.mp hcx.ne
  obtain ⟨dw, hdw⟩ := ENat.ne_top_iff_exists.mp hxw.ne
  rw [← hdc, ← hdw, ← Nat.cast_add] at hsp
  have hsum : dc + dw = 1 := Nat.cast_injective hsp
  rcases Nat.eq_zero_or_pos dc with hdc0 | hdcpos
  · exact Or.inr (edist_eq_zero_iff.mp (hdc.symm.trans (by rw [hdc0]; rfl)) ▸ hc)
  · have hdw0 : dw = 0 := by omega
    exact Or.inl (edist_eq_zero_iff.mp (hdw.symm.trans (by rw [hdw0]; rfl)))

/-- Extending an avoided-branch sphere across a new neighbor increases radius by `1`. -/
theorem avoidBranchSphere_step {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : Set V} {c w x : V} {ℓ : ℕ} (hc : c ∈ C) (hadj : G.Adj c w) (hw : w ∉ C)
    (hx : x ∈ G.avoidBranchSphere w ℓ (insert w C)) :
    x ∈ G.avoidBranchSphere c (ℓ + 1) C ∧ w ∈ pathSet G c x := by
  obtain ⟨p, hp, hplen, hp_avoid⟩ := (mem_avoidBranchSphere_iff_of_isAcyclic hG).mp hx
  have hcw : c ∉ p.support := fun hmem ↦ hadj.ne (hp_avoid c hmem (Set.mem_insert_of_mem _ hc))
  refine ⟨(mem_avoidBranchSphere_iff_of_isAcyclic hG).mpr
    ⟨Walk.cons hadj p, hp.cons hcw, by rw [Walk.length_cons, hplen], fun v hv hvC ↦ ?_⟩,
    mem_pathSet_iff.mpr ⟨Walk.cons hadj p, hp.cons hcw, by simp⟩⟩
  rw [Walk.support_cons, List.mem_cons] at hv
  rcases hv with rfl | hvp
  · rfl
  · exact absurd ((hp_avoid v hvp (Set.mem_insert_of_mem _ hvC)) ▸ hvC) hw

/-- Lower bound `OrdMorleyRankGeIn V ℓ` for `avoidBranchSphereFormula` of radius `ℓ` in models
of `T_infty`. -/
theorem ordMorleyRankGeIn_avoidBranchSphere_T_infty {V : Type*} (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) :
    ∀ (ℓ : ℕ) (C : Set V) (hC : C.Finite) (_hconv : convClosure G C = C) (c : V) (hc : c ∈ C),
      ((avoidBranchSphereFormula G C hC c hc ℓ).toAmbient).OrdMorleyRankGeIn V
        (ℓ : Ordinal.{0}) := by
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  intro ℓ
  induction ℓ with
  | zero =>
    intro C hC hconv c hc
    rw [Nat.cast_zero, Formula.ordMorleyRankGeIn_zero_iff]
    refine ⟨fun _ ↦ c, ?_⟩
    rw [Formula.realize_toAmbient, realize_avoidBranchSphereFormula_iff G hG hC hconv hc 0,
      avoidBranchSphere_zero]
    rfl
  | succ ℓ ih =>
    intro C hC hconv c hc
    rw [Nat.cast_add_one, Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_succ_iff]
    intro m
    let emb := ((hinf c).sdiff hC).natEmbedding
    let w : Fin m → V := fun i ↦ (emb i.1).1
    have hw_inj : Function.Injective w := fun i j hij ↦ Fin.ext (emb.injective (Subtype.ext hij))
    have hw_adj : ∀ i, G.Adj c (w i) := fun i ↦ (emb i.1).2.1
    have hw_not : ∀ i, w i ∉ C := fun i ↦ (emb i.1).2.2
    let Cᵢ (i : Fin m) : Set V := insert (w i) C
    have hCᵢ : ∀ i, (Cᵢ i).Finite := fun i ↦ hC.insert (w i)
    have hconvᵢ : ∀ i, convClosure G (Cᵢ i) = Cᵢ i := fun i ↦
      convClosure_insert_neighbor hG hconv hc (hw_adj i) (hw_not i)
    refine ⟨fun i ↦
        ((avoidBranchSphereFormula G (Cᵢ i) (hCᵢ i) (w i) (Set.mem_insert _ _) ℓ).toAmbient
          ).toDefinableSet V,
      fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [Function.onFun, disjoint_iff, ← Formula.toDefinableSet_bot, SetLike.ext_iff]
      intro a
      simp only [Language.DefinableSet.mem_inf, Formula.mem_toDefinableSet_iff,
        Formula.realize_toAmbient, realize_avoidBranchSphereFormula_iff G hG (hCᵢ _) (hconvᵢ _),
        Formula.realize_bot, iff_false, not_and]
      intro hi hj
      have hwi := (avoidBranchSphere_step hG hc (hw_adj i) (hw_not i) hi).2
      have hwj := (avoidBranchSphere_step hG hc (hw_adj j) (hw_not j) hj).2
      exact hij (hw_inj (first_step_unique_in_pathSet_local hG (hw_adj i) (hw_adj j) hwi hwj))
    · rw [Formula.toDefinableSet_le_iff]; intro a ha
      rw [Formula.realize_toAmbient,
        realize_avoidBranchSphereFormula_iff G hG (hCᵢ i) (hconvᵢ i)] at ha
      rw [Formula.realize_toAmbient, realize_avoidBranchSphereFormula_iff G hG hC hconv hc (ℓ + 1)]
      exact (avoidBranchSphere_step hG hc (hw_adj i) (hw_not i) ha).1
    · rw [← Formula.ordMorleyRankGeIn_iff]
      exact ih (Cᵢ i) (hCᵢ i) (hconvᵢ i) (w i) (Set.mem_insert _ _)


end Papers.arxiv_2309_00991
