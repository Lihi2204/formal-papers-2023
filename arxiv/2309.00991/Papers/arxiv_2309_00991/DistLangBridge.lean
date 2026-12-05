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

public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Language Bridges Between `Language.graph` and `distLang` (`arXiv:2309.00991v1`)

Model-theoretic equivalence between `Language.graph` ($L = \{R\}$) and the distance language
`distLang` ($\mathcal{L}' = \{D_k : k < \omega\}$) on models of `T_infty`, `T_reg r`, and
`T_reg_inf r` in Section 3.1 of Darío García & Melissa Robles, *"Pseudofiniteness and
measurability of the everywhere infinite forest"*, *J. Symbolic Logic* (2025), DOI
`10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* `ofDistGraph`, `ofDistGraph_def`, `ofDistGraph_distStructure`, `ofDistGraph_adj_iff`,
  `structure_ofDistGraph`, `structure_eq_fromRel_of_model_simpleGraph`
* `ofDistGraph_models_T_infty`, `ofDistGraph_models_T_reg`, `ofDistGraph_models_T_reg_inf`,
  `distStructure_models_T_infty_dist_iff`, `distStructure_models_T_reg_dist_iff`,
  `distStructure_models_T_reg_inf_dist_iff`
* `distToGraphBoundedFormula`, `distToGraphFormula`, `realize_onFormula_graphToDistLHom`,
  `realize_distToGraphBoundedFormula`, `realize_distToGraphFormula`
* `definable_graph_iff_definable_distLang`, `definable₁_graph_iff_definable₁_distLang`,
  `acl_graph_eq_acl_distLang`, `dcl_graph_eq_dcl_distLang`,
  `isMinimal_graph_iff_isMinimal_distLang`, `isStronglyMinimal_graph_iff_isStronglyMinimal_distLang`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §2–§3.1 (`L502–505`,
  `L739–754`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set

/-- Underlying simple graph of a `distLang`-structure on `V`, taking the irreflexive symmetrization
of `DistRel.dist 1` (which equals `RelMap (DistRel.dist 1)` on every model of
`graphToDistLHom.onTheory Theory.simpleGraph`). -/
def ofDistGraph (V : Type*) [distLang.Structure V] : SimpleGraph V where
  Adj x y := x ≠ y ∧ Structure.RelMap (distRelSym 1) ![x, y] ∧
    Structure.RelMap (distRelSym 1) ![y, x]
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding lemma for `ofDistGraph`. -/
theorem ofDistGraph_def (V : Type*) [distLang.Structure V] :
    ofDistGraph V =
      { Adj := fun x y ↦ x ≠ y ∧ Structure.RelMap (distRelSym 1) ![x, y] ∧
          Structure.RelMap (distRelSym 1) ![y, x]
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp]
theorem ofDistGraph_distStructure {V : Type*} (G : SimpleGraph V) :
    @ofDistGraph V (distStructure G) = G := by
  ext x y
  dsimp only [ofDistGraph]
  rw [relMap_distStructure, relMap_distStructure]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, edist_eq_one_iff_adj]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h.ne, h, h.symm⟩⟩

/-- When `V` models `graphToDistLHom.onTheory Theory.simpleGraph`, adjacency in `ofDistGraph V`
coincides with `RelMap (distRelSym 1)`. -/
theorem ofDistGraph_adj_iff {V : Type*} [distLang.Structure V]
    (hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph) (x y : V) :
    (ofDistGraph V).Adj x y ↔ Structure.RelMap (distRelSym 1) ![x, y] := by
  let _ : Language.graph.Structure V := graphToDistLHom.reduct V
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
  have hM : V ⊨ Theory.simpleGraph := (graphToDistLHom.onTheory_model Theory.simpleGraph).mp hsg
  obtain ⟨hirr, hsymm⟩ := Theory.simpleGraph_model_iff.mp hM
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨fun hxy ↦ ?_, h, ?_⟩⟩
  · subst hxy
    exact hirr.irrefl x h
  · exact hsymm.symm x y h

/-- When `V` models `graphToDistLHom.onTheory Theory.simpleGraph`, `(ofDistGraph V).structure`
equals `graphToDistLHom.reduct V`. -/
theorem structure_ofDistGraph {V : Type*} [distLang.Structure V]
    (hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph) :
    (ofDistGraph V).structure = graphToDistLHom.reduct V := by
  ext n f xs
  · exact Empty.elim f
  · match n, f with
    | 2, .adj =>
      have h1 : @Structure.RelMap Language.graph V (ofDistGraph V).structure 2 graphRel.adj xs ↔
          (ofDistGraph V).Adj (xs 0) (xs 1) := Iff.rfl
      have h2 : @Structure.RelMap Language.graph V (graphToDistLHom.reduct V) 2 graphRel.adj xs ↔
          Structure.RelMap (distRelSym 1) xs := Iff.rfl
      rw [h1, h2, ofDistGraph_adj_iff hsg]
      refine Eq.to_iff (congr rfl (funext ?_))
      simp [Fin.forall_fin_two]

/-- Every `Language.graph.Structure V` modeling `Theory.simpleGraph` equals `G.structure` for a
simple graph `G : SimpleGraph V`. -/
theorem structure_eq_fromRel_of_model_simpleGraph {V : Type*}
    [S : Language.graph.Structure V] (hsg : V ⊨ Theory.simpleGraph) :
    ∃ G : SimpleGraph V, G.structure = S := by
  obtain ⟨hirr, hsymm⟩ := Theory.simpleGraph_model_iff.mp hsg
  let G : SimpleGraph V :=
    { Adj := fun x y ↦ Structure.RelMap adj ![x, y]
      symm := ⟨fun _ _ h ↦ hsymm.symm _ _ h⟩
      loopless := ⟨fun x h ↦ hirr.irrefl x h⟩ }
  refine ⟨G, ?_⟩
  ext n f xs
  · exact Empty.elim f
  · match n, f with
    | 2, .adj =>
      change G.Adj (xs 0) (xs 1) ↔ Structure.RelMap adj xs
      refine Eq.to_iff (congr rfl (funext ?_))
      simp [Fin.forall_fin_two]

private lemma distStructure_ofDistGraph_eq {V : Type*} [S : distLang.Structure V]
    (hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph)
    (hacyc : (ofDistGraph V).IsAcyclic)
    (hdef : V ⊨ Set.range distDefSentence) :
    distStructure (ofDistGraph V) = S := by
  have hstr : (ofDistGraph V).structure = graphToDistLHom.reduct V := structure_ofDistGraph hsg
  ext n f xs
  · exact Empty.elim f
  · match n, f with
    | 2, .dist k =>
      have hdk : V ⊨ distDefSentence k := hdef.realize_of_mem _ ⟨k, rfl⟩
      simp only [distDefSentence_def, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iff,
        Formula.realize_relabel] at hdk
      have hxs := hdk xs
      rw [realize_distAtomFormula_eq_relMap] at hxs
      simp only [Term.realize_var, Sum.elim_inr] at hxs
      let _ : Language.graph.Structure V := graphToDistLHom.reduct V
      have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
      have hon : (graphToDistLHom.onFormula (graphPathFormula k (0 : Fin 2) 1)).Realize
          ((fun a ↦ Sum.elim (default : Empty → V) xs a) ∘ Sum.inr) ↔
          @Formula.Realize _ V (ofDistGraph V).structure _
            (graphPathFormula k (0 : Fin 2) 1) xs := by
        rw [hstr]
        simp [Function.comp_def, graphToDistLHom.realize_onFormula]
      have hpath := realize_graphPathFormula_iff_edist_eq_of_isAcyclic hacyc k (0 : Fin 2) 1 xs
      have hrel : Structure.RelMap (distRelSym k) ![xs 0, xs 1] ↔
          Structure.RelMap (distRelSym k) xs := by
        refine Eq.to_iff (congr rfl (funext ?_))
        simp [Fin.forall_fin_two]
      exact (relMap_distStructure (ofDistGraph V) k xs).trans
        (hpath.symm.trans (hon.symm.trans (hxs.symm.trans hrel)))

/-- Every model `V` of `T_infty_dist` induces an acyclic model `ofDistGraph V` of `T_infty` whose
`distStructure` recovers the given `distLang`-structure on `V`. -/
theorem ofDistGraph_models_T_infty (V : Type*) [S : distLang.Structure V]
    [hM : V ⊨ T_infty_dist] :
    @Theory.Model _ V (ofDistGraph V).structure T_infty ∧
      (ofDistGraph V).IsAcyclic ∧
      distStructure (ofDistGraph V) = S := by
  have h1 : V ⊨ graphToDistLHom.onTheory T_infty :=
    hM.mono (by rw [T_infty_dist_def]; exact Set.subset_union_left)
  have h2 : V ⊨ Set.range distDefSentence :=
    hM.mono (by rw [T_infty_dist_def]; exact Set.subset_union_right)
  have hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph :=
    h1.mono (Set.image_mono
      (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  have hT : @Theory.Model _ V (ofDistGraph V).structure T_infty := by
    rw [structure_ofDistGraph hsg]
    let _ : Language.graph.Structure V := graphToDistLHom.reduct V
    have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
    exact (graphToDistLHom.onTheory_model T_infty).mp h1
  have hacyc : (ofDistGraph V).IsAcyclic := ((model_T_infty_iff (ofDistGraph V)).mp hT).1
  exact ⟨hT, hacyc, distStructure_ofDistGraph_eq hsg hacyc h2⟩

/-- Every model `V` of `T_reg_dist r` induces an acyclic model `ofDistGraph V` of `T_reg r` whose
`distStructure` recovers the given `distLang`-structure on `V`. -/
theorem ofDistGraph_models_T_reg (V : Type*) {r : ℕ} [S : distLang.Structure V]
    [hM : V ⊨ T_reg_dist r] :
    @Theory.Model _ V (ofDistGraph V).structure (T_reg r) ∧
      (ofDistGraph V).IsAcyclic ∧
      distStructure (ofDistGraph V) = S := by
  have h1 : V ⊨ graphToDistLHom.onTheory (T_reg r) :=
    hM.mono (by rw [T_reg_dist_def]; exact Set.subset_union_left)
  have h2 : V ⊨ Set.range distDefSentence :=
    hM.mono (by rw [T_reg_dist_def]; exact Set.subset_union_right)
  have hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph :=
    h1.mono (Set.image_mono
      (by rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  have hT : @Theory.Model _ V (ofDistGraph V).structure (T_reg r) := by
    rw [structure_ofDistGraph hsg]
    let _ : Language.graph.Structure V := graphToDistLHom.reduct V
    have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
    exact (graphToDistLHom.onTheory_model (T_reg r)).mp h1
  have hacyc : (ofDistGraph V).IsAcyclic := ((model_T_reg_iff (ofDistGraph V) r).mp hT).1
  exact ⟨hT, hacyc, distStructure_ofDistGraph_eq hsg hacyc h2⟩

/-- Every model `V` of `T_reg_inf_dist r` induces an infinite acyclic model `ofDistGraph V` of
`T_reg_inf r` whose `distStructure` recovers the given `distLang`-structure on `V`. -/
theorem ofDistGraph_models_T_reg_inf (V : Type*) {r : ℕ} [S : distLang.Structure V]
    [hM : V ⊨ T_reg_inf_dist r] :
    @Theory.Model _ V (ofDistGraph V).structure (T_reg_inf r) ∧
      (ofDistGraph V).IsAcyclic ∧
      Infinite V ∧
      distStructure (ofDistGraph V) = S := by
  have h1 : V ⊨ graphToDistLHom.onTheory (T_reg_inf r) :=
    hM.mono (by rw [T_reg_inf_dist_def]; exact Set.subset_union_left)
  have h2 : V ⊨ Set.range distDefSentence :=
    hM.mono (by rw [T_reg_inf_dist_def]; exact Set.subset_union_right)
  have hreg_sub : T_reg r ⊆ T_reg_inf r := by rw [T_reg_inf_def]; exact Set.subset_union_left
  have hsg_sub : Theory.simpleGraph ⊆ T_reg r := by
    rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left
  have hsg : V ⊨ graphToDistLHom.onTheory Theory.simpleGraph :=
    h1.mono (Set.image_mono (hsg_sub.trans hreg_sub))
  have hT : @Theory.Model _ V (ofDistGraph V).structure (T_reg_inf r) := by
    rw [structure_ofDistGraph hsg]
    let _ : Language.graph.Structure V := graphToDistLHom.reduct V
    have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
    exact (graphToDistLHom.onTheory_model (T_reg_inf r)).mp h1
  have hT_reg : @Theory.Model _ V (ofDistGraph V).structure (T_reg r) :=
    @Theory.Model.mono _ V (ofDistGraph V).structure _ _ hT hreg_sub
  have hacyc : (ofDistGraph V).IsAcyclic := ((model_T_reg_iff (ofDistGraph V) r).mp hT_reg).1
  have hinf : Infinite V := not_finite_iff_infinite.mp fun hfin ↦ by
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Language.graph.Structure V := (ofDistGraph V).structure
    have hc : @Sentence.Realize _ V (ofDistGraph V).structure
        (cardAtLeastSentence Language.graph (Fintype.card V + 1)) :=
      hT.realize_of_mem _ (by rw [T_reg_inf_def]; exact Or.inr ⟨_, rfl⟩)
    obtain ⟨f, hf⟩ :=
      (realize_cardAtLeastSentence (L := Language.graph) (M := V) (Fintype.card V + 1)).mp hc
    have hle := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hle
    omega
  exact ⟨hT, hacyc, hinf, distStructure_ofDistGraph_eq hsg hacyc h2⟩

/-- For any simple graph `G`, `G.structure` models `T_infty` iff `distStructure G` models
`T_infty_dist`. -/
theorem distStructure_models_T_infty_dist_iff {V : Type*} (G : SimpleGraph V) :
    @Theory.Model distLang V (distStructure G) T_infty_dist ↔
      @Theory.Model _ V G.structure T_infty := by
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  refine ⟨fun h ↦ (graphToDistLHom.onTheory_model T_infty).mp
    (h.mono (by rw [T_infty_dist_def]; exact Set.subset_union_left)), fun h ↦ ?_⟩
  rw [T_infty_dist_def, Theory.model_union_iff, graphToDistLHom.onTheory_model]
  exact ⟨h, (Theory.model_iff _).mpr fun _ ⟨k, hk⟩ ↦
    hk ▸ distStructure_models_distDefSentence ((model_T_infty_iff G).mp h).1 k⟩

/-- For any simple graph `G`, `G.structure` models `T_reg r` iff `distStructure G` models
`T_reg_dist r`. -/
theorem distStructure_models_T_reg_dist_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    @Theory.Model distLang V (distStructure G) (T_reg_dist r) ↔
      @Theory.Model _ V G.structure (T_reg r) := by
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  refine ⟨fun h ↦ (graphToDistLHom.onTheory_model (T_reg r)).mp
    (h.mono (by rw [T_reg_dist_def]; exact Set.subset_union_left)), fun h ↦ ?_⟩
  rw [T_reg_dist_def, Theory.model_union_iff, graphToDistLHom.onTheory_model]
  exact ⟨h, (Theory.model_iff _).mpr fun _ ⟨k, hk⟩ ↦
    hk ▸ distStructure_models_distDefSentence ((model_T_reg_iff G r).mp h).1 k⟩

/-- For any simple graph `G`, `G.structure` models `T_reg_inf r` iff `distStructure G` models
`T_reg_inf_dist r`. -/
theorem distStructure_models_T_reg_inf_dist_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r) ↔
      @Theory.Model _ V G.structure (T_reg_inf r) := by
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  refine ⟨fun h ↦ (graphToDistLHom.onTheory_model (T_reg_inf r)).mp
    (h.mono (by rw [T_reg_inf_dist_def]; exact Set.subset_union_left)), fun h ↦ ?_⟩
  have hacyc : G.IsAcyclic :=
    ((model_T_reg_iff G r).mp (h.mono (by rw [T_reg_inf_def]; exact Set.subset_union_left))).1
  rw [T_reg_inf_dist_def, Theory.model_union_iff, graphToDistLHom.onTheory_model]
  exact ⟨h, (Theory.model_iff _).mpr fun _ ⟨k, hk⟩ ↦
    hk ▸ distStructure_models_distDefSentence hacyc k⟩

private def distTermVar {β : Type*} : distLang.Term β → β
  | .var x => x
  | .func f _ => Empty.elim f

private lemma realize_distTermVar {V : Type*} [distLang.Structure V] {β : Type*}
    (v : β → V) (t : distLang.Term β) :
    Term.realize v t = v (distTermVar t) := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

/-- Translation of a `distLang`-bounded formula to a `Language.graph`-bounded formula by replacing
each distance relation `DistRel.dist k` with `graphDistFormula k`. -/
noncomputable def distToGraphBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, distLang.BoundedFormula α n → Language.graph.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (.var (distTermVar t₁)) (.var (distTermVar t₂))
  | n, .rel (.dist k) ts =>
      (BoundedFormula.relabel ![distTermVar (ts 0), distTermVar (ts 1)]
        (graphDistFormula k (0 : Fin 2) 1)).castLE (Nat.add_zero n).le
  | _, .imp f₁ f₂ => (distToGraphBoundedFormula f₁).imp (distToGraphBoundedFormula f₂)
  | _, .all f => (distToGraphBoundedFormula f).all

/-- Formula-level translation from `distLang` to `Language.graph`. -/
noncomputable def distToGraphFormula {α : Type*} (φ : distLang.Formula α) :
    Language.graph.Formula α :=
  distToGraphBoundedFormula φ

/-- `graphToDistLHom.onFormula` preserves realization between `G.structure` and `distStructure G`.
-/
theorem realize_onFormula_graphToDistLHom {V : Type*} (G : SimpleGraph V) {α : Type*}
    (φ : Language.graph.Formula α) (v : α → V) :
    @Formula.Realize distLang V (distStructure G) α (graphToDistLHom.onFormula φ) v ↔
      @Formula.Realize _ V G.structure α φ v := by
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  exact LHom.realize_onFormula graphToDistLHom φ

/-- `distToGraphBoundedFormula` preserves realization between `distStructure G` and `G.structure`
for every simple graph `G`. -/
theorem realize_distToGraphBoundedFormula {V : Type*} (G : SimpleGraph V) {α : Type*} :
    ∀ {n : ℕ} (φ : distLang.BoundedFormula α n) (v : α → V) (xs : Fin n → V),
      @BoundedFormula.Realize _ V G.structure α n (distToGraphBoundedFormula φ) v xs ↔
        @BoundedFormula.Realize distLang V (distStructure G) α n φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      let _ := G.structure; let _ := distStructure G
      change Term.realize (Sum.elim v xs) (Term.var (distTermVar t₁)) =
          Term.realize (Sum.elim v xs) (Term.var (distTermVar t₂)) ↔
        Term.realize (Sum.elim v xs) t₁ = Term.realize (Sum.elim v xs) t₂
      simp [realize_distTermVar]
  | n, .rel (.dist k) ts, v, xs => by
      let _ := G.structure; let _ := distStructure G
      simp only [distToGraphBoundedFormula, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
        BoundedFormula.realize_relabel]
      have hxs : ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) = (default : Fin 0 → V) :=
        Subsingleton.elim _ _
      have hv : (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0)) =
          Sum.elim v xs := by
        ext (a | i) <;> simp [Fin.castAdd]
      have hrel : @BoundedFormula.Realize distLang V (distStructure G) α n
          (.rel (DistRel.dist k) ts) v xs ↔
          G.edist (Term.realize (Sum.elim v xs) (ts 0))
            (Term.realize (Sum.elim v xs) (ts 1)) = k :=
        relMap_distStructure G k (fun i ↦ Term.realize (Sum.elim v xs) (ts i))
      rw [hxs, hv, hrel]
      have hf : BoundedFormula.Realize (graphDistFormula k (0 : Fin 2) 1)
          (Sum.elim v xs ∘ ![distTermVar (ts 0), distTermVar (ts 1)]) default ↔
          G.edist ((Sum.elim v xs ∘ ![distTermVar (ts 0), distTermVar (ts 1)]) 0)
            ((Sum.elim v xs ∘ ![distTermVar (ts 0), distTermVar (ts 1)]) 1) = k :=
        realize_graphDistFormula_iff_edist_eq G k 0 1 _
      rw [hf]
      simp [realize_distTermVar]
  | _, .imp f₁ f₂, v, xs => by
      let _ := G.structure; let _ := distStructure G
      simp only [distToGraphBoundedFormula, BoundedFormula.realize_imp]
      exact imp_congr (realize_distToGraphBoundedFormula G f₁ v xs)
        (realize_distToGraphBoundedFormula G f₂ v xs)
  | _, .all f, v, xs => by
      let _ := G.structure; let _ := distStructure G
      simp only [distToGraphBoundedFormula, BoundedFormula.realize_all]
      exact forall_congr' fun a ↦ realize_distToGraphBoundedFormula G f v (Fin.snoc xs a)

/-- `distToGraphFormula` preserves realization between `distStructure G` and `G.structure`. -/
theorem realize_distToGraphFormula {V : Type*} (G : SimpleGraph V) {α : Type*}
    (φ : distLang.Formula α) (v : α → V) :
    @Formula.Realize _ V G.structure α (distToGraphFormula φ) v ↔
      @Formula.Realize distLang V (distStructure G) α φ v :=
  realize_distToGraphBoundedFormula G φ v default

/-- For any simple graph `G`, `A`-definable subsets in `Language.graph` and `distLang` coincide. -/
theorem definable_graph_iff_definable_distLang {V : Type*} (G : SimpleGraph V) {α : Type*}
    (A : Set V) (s : Set (α → V)) :
    @Set.Definable V A Language.graph G.structure α s ↔
      @Set.Definable V A distLang (distStructure G) α s := by
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  refine ⟨fun hs ↦ hs.map_expansion graphToDistLHom, fun hs ↦ ?_⟩
  rw [Set.definable_iff_exists_formula_sum] at hs ⊢
  obtain ⟨φ, rfl⟩ := hs
  refine ⟨distToGraphFormula φ, Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  exact (realize_distToGraphFormula G φ (Sum.elim Subtype.val v)).symm

/-- Unary `A`-definability in `Language.graph` and `distLang` coincide on any simple graph `G`. -/
theorem definable₁_graph_iff_definable₁_distLang {V : Type*} (G : SimpleGraph V)
    (A : Set V) (D : Set V) :
    @Set.Definable₁ V A Language.graph G.structure D ↔
      @Set.Definable₁ V A distLang (distStructure G) D :=
  definable_graph_iff_definable_distLang G A _

/-- Algebraic closure in `Language.graph` equals algebraic closure in `distLang` on `G`. -/
theorem acl_graph_eq_acl_distLang {V : Type*} (G : SimpleGraph V) (A : Set V) :
    @Language.acl Language.graph V G.structure A =
      @Language.acl distLang V (distStructure G) A := by
  let _ := G.structure; let _ := distStructure G
  ext x
  simp only [Language.mem_acl_iff]
  exact exists_congr fun D ↦ and_congr_left fun _ ↦ definable₁_graph_iff_definable₁_distLang G A D

/-- Definable closure in `Language.graph` equals definable closure in `distLang` on `G`. -/
theorem dcl_graph_eq_dcl_distLang {V : Type*} (G : SimpleGraph V) (A : Set V) :
    @Language.dcl Language.graph V G.structure A =
      @Language.dcl distLang V (distStructure G) A := by
  let _ := G.structure; let _ := distStructure G
  ext x
  simp only [Language.mem_dcl_iff]
  exact definable₁_graph_iff_definable₁_distLang G A {x}

/-- Minimality in `Language.graph` and `distLang` are equivalent on any simple graph `G`. -/
theorem isMinimal_graph_iff_isMinimal_distLang {V : Type*} (G : SimpleGraph V) :
    @Language.IsMinimal Language.graph V G.structure ↔
      @Language.IsMinimal distLang V (distStructure G) := by
  let _ := G.structure; let _ := distStructure G
  simp only [Language.isMinimal_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun D ↦
    imp_congr_left (definable₁_graph_iff_definable₁_distLang G Set.univ D)

/-- Strong minimality in `Language.graph` and `distLang` are equivalent on any simple graph `G`. -/
theorem isStronglyMinimal_graph_iff_isStronglyMinimal_distLang {V : Type*} (G : SimpleGraph V) :
    @Language.IsStronglyMinimal Language.graph V G.structure ↔
      @Language.IsStronglyMinimal distLang V (distStructure G) := by
  let _ := G.structure; let _ := distStructure G
  simp only [Language.isStronglyMinimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h n ψ ↦ ?_, fun h n φ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h n (distToGraphFormula ψ)
    refine ⟨k, fun u ↦ ?_⟩
    simpa only [realize_distToGraphFormula G ψ] using hk u
  · obtain ⟨k, hk⟩ := h n (graphToDistLHom.onFormula φ)
    refine ⟨k, fun u ↦ ?_⟩
    simpa only [realize_onFormula_graphToDistLHom G φ] using hk u

end Papers.arxiv_2309_00991
