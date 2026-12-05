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

public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.OmegaStability
public import Papers.arxiv_2309_00991.StabilityRanks
public import Papers.arxiv_2309_00991.SteinerInvariants
public import Papers.arxiv_2309_00991.MorleyRank

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.ModelTheory.Skolem

/-!
# Forking Independence and Non-One-Basedness of $\mathcal{T}_\infty$
(`arXiv:2309.00991v1`, §3.2 & §5)

Formalization of Proposition 3.14 (combinatorial characterization of non-forking independence
$A \mathrel{\downarrow}_C B$ in models of $\mathcal{T}_\infty$) and Remark 5.9
($\mathcal{T}_\infty$ is $\omega$-stable yet not one-based) in Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*, *J. Symbolic Logic*
(2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* `dividesOver_distLang_to_graph`, `forksOver_graph_iff_distLang`,
  `nonForking_graph_iff_distLang`, `nonForkingSets_graph_iff_distLang`:
  `Language.graph` $\leftrightarrow$ `distLang` bridges for dividing, forking, and non-forking
  independence over any simple graph.
* `exactTupleRank_union_eq_of_path_inter`: invariance of `exactTupleRank G C x` when adjoining `B`
  provided every path from `x i` to `B` meets `C`.
* `nonForkingSets_T_infty_iff_of_finite`, `nonForkingSets_T_infty_iff`,
  `nonForkingSets_T_infty_dist_iff_of_finite`, `nonForkingSets_T_infty_dist_iff`: Proposition 3.14
  in both `Language.graph` and `distLang`, for finite base sets `C` in arbitrary models and small
  base sets `C` in $\kappa$-type-saturated models.
* `IsOneBasedTheory`, `IsOneBasedStructure`, `not_isOneBasedStructure_of_model_T_infty`,
  `not_isOneBasedStructure_of_model_T_infty_dist`, `not_isOneBased_gammaInftyGraph`,
  `not_isOneBased_T_infty`, `not_isOneBased_T_infty_dist`: Remark 5.9 via Morley-sequence
  independence ($I \mathrel{\downarrow}_{a_0} N$) over small elementary submodels $N \prec M$.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.2 Prop. 3.14 (`L936–943`)
  and §5 Remark 5.9 (`L1232–1233`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal Ordinal

universe u v w

/-! ## Section 1: Elementary Transport and `Language.graph` ↔ `distLang` Non-Forking Bridges -/

private lemma lhomWithConstantsMap_comp_forking {L : Language.{0, 0}} {α β γ : Type*}
    (g : β → γ) (f : α → β) :
    (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

private lemma realize_lhomWithConstantsMap_formula_forking {L : Language.{0, 0}} {N : Type*}
    [L.Structure N] {I : Type*} (g : I → N) {α : Type*}
    (φ : L[[I]].Formula α) (a : α → N) :
    ((L.lhomWithConstantsMap g).onFormula φ).Realize a ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ) (Sum.elim g a) := by
  let _ : (constantsOn I).Structure N := constantsOn.structure g
  let _ : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn rfl
  let _ : (L.lhomWithConstantsMap g).IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ N
  rw [LHom.realize_onFormula, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; rfl

private lemma apply_equivSetImage_symm_forking {M N : Type*} {f : M → N}
    (hf : Function.Injective f) {A : Set M} (y : ↥(f '' A)) :
    f ((Equiv.Set.image f A hf).symm y).1 = y.1 := by
  obtain ⟨m, hm, hfm⟩ := y.2
  have hy : y = Equiv.Set.image f A hf ⟨m, hm⟩ := Subtype.ext hfm.symm
  rw [hy, _root_.Equiv.symm_apply_apply]; rfl

private lemma realize_elem_image_iff_forking {L : Language.{0, 0}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {A : Set M} {α : Type*}
    (ψ : L[[f '' A]].Formula α) (v : α → M) :
    ψ.Realize (f ∘ v) ↔
      ((L.lhomWithConstantsMap (Equiv.Set.image f A f.injective).symm).onFormula ψ).Realize v :=
  by
  let eA := Equiv.Set.image f A f.injective
  have hN : ψ.Realize (f ∘ v) ↔ Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (f ∘ Sum.elim (Subtype.val ∘ eA.symm) v) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)) ?_)
    ext (y | _)
    · exact (apply_equivSetImage_symm_forking f.injective y).symm
    · rfl
  have hM : ((L.lhomWithConstantsMap eA.symm).onFormula ψ).Realize v ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim (Subtype.val ∘ eA.symm) v) := by
    rw [← Formula.realize_toAmbient]
    have hcomp : ((L.lhomWithConstantsMap eA.symm).onFormula ψ).toAmbient =
        (L.lhomWithConstantsMap (Subtype.val ∘ eA.symm)).onFormula ψ := by
      rw [Formula.toAmbient_def]
      change ((L.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
        (L.lhomWithConstantsMap eA.symm).onBoundedFormula) ψ = _
      rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_forking]; rfl
    rw [hcomp, realize_lhomWithConstantsMap_formula_forking]
  exact hN.trans ((f.map_formula _ _).trans hM.symm)

private lemma dividesOver_map_elementary_forking {L : Language.{0, 0}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {α : Type*} [Finite α] {β : Type*}
    {φ : L.Formula (α ⊕ β)} {A : Set M} {b : β → M} (hdiv : φ.DividesOver M A b) :
    φ.DividesOver N (f '' A) (f ∘ b) := by
  rcases Formula.dividesOver_iff.mp hdiv with ⟨k, hk2, seq, htp, hinc⟩
  refine Formula.dividesOver_iff.mpr ⟨k, hk2, fun i ↦ f ∘ seq i, fun i ↦ ?_, ?_⟩
  · rw [sameTupleTypeOver_iff]; intro ψ
    exact (realize_elem_image_iff_forking f ψ (seq i)).trans
      ((sameTupleTypeOver_iff.mp (htp i) _).trans (realize_elem_image_iff_forking f ψ b).symm)
  · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨aN, haN⟩
    let η : L.Formula (↥J × β) := Formula.iExs α (Formula.iInf fun i : ↥J ↦
      Formula.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (i, j)) φ)
    have hN : η.Realize (f ∘ fun p : ↥J × β ↦ seq p.1.1 p.2) := Formula.realize_iExs.mpr
      ⟨aN, Formula.realize_iInf.mpr fun i ↦ Formula.realize_relabel.mpr <|
        Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mpr (haN i.1 i.2)⟩
    obtain ⟨aM, haM⟩ := Formula.realize_iExs.mp ((f.map_formula η _).mp hN)
    rw [Formula.realize_iInf] at haM
    refine Formula.isKInconsistentIn_iff.mp hinc J hJ ⟨aM, fun i hi ↦ ?_⟩
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mp
      (Formula.realize_relabel.mp (haM ⟨i, hi⟩))

private lemma forksOver_map_elementary_forking {L : Language.{0, 0}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {α : Type*} [Finite α]
    {A B : Set M} (χ : L[[B]].Formula α) (hfork : (χ.toAmbient).ForksOver A) :
    (((L.lhomWithConstantsMap (Equiv.Set.image f B f.injective)).onFormula χ).toAmbient).ForksOver
      (f '' A) := by
  rcases Formula.forksOver_iff.mp hfork with ⟨D, hD, hcov⟩
  let eB := Equiv.Set.image f B f.injective
  refine Formula.forksOver_iff.mpr ⟨D.map fun item ↦ ⟨item.1, item.2.1, f ∘ item.2.2⟩,
    fun item' hmem' ↦ ?_, fun aN haN ↦ ?_⟩
  · rcases List.mem_map.mp hmem' with ⟨item, hmem, rfl⟩
    exact dividesOver_map_elementary_forking f (hD item hmem)
  · let P := Σ idx : Fin D.length, Fin (D[idx]).1
    let ξ : L.Formula ((↥B ⊕ P) ⊕ α) :=
      (Formula.relabel (Sum.map Sum.inl id) (BoundedFormula.constantsVarsEquiv χ)).imp
        (Formula.iSup fun idx : Fin D.length ↦
          Formula.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl (Sum.inr ⟨idx, j⟩)) (D[idx]).2.1)
    let σ : L.Formula (↥B ⊕ P) := Formula.iAlls α ξ
    let uM : ↥B ⊕ P → M := Sum.elim Subtype.val fun p ↦ (D[p.1]).2.2 p.2
    have hM : σ.Realize uM := Formula.realize_iAlls.mpr fun aM ↦ by
      dsimp only [ξ]; rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
      intro hχM
      have hχ_amb : χ.toAmbient.Realize aM := by
        rw [Formula.toAmbient_def, realize_lhomWithConstantsMap_formula_forking]
        exact Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv χ))
          (by ext (_ | _) <;> rfl)) |>.mp hχM
      obtain ⟨item, hmem, hreal⟩ := hcov aM hχ_amb
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hidx⟩, Formula.realize_relabel.mpr <|
        Eq.to_iff (congrArg (D[idx]).2.1.Realize (by ext (_ | _) <;> rfl)) |>.mpr hreal⟩
    have hNa := (Formula.realize_iAlls.mp ((f.map_formula σ uM).mpr hM)) aN
    dsimp only [ξ] at hNa; rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
      at hNa
    have hcomp : ((L.lhomWithConstantsMap eB).onFormula χ).toAmbient =
        (L.lhomWithConstantsMap (fun b : ↥B ↦ f b.1)).onFormula χ := by
      rw [Formula.toAmbient_def]
      change ((L.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
        (L.lhomWithConstantsMap eB).onBoundedFormula) χ = _
      rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_forking]; rfl
    rw [hcomp, realize_lhomWithConstantsMap_formula_forking] at haN
    obtain ⟨idx, hidx_real⟩ := hNa (Eq.to_iff (congrArg (Formula.Realize
      (BoundedFormula.constantsVarsEquiv χ)) (by ext (_ | _) <;> rfl)) |>.mp haN)
    refine ⟨⟨(D[idx]).1, (D[idx]).2.1, f ∘ (D[idx]).2.2⟩,
      List.mem_map_of_mem (List.getElem_mem idx.2), ?_⟩
    exact Eq.to_iff (congrArg (D[idx]).2.1.Realize (by ext (_ | _) <;> rfl)) |>.mp
      (Formula.realize_relabel.mp hidx_real)

/-- Preservation of `Formula.DividesOver` from `distLang` to `Language.graph` along
`distToGraphFormula`. -/
theorem dividesOver_distLang_to_graph {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd)
    {α β : Type*} {φ : distLang.Formula (α ⊕ β)} {A : Set V} {b : β → V}
    (hdiv : let _ := Sd; φ.DividesOver V A b) :
    let _ := Sg; (distToGraphFormula φ).DividesOver V A b := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rcases Formula.dividesOver_iff.mp hdiv with ⟨k, hk2, seq, htp, hinc⟩
  refine Formula.dividesOver_iff.mpr ⟨k, hk2, seq,
    fun i ↦ (sameTupleTypeOver_graph_iff_distLang G rfl rfl A (seq i) b).mpr (htp i), ?_⟩
  rw [Formula.isKInconsistentIn_iff] at hinc ⊢
  intro J hJ ⟨a, ha⟩
  exact hinc J hJ ⟨a, fun i hi ↦ (realize_distToGraphFormula G φ _).mp (ha i hi)⟩

/-- Equivalence of `Formula.ForksOver` between `Language.graph` and `distLang` for formulas with
identical realizations over `G`. -/
theorem forksOver_graph_iff_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd) {α : Type*}
    {ψ : Language.graph[[V]].Formula α} {χ : distLang[[V]].Formula α}
    (hiff : ∀ a : α → V, (let _ := Sg; ψ.Realize a) ↔ (let _ := Sd; χ.Realize a))
    (A : Set V) :
    (let _ := Sg; ψ.ForksOver A) ↔ (let _ := Sd; χ.ForksOver A) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  refine ⟨fun ⟨D, hD, hcov⟩ ↦ ?_, fun ⟨D, hD, hcov⟩ ↦ ?_⟩
  · refine ⟨D.map fun item ↦ ⟨item.1, graphToDistLHom.onFormula item.2.1, item.2.2⟩,
      fun item' hmem' ↦ ?_, fun a ha ↦ ?_⟩
    · rcases List.mem_map.mp hmem' with ⟨item, hmem, rfl⟩
      exact dividesOver_graph_to_distLang G rfl rfl (hD item hmem)
    · obtain ⟨item, hmem, hreal⟩ := hcov a ((hiff a).mpr ha)
      exact ⟨⟨item.1, graphToDistLHom.onFormula item.2.1, item.2.2⟩, List.mem_map_of_mem hmem,
        (realize_onFormula_graphToDistLHom G item.2.1 _).mpr hreal⟩
  · refine ⟨D.map fun item ↦ ⟨item.1, distToGraphFormula item.2.1, item.2.2⟩,
      fun item' hmem' ↦ ?_, fun a ha ↦ ?_⟩
    · rcases List.mem_map.mp hmem' with ⟨item, hmem, rfl⟩
      exact dividesOver_distLang_to_graph G rfl rfl (hD item hmem)
    · obtain ⟨item, hmem, hreal⟩ := hcov a ((hiff a).mp ha)
      exact ⟨⟨item.1, distToGraphFormula item.2.1, item.2.2⟩, List.mem_map_of_mem hmem,
        (realize_distToGraphFormula G item.2.1 _).mpr hreal⟩

private noncomputable def graphToDistWithConst_forking {V : Type*} (B : Set V) {α : Type*}
    (φ : Language.graph[[B]].Formula α) : distLang[[B]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (graphToDistLHom.onFormula (BoundedFormula.constantsVarsEquiv φ))

private lemma realize_graphToDistWithConst_forking {V : Type*} (G : SimpleGraph V) (B : Set V)
    {α : Type*} (φ : Language.graph[[B]].Formula α) (w : α → V) :
    @Formula.Realize distLang[[B]] V
      (@withConstantsStructure distLang V (distStructure G) B _) α
      (graphToDistWithConst_forking B φ) w ↔
      @Formula.Realize Language.graph[[B]] V
        (@withConstantsStructure Language.graph V G.structure B _) α φ w := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have h1 : (graphToDistWithConst_forking B φ).Realize w ↔
      Formula.Realize (graphToDistLHom.onFormula (BoundedFormula.constantsVarsEquiv φ))
        (Sum.elim (Subtype.val : ↥B → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [graphToDistWithConst_forking]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize]
    exact Eq.to_iff (congrArg (Formula.Realize _) (by ext (a | i) <;> rfl))
  have h2 : φ.Realize w ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
        (Sum.elim (Subtype.val : ↥B → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; rfl
  exact h1.trans ((realize_onFormula_graphToDistLHom G _ _).trans h2.symm)

private noncomputable def distToGraphWithConst_forking {V : Type*} (B : Set V) {α : Type*}
    (ψ : distLang[[B]].Formula α) : Language.graph[[B]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (distToGraphFormula (BoundedFormula.constantsVarsEquiv ψ))

private lemma realize_distToGraphWithConst_forking {V : Type*} (G : SimpleGraph V) (B : Set V)
    {α : Type*} (ψ : distLang[[B]].Formula α) (w : α → V) :
    @Formula.Realize Language.graph[[B]] V
      (@withConstantsStructure Language.graph V G.structure B _) α
      (distToGraphWithConst_forking B ψ) w ↔
      @Formula.Realize distLang[[B]] V
        (@withConstantsStructure distLang V (distStructure G) B _) α ψ w := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have h1 : (distToGraphWithConst_forking B ψ).Realize w ↔
      Formula.Realize (distToGraphFormula (BoundedFormula.constantsVarsEquiv ψ))
        (Sum.elim (Subtype.val : ↥B → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [distToGraphWithConst_forking]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize]
    exact Eq.to_iff (congrArg (Formula.Realize _) (by ext (a | i) <;> rfl))
  have h2 : ψ.Realize w ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim (Subtype.val : ↥B → V) w) := by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; rfl
  exact h1.trans ((realize_distToGraphFormula G _ _).trans h2.symm)

/-- Equivalence of `Language.NonForking` between `Language.graph` and `distLang` over `G`. -/
theorem nonForking_graph_iff_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd)
    (C : Set V) {α : Type*} (a : α → V) (B : Set V) :
    (let _ := Sg; Language.graph.NonForking C a B) ↔
      (let _ := Sd; distLang.NonForking C a B) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  rw [nonForking_iff, nonForking_iff]
  refine ⟨fun h χ hχ hfork ↦ ?_, fun h φ hφ hfork ↦ ?_⟩
  · let φ := distToGraphWithConst_forking (C ∪ B) χ
    have hφ_real : φ.Realize a := (realize_distToGraphWithConst_forking G (C ∪ B) χ a).mpr hχ
    have hiff : ∀ w : α → V, φ.toAmbient.Realize w ↔ χ.toAmbient.Realize w := fun w ↦ by
      rw [Formula.realize_toAmbient, Formula.realize_toAmbient]
      exact realize_distToGraphWithConst_forking G (C ∪ B) χ w
    exact h φ hφ_real ((forksOver_graph_iff_distLang G rfl rfl hiff C).mpr hfork)
  · let χ := graphToDistWithConst_forking (C ∪ B) φ
    have hχ_real : χ.Realize a := (realize_graphToDistWithConst_forking G (C ∪ B) φ a).mpr hφ
    have hiff : ∀ w : α → V, φ.toAmbient.Realize w ↔ χ.toAmbient.Realize w := fun w ↦ by
      rw [Formula.realize_toAmbient, Formula.realize_toAmbient]
      exact (realize_graphToDistWithConst_forking G (C ∪ B) φ w).symm
    exact h χ hχ_real ((forksOver_graph_iff_distLang G rfl rfl hiff C).mp hfork)

/-- Equivalence of `NonForkingSets` between `Language.graph` and `distLang` over `G`. -/
theorem nonForkingSets_graph_iff_distLang {V : Type*} (G : SimpleGraph V)
    {Sg : Language.graph.Structure V} {Sd : distLang.Structure V}
    (hSg : G.structure = Sg) (hSd : distStructure G = Sd) (A C B : Set V) :
    (let _ := Sg; NonForkingSets Language.graph A C B) ↔
      (let _ := Sd; NonForkingSets distLang A C B) := by
  subst hSg hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  simp only [nonForkingSets_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun a ↦
    imp_congr_right fun _ ↦ nonForking_graph_iff_distLang G rfl rfl C a B

/-! ## Section 2: Ray Construction and Convex Branch Invariance -/

private lemma edist_eq_coe_dist_forking {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : G.edist a b = (G.dist a b : ℕ∞) :=
  (exists_walk_of_edist_ne_top hab.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm

private lemma connClosure_of_edist_lt_top_forking {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hxy : G.edist x y < ⊤) (hy : y ∈ connClosure G A) : x ∈ connClosure G A :=
  let ⟨a, ha, hya⟩ := mem_connClosure_iff.mp hy
  mem_connClosure_iff.mpr
    ⟨a, ha, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hxy, hya⟩)⟩

private lemma convClosure_empty_forking {V : Type*} (G : SimpleGraph V) :
    convClosure G ∅ = ∅ := by
  ext x; simp

private lemma convClosure_singleton_forking {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V) : convClosure G {a} = {a} := by
  ext x; simp only [mem_convClosure_iff, Set.mem_singleton_iff, exists_eq_left, pathSet_self hG]

private lemma pathSet_subset_union_of_edist_lt_top_forking {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u c v : V} (huc : G.edist u c < ⊤) (hcv : G.edist c v < ⊤) :
    pathSet G u v ⊆ pathSet G u c ∪ pathSet G c v := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := existsUnique_isPath_of_edist_lt_top hG huc
  obtain ⟨p₂, hp₂, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcv
  rw [pathSet_eq_support_of_isPath hG (p₁.append p₂).bypass_isPath,
    pathSet_eq_support_of_isPath hG hp₁, pathSet_eq_support_of_isPath hG hp₂]
  exact fun x hx ↦ (p₁.mem_support_append_iff p₂).mp
    ((p₁.append p₂).support_bypass_subset_support hx)

private noncomputable def rayStep_forking {V : Type*} {G : SimpleGraph V}
    (hinf : ∀ v, (G.neighborSet v).Infinite)
    (w : V) : ∀ k : ℕ, Σ v : V, {p : G.Walk w v // p.IsPath ∧ p.length = k}
  | 0 => ⟨w, .nil, Walk.IsPath.nil, rfl⟩
  | k + 1 =>
    let prev := rayStep_forking hinf w k
    let S := ((hinf prev.1).sdiff prev.2.1.support.finite_toSet).nonempty
    let nxt := Classical.choose S
    have hn : nxt ∈ G.neighborSet prev.1 \ {x | x ∈ prev.2.1.support} :=
      Classical.choose_spec S
    have hadj : G.Adj prev.1 nxt := hn.1
    have hnot : nxt ∉ prev.2.1.support := hn.2
    ⟨nxt, prev.2.1.concat hadj, prev.2.2.1.concat hnot hadj,
      by rw [Walk.length_concat, prev.2.2.2]⟩

private lemma rayStep_succ_forking {V : Type*} {G : SimpleGraph V}
    (hinf : ∀ v, (G.neighborSet v).Infinite) (w : V) (t : ℕ) :
    ∃ hadj : G.Adj (rayStep_forking hinf w t).1 (rayStep_forking hinf w (t + 1)).1,
      (rayStep_forking hinf w (t + 1)).1 ∉ (rayStep_forking hinf w t).2.1.support ∧
      (rayStep_forking hinf w (t + 1)).2.1 = (rayStep_forking hinf w t).2.1.concat hadj :=
  ⟨_, (Classical.choose_spec
    ((hinf (rayStep_forking hinf w t).1).sdiff
      (rayStep_forking hinf w t).2.1.support.finite_toSet).nonempty).2,
    rfl⟩

private lemma exists_ray_of_T_infty_forking {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hinf : ∀ v, (G.neighborSet v).Infinite) (w : V) :
    ∃ ray : ℕ → V, ray 0 = w ∧ ∀ s t : ℕ, s ≤ t → G.edist (ray s) (ray t) = (t - s : ℕ) := by
  let ray : ℕ → V := fun k ↦ (rayStep_forking hinf w k).1
  have hwalk : ∀ s t : ℕ, s ≤ t → ∃ q : G.Walk (ray s) (ray t),
      q.IsPath ∧ q.length = t - s ∧
      ∀ x ∈ q.support, x ∈ (rayStep_forking hinf w t).2.1.support := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base =>
      refine ⟨.nil, Walk.IsPath.nil, by simp, fun x hx ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ (rayStep_forking hinf w s).2.1.end_mem_support
    | @succ t hst ih =>
      obtain ⟨q, hqp, hqlen, hqsub⟩ := ih
      obtain ⟨hadj, hnot, hpath⟩ := rayStep_succ_forking hinf w t
      refine ⟨q.concat hadj, hqp.concat (fun hm ↦ hnot (hqsub _ hm)) hadj,
        by rw [Walk.length_concat, hqlen]; omega, fun x hx ↦ ?_⟩
      rw [hpath, Walk.support_concat, List.mem_append]
      rw [Walk.support_concat, List.mem_append] at hx
      exact hx.elim (fun hxq ↦ Or.inl (hqsub x hxq)) Or.inr
  refine ⟨ray, rfl, fun s t hst ↦ ?_⟩
  obtain ⟨q, hqp, hqlen, _⟩ := hwalk s t hst
  obtain ⟨q', hq'p, hq'len⟩ := q.reachable.exists_path_of_dist
  have hqq' : q = q' :=
    congrArg Subtype.val ((hG.subsingleton_path _ _).elim ⟨q, hqp⟩ ⟨q', hq'p⟩)
  rw [← q.reachable.coe_dist_eq_edist, ← hq'len, ← hqq', hqlen]

private def branchSet {V : Type*} (G : SimpleGraph V) (d w : V) : Set V :=
  {z : V | w ∈ pathSet G d z}

private lemma convClosure_compl_branchSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (d w : V) : convClosure G (branchSet G d w)ᶜ = (branchSet G d w)ᶜ := by
  classical
  refine Subset.antisymm (fun v hv ↦ ?_) (subset_convClosure G _)
  obtain ⟨z₁, hz₁, z₂, hz₂, hv_p⟩ := mem_convClosure_iff.mp hv
  intro hvw
  have hdv : G.edist d v < ⊤ := edist_lt_top_of_mem_pathSet hvw
  have hdz₁ : G.edist z₁ d < ⊤ := by
    obtain ⟨p, _, hv_supp⟩ := mem_pathSet_iff.mp hv_p
    exact lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
      ⟨lt_of_le_of_lt (p.takeUntil v hv_supp).edist_le (ENat.natCast_lt_top _),
        by rwa [SimpleGraph.edist_comm]⟩)
  have hdz₂ : G.edist d z₂ < ⊤ := by
    obtain ⟨p, _, hv_supp⟩ := mem_pathSet_iff.mp hv_p
    exact lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
      ⟨hdv, lt_of_le_of_lt (p.dropUntil v hv_supp).edist_le (ENat.natCast_lt_top _)⟩)
  rcases pathSet_subset_union_of_edist_lt_top_forking hG hdz₁ hdz₂ hv_p with hv₁ | hv₂
  · rw [pathSet_comm] at hv₁
    exact hz₁ (show w ∈ pathSet G d z₁ by
      rw [(pathSet_split_of_mem hG hv₁).2.1]; exact Or.inl hvw)
  · exact hz₂ (show w ∈ pathSet G d z₂ by
      rw [(pathSet_split_of_mem hG hv₂).2.1]; exact Or.inl hvw)

private lemma exists_first_step_of_mem_connClosure_sdiff {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {D : Set V} (hD : convClosure G D = D) {y : V}
    (hy_conn : y ∈ connClosure G D) (hy_not : y ∉ D) :
    ∃ d ∈ D, ∃ w ∉ D, G.Adj d w ∧ pathSet G y d ∩ D = {d} ∧
      y ∈ branchSet G d w ∧ D ⊆ (branchSet G d w)ᶜ := by
  obtain ⟨d₀, hd₀, hyd₀⟩ := mem_connClosure_iff.mp hy_conn
  have hlt : G.edistToSet y D < ⊤ := lt_of_le_of_lt (G.edistToSet_le_of_mem hd₀) hyd₀
  obtain ⟨d, ⟨hdD, hd_min⟩, _⟩ := existsUnique_edist_eq_edistToSet_of_convClosure_eq hG hD hlt
  have hinter := pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hdD hd_min hlt
  have hdy_lt : G.edist d y < ⊤ := by rwa [SimpleGraph.edist_comm, ← hd_min]
  have hdist_pos : 1 ≤ G.dist d y := Nat.pos_of_ne_zero fun h0 ↦ hy_not <| by
    rwa [← edist_eq_zero_iff.mp ((edist_eq_coe_dist_forking hdy_lt).trans (by rw [h0]; rfl))]
  obtain ⟨⟨w, ⟨hw_p, hdw⟩, _⟩, _⟩ :=
    existsUnique_mem_pathSet_edist hG (edist_eq_coe_dist_forking hdy_lt) hdist_pos
  have hadj : G.Adj d w := edist_eq_one_iff_adj.mp hdw
  have hw_not : w ∉ D := fun hwD ↦ by
    have hwd : w = d := Set.mem_singleton_iff.mp
      (hinter.subset ⟨(pathSet_comm G d y).symm ▸ hw_p, hwD⟩)
    exact hadj.ne hwd.symm
  have hsubD : D ⊆ (branchSet G d w)ᶜ := fun z hz hzw ↦
    hw_not (hD ▸ mem_convClosure_iff.mpr ⟨d, hdD, z, hz, hzw⟩)
  exact ⟨d, hdD, w, hw_not, hadj, hinter, hw_p, hsubD⟩

private lemma mem_pathSet_first_step_of_mem_pathSet {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {d w u z : V} (hw : w ∈ pathSet G d u) (hz : z ∈ pathSet G w u) :
    w ∈ pathSet G d z := by
  have hdu : G.edist d u < ⊤ := edist_lt_top_of_mem_pathSet hw
  have hwu : G.edist w u < ⊤ := edist_lt_top_of_mem_pathSet hz
  have hdw : G.edist d w < ⊤ :=
    lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hw).1.symm ▸ hdu)
  have hwz : G.edist w z < ⊤ :=
    lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hz).1.symm ▸ hwu)
  have hdz : G.edist d z < ⊤ :=
    lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hdw, hwz⟩)
  have hzu : G.edist z u < ⊤ :=
    lt_of_le_of_lt le_add_self ((pathSet_split_of_mem hG hz).1.symm ▸ hwu)
  have hs1 := (pathSet_split_of_mem hG hw).1
  have hs2 := (pathSet_split_of_mem hG hz).1
  have hle : G.edist d u ≤ G.edist d z + G.edist z u := G.edist_triangle
  have hge : G.edist d z + G.edist z u ≤ G.edist d w + G.edist w z + G.edist z u :=
    add_le_add G.edist_triangle le_rfl
  rw [add_assoc, hs2, hs1] at hge
  obtain ⟨dw, hdw_c⟩ := ENat.ne_top_iff_exists.mp hdw.ne
  obtain ⟨wu, hwu_c⟩ := ENat.ne_top_iff_exists.mp hwu.ne
  obtain ⟨wz, hwz_c⟩ := ENat.ne_top_iff_exists.mp hwz.ne
  obtain ⟨dz, hdz_c⟩ := ENat.ne_top_iff_exists.mp hdz.ne
  obtain ⟨zu, hzu_c⟩ := ENat.ne_top_iff_exists.mp hzu.ne
  obtain ⟨du, hdu_c⟩ := ENat.ne_top_iff_exists.mp hdu.ne
  have heq : G.edist d z = G.edist d w + G.edist w z := by
    rw [← hdz_c, ← hdw_c, ← hwz_c, ← Nat.cast_add, Nat.cast_inj]
    rw [← hdw_c, ← hwu_c, ← hdu_c, ← Nat.cast_add, Nat.cast_inj] at hs1
    rw [← hwz_c, ← hzu_c, ← hwu_c, ← Nat.cast_add, Nat.cast_inj] at hs2
    rw [← hdz_c, ← hzu_c, ← hdu_c] at hle hge
    norm_cast at hle hge
    omega
  exact (mem_pathSet_iff_edist_add_eq hG hdz).mpr heq.symm

/-- **Steiner-rank invariance under separating extensions**: in an acyclic graph `G` with convex
`C`, if every finite path from `x i` to any `b ∈ B` passes through `C`, then adjoining `B` to `C`
leaves `exactTupleRank` of `x` unchanged. -/
theorem exactTupleRank_union_eq_of_path_inter {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C B : Set V} (hconv : convClosure G C = C) {n : ℕ} (x : Fin n → V)
    (hinter : ∀ i : Fin n, ∀ b ∈ B, G.edist (x i) b < ⊤ → ∃ c ∈ C, c ∈ pathSet G (x i) b) :
    exactTupleRank G (C ∪ B) x = exactTupleRank G C x := by
  have hconn_iff : ∀ i : Fin n, x i ∈ connClosure G (C ∪ B) ↔ x i ∈ connClosure G C := by
    intro i; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨u, hu, hxu⟩ := mem_connClosure_iff.mp h
      rcases hu with huC | huB
      · exact mem_connClosure_iff.mpr ⟨u, huC, hxu⟩
      · obtain ⟨c, hcC, hc_p⟩ := hinter i u huB hxu
        have hxc : G.edist (x i) c < ⊤ := lt_of_le_of_lt le_self_add
          ((pathSet_split_of_mem hG hc_p).1.symm ▸ hxu)
        exact mem_connClosure_iff.mpr ⟨c, hcC, hxc⟩
    · obtain ⟨c, hcC, hxc⟩ := mem_connClosure_iff.mp h
      exact mem_connClosure_iff.mpr ⟨c, Or.inl hcC, hxc⟩
  have hm_eq : nonConnComponentCount G (C ∪ B) x = nonConnComponentCount G C x := by
    let _ := Classical.propDecidable
    rw [nonConnComponentCount_def, nonConnComponentCount_def]
    dsimp only; congr 2; ext i; simp [hconn_iff]
  let R : Set V := Set.range x ∩ connClosure G C
  have hR_eq : Set.range x ∩ connClosure G (C ∪ B) = R := by
    ext v; simp only [R, Set.mem_inter_iff, Set.mem_range]
    exact and_congr_right fun ⟨i, hi⟩ ↦ hi ▸ hconn_iff i
  have hstep1 : ∀ y ∈ convClosure G (C ∪ R) \ C,
      y ∉ convClosure G (C ∪ B) ∧
        ∃ c ∈ C, ∃ w ∉ C, y ∈ branchSet G c w ∧ B ⊆ (branchSet G c w)ᶜ := by
    intro y ⟨hy_conv, hy_notC⟩
    have hy_conn : y ∈ connClosure G C := by
      obtain ⟨u₁, hu₁, u₂, -, hyp⟩ := mem_convClosure_iff.mp hy_conv
      have hyu₁ : G.edist y u₁ < ⊤ := by
        rw [SimpleGraph.edist_comm]
        exact lt_of_le_of_lt le_self_add
          ((pathSet_split_of_mem hG hyp).1.symm ▸ edist_lt_top_of_mem_pathSet hyp)
      have hu₁_conn : u₁ ∈ connClosure G C :=
        hu₁.elim (fun h ↦ mem_connClosure_iff.mpr ⟨u₁, h, by simp⟩) (fun h ↦ h.2)
      exact connClosure_of_edist_lt_top_forking hyu₁ hu₁_conn
    obtain ⟨c, hcC, w, hw_notC, -, -, hy_br, hsubC⟩ :=
      exists_first_step_of_mem_connClosure_sdiff hG hconv hy_conn hy_notC
    have hnot_subR : ¬ R ⊆ (branchSet G c w)ᶜ := fun hsubR ↦ by
      have hsub_all : convClosure G (C ∪ R) ⊆ (branchSet G c w)ᶜ :=
        (convClosure_mono (Set.union_subset hsubC hsubR)).trans
          (convClosure_compl_branchSet hG c w).le
      exact hsub_all hy_conv hy_br
    rw [Set.not_subset] at hnot_subR
    obtain ⟨r, ⟨⟨i, rfl⟩, _⟩, hr_br⟩ := hnot_subR
    have hxi_br : w ∈ pathSet G c (x i) := not_not.mp hr_br
    have hsubB : B ⊆ (branchSet G c w)ᶜ := fun b hbB hb_br ↦ by
      have hcw_lt : G.edist c w < ⊤ :=
        lt_of_le_of_lt le_self_add
          ((pathSet_split_of_mem hG hxi_br).1.symm ▸ edist_lt_top_of_mem_pathSet hxi_br)
      have hw_xi : G.edist w (x i) < ⊤ :=
        lt_of_le_of_lt le_add_self
          ((pathSet_split_of_mem hG hxi_br).1.symm ▸ edist_lt_top_of_mem_pathSet hxi_br)
      have hwb : G.edist w b < ⊤ :=
        lt_of_le_of_lt le_add_self
          ((pathSet_split_of_mem hG hb_br).1.symm ▸ edist_lt_top_of_mem_pathSet hb_br)
      have hxb_lt : G.edist (x i) b < ⊤ := lt_of_le_of_lt G.edist_triangle
        (ENat.add_lt_top.mpr ⟨by rwa [SimpleGraph.edist_comm], hwb⟩)
      obtain ⟨c', hc'C, hc'_p⟩ := hinter i b hbB hxb_lt
      rcases pathSet_subset_union_of_edist_lt_top_forking hG
          (by rwa [SimpleGraph.edist_comm]) hwb hc'_p with hc'_1 | hc'_2
      · rw [pathSet_comm] at hc'_1
        exact hw_notC (hconv ▸ mem_convClosure_iff.mpr
          ⟨c, hcC, c', hc'C, mem_pathSet_first_step_of_mem_pathSet hG hxi_br hc'_1⟩)
      · exact hw_notC (hconv ▸ mem_convClosure_iff.mpr
          ⟨c, hcC, c', hc'C, mem_pathSet_first_step_of_mem_pathSet hG hb_br hc'_2⟩)
    have hsubCB : convClosure G (C ∪ B) ⊆ (branchSet G c w)ᶜ :=
      (convClosure_mono (Set.union_subset hsubC hsubB)).trans
        (convClosure_compl_branchSet hG c w).le
    exact ⟨fun hy_CB ↦ hsubCB hy_CB hy_br, c, hcC, w, hw_notC, hy_br, hsubB⟩
  have hset_eq : convClosure G ((C ∪ B) ∪ R) \ convClosure G (C ∪ B) =
      convClosure G (C ∪ R) \ convClosure G C := by
    ext y; simp only [Set.mem_sdiff]
    refine ⟨fun ⟨hy_CBR, hy_notCB⟩ ↦ ?_, fun ⟨hy_CR, hy_notC⟩ ↦ ?_⟩
    · refine ⟨?_, fun hy_convC ↦ hy_notCB (convClosure_mono Set.subset_union_left hy_convC)⟩
      by_contra hy_notD
      let D : Set V := convClosure G (C ∪ R)
      have hD : convClosure G D = D := convClosure_idem hG _
      have hy_BD : y ∈ convClosure G (B ∪ D) := by
        refine convClosure_mono (fun u hu ↦ ?_) hy_CBR
        rcases hu with (huC | huB) | huR
        · exact Or.inr (subset_convClosure G _ (Or.inl huC))
        · exact Or.inl huB
        · exact Or.inr (subset_convClosure G _ (Or.inr huR))
      obtain ⟨u₁, hu₁, u₂, hu₂, hyp⟩ := mem_convClosure_iff.mp hy_BD
      have hy_connD : y ∈ connClosure G D := by
        by_contra hy_nconnD
        have hu₁B : u₁ ∈ B := hu₁.elim id fun huD ↦ absurd (mem_connClosure_iff.mpr ⟨u₁, huD, by
          rw [SimpleGraph.edist_comm]
          exact lt_of_le_of_lt le_self_add
            ((pathSet_split_of_mem hG hyp).1.symm ▸ edist_lt_top_of_mem_pathSet hyp)⟩)
          hy_nconnD
        have hu₂B : u₂ ∈ B := hu₂.elim id fun huD ↦ absurd (mem_connClosure_iff.mpr ⟨u₂, huD,
          lt_of_le_of_lt le_add_self
            ((pathSet_split_of_mem hG hyp).1.symm ▸ edist_lt_top_of_mem_pathSet hyp)⟩)
          hy_nconnD
        exact hy_notCB (mem_convClosure_iff.mpr ⟨u₁, Or.inr hu₁B, u₂, Or.inr hu₂B, hyp⟩)
      obtain ⟨d, hdD, w, hw_notD, -, hd_inter, hy_br, hsubD⟩ :=
        exists_first_step_of_mem_connClosure_sdiff hG hD hy_connD hy_notD
      have hdy : G.edist d y < ⊤ := edist_lt_top_of_mem_pathSet hy_br
      have hdu₁ : G.edist u₁ d < ⊤ := lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
        ⟨lt_of_le_of_lt le_self_add
          ((pathSet_split_of_mem hG hyp).1.symm ▸ edist_lt_top_of_mem_pathSet hyp),
          by rwa [SimpleGraph.edist_comm]⟩)
      have hdu₂ : G.edist d u₂ < ⊤ := lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
        ⟨hdy, lt_of_le_of_lt le_add_self
          ((pathSet_split_of_mem hG hyp).1.symm ▸ edist_lt_top_of_mem_pathSet hyp)⟩)
      have hexB : ∃ u ∈ B, y ∈ pathSet G d u := by
        rcases pathSet_subset_union_of_edist_lt_top_forking hG hdu₁ hdu₂ hyp with hy₁ | hy₂
        · rw [pathSet_comm] at hy₁
          have hu₁_br : u₁ ∈ branchSet G d w := show w ∈ pathSet G d u₁ by
            rw [(pathSet_split_of_mem hG hy₁).2.1]; exact Or.inl hy_br
          exact ⟨u₁, hu₁.elim id fun h ↦ absurd hu₁_br (hsubD h), hy₁⟩
        · have hu₂_br : u₂ ∈ branchSet G d w := show w ∈ pathSet G d u₂ by
            rw [(pathSet_split_of_mem hG hy₂).2.1]; exact Or.inl hy_br
          exact ⟨u₂, hu₂.elim id fun h ↦ absurd hu₂_br (hsubD h), hy₂⟩
      obtain ⟨u, huB, hy_du⟩ := hexB
      by_cases hdC : d ∈ C
      · exact hy_notCB (mem_convClosure_iff.mpr ⟨d, Or.inl hdC, u, Or.inr huB, hy_du⟩)
      · obtain ⟨-, c, hcC, w₀, -, hd_br0, hsubB0⟩ := hstep1 d ⟨hdD, hdC⟩
        have hwu : w ∈ pathSet G d u := (pathSet_split_of_mem hG hy_du).2.1 ▸ Or.inl hy_br
        have hcd_lt : G.edist c d < ⊤ := edist_lt_top_of_mem_pathSet hd_br0
        have hdu_lt : G.edist d u < ⊤ := edist_lt_top_of_mem_pathSet hy_du
        have hinter_cd_du : pathSet G c d ∩ pathSet G d u ⊆ {d} := by
          intro z ⟨hz_cd, hz_du⟩
          have hzD : z ∈ D := hD ▸ mem_convClosure_iff.mpr
            ⟨c, subset_convClosure G _ (Or.inl hcC), d, hdD, hz_cd⟩
          rcases ((pathSet_split_of_mem hG hwu).2.1 ▸ hz_du :
              z ∈ pathSet G d w ∪ pathSet G w u) with hz_dw | hz_wu
          · have hz_dy : z ∈ pathSet G d y := (pathSet_split_of_mem hG hy_br).2.1 ▸ Or.inl hz_dw
            exact Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp
              (hd_inter.subset ⟨(pathSet_comm G d y).symm ▸ hz_dy, hzD⟩))
          · exact absurd (hD ▸ mem_convClosure_iff.mpr
              ⟨d, hdD, z, hzD, mem_pathSet_first_step_of_mem_pathSet hG hwu hz_wu⟩) hw_notD
        have hcu_eq :=
          (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG hcd_lt hdu_lt hinter_cd_du).2.1
        have hu_br0 : u ∈ branchSet G c w₀ := show w₀ ∈ pathSet G c u by
          rw [hcu_eq]; exact Or.inl hd_br0
        exact hsubB0 huB hu_br0
    · rw [hconv] at hy_notC
      exact ⟨convClosure_mono (Set.union_subset_union_left R Set.subset_union_left) hy_CR,
        (hstep1 y ⟨hy_CR, hy_notC⟩).1⟩
  rw [exactTupleRank_def, exactTupleRank_def, hm_eq, connSteinerRank_def, connSteinerRank_def,
    hR_eq, hset_eq]

/-! ## Section 3: Proposition 3.14 — Combinatorial Characterization of Non-Forking -/

private lemma avoidBranchSphere_step_of_convClosure {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : Set V} (hconv : convClosure G C = C) {c v b : V} {ℓ : ℕ}
    (hc : c ∈ C) (hadj : G.Adj c v) (hv : v ∉ C) (hb : b ∈ G.avoidBranchSphere v ℓ {c}) :
    G.edist b c = (ℓ + 1 : ℕ) ∧ pathSet G b c ∩ C = {c} ∧ v ∈ pathSet G c b := by
  obtain ⟨-, q, hq, hqlen, hq_avoid⟩ := mem_avoidBranchSphere_iff.mp hb
  have hc_not_q : c ∉ q.support := fun hm ↦ hadj.ne (hq_avoid c hm rfl)
  let q' : G.Walk c b := Walk.cons hadj q
  have hq' : q'.IsPath := hq.cons hc_not_q
  have hq'len : q'.length = ℓ + 1 := by simp [q', hqlen]
  have hcb : G.edist c b = (ℓ + 1 : ℕ) := by
    obtain ⟨p, hp, hplen⟩ := q'.reachable.exists_path_of_dist
    have hpq : p = q' :=
      congrArg Subtype.val ((hG.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q', hq'⟩)
    rw [← q'.reachable.coe_dist_eq_edist, ← hplen, hpq, hq'len]
  refine ⟨by rwa [SimpleGraph.edist_comm], ?_,
    mem_pathSet_iff.mpr ⟨q', hq', by simp [q']⟩⟩
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz_p, hzC⟩ ↦ ?_, fun hzc ↦ by
    subst hzc
    exact ⟨right_mem_pathSet_of_edist_lt_top
      (by rw [SimpleGraph.edist_comm, hcb]; exact ENat.natCast_lt_top _), hc⟩⟩
  rw [pathSet_comm, pathSet_eq_support_of_isPath hG hq'] at hz_p
  simp only [Set.mem_ofPred_eq, q', Walk.support_cons, List.mem_cons] at hz_p
  rcases hz_p with rfl | hz_q
  · rfl
  · classical
    let q₁ := q.takeUntil z hz_q
    have hc_not_q₁ : c ∉ q₁.support :=
      fun hm ↦ hc_not_q (q.support_takeUntil_subset_support hz_q hm)
    have hv_cz : v ∈ pathSet G c z := mem_pathSet_iff.mpr
      ⟨Walk.cons hadj q₁, (hq.takeUntil hz_q).cons hc_not_q₁, by simp⟩
    exact absurd (hconv ▸ mem_convClosure_iff.mpr ⟨c, hc, z, hzC, hv_cz⟩) hv

private lemma not_nonForkingSets_of_dividesOver {V : Type*} (G : SimpleGraph V)
    {A C B : Set V} {n d : ℕ} {a : Fin n → V} (ha : ∀ i, a i ∈ A)
    {φ : Language.graph.Formula (Fin n ⊕ Fin d)} {u : Fin d → V} (hu : ∀ j, u j ∈ C ∪ B)
    (hreal : @Formula.Realize Language.graph V G.structure _ φ (Sum.elim a u))
    (hdiv : let _ := G.structure; φ.DividesOver V C u) :
    ¬ (let _ := G.structure; NonForkingSets Language.graph A C B) := by
  let _ := G.structure
  intro hnf
  rw [nonForkingSets_iff] at hnf
  let ψ : Language.graph[[(C ∪ B : Set V)]].Formula (Fin n) :=
    BoundedFormula.constantsVarsEquiv.symm
      (φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl ⟨u j, hu j⟩))
  have hψ_real : ∀ w : Fin n → V, ψ.Realize w ↔ φ.Realize (Sum.elim w u) := fun w ↦ by
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    dsimp only [ψ]
    rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))
  have hfork : (ψ.toAmbient).ForksOver C :=
    (hdiv.forksOver_instParam).of_imp fun w hw ↦ by
      rw [Formula.realize_instParam]
      rw [Formula.realize_toAmbient, hψ_real] at hw
      exact hw
  exact hnf n a ha ψ ((hψ_real a).mpr hreal) hfork

private lemma path_inter_of_nonForkingSets_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) {A B C : Set V}
    (hC : let _ := Sg; Language.graph.acl V C = C)
    (hseq : ∀ c ∈ C, ∃ w : ℕ → V, Function.Injective w ∧ ∀ i, G.Adj c (w i) ∧ w i ∉ C)
    (hnf : let _ := Sg; NonForkingSets Language.graph A C B) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support := by
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  have hconvC : convClosure G C = C := (acl_eq_convClosure_T_infty G C).symm.trans hC
  intro a ha b hb p hp
  by_contra hnoC; push Not at hnoC
  have hp_empty : pathSet G a b ∩ C = ∅ := by
    rw [pathSet_eq_support_of_isPath hG hp]
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hzp, hzC⟩ ↦ hnoC z hzC hzp
  have hab_lt : G.edist a b < ⊤ := p.edist_le.trans_lt (ENat.natCast_lt_top p.length)
  by_cases ha_conn : a ∈ connClosure G C
  · obtain ⟨a₀, ha₀, haa₀⟩ := mem_connClosure_iff.mp ha_conn
    have hlt_aC : G.edistToSet a C < ⊤ := lt_of_le_of_lt (G.edistToSet_le_of_mem ha₀) haa₀
    obtain ⟨c, ⟨hcC, hc_min⟩, _⟩ :=
      existsUnique_edist_eq_edistToSet_of_convClosure_eq hG hconvC hlt_aC
    have hac_lt : G.edist a c < ⊤ := by rwa [← hc_min]
    have hinter_ac : pathSet G a c ∩ C = {c} :=
      pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hcC hc_min hlt_aC
    have hlt_c_ab : G.edistToSet c (pathSet G a b) < ⊤ :=
      lt_of_le_of_lt (G.edistToSet_le_of_mem (left_mem_pathSet_of_edist_lt_top hab_lt))
        (by rwa [SimpleGraph.edist_comm])
    obtain ⟨e, ⟨he_ab, he_min⟩, _⟩ :=
      existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_pathSet hG a b) hlt_c_ab
    have hinter_ce_ab : pathSet G c e ∩ pathSet G a b = {e} :=
      pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG he_ab he_min hlt_c_ab
    have hce_lt : G.edist c e < ⊤ := by rwa [← he_min]
    have hadd_e := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a b)
      he_ab hce_lt hinter_ce_ab
    have hbc_lt : G.edist b c < ⊤ :=
      lt_of_le_of_lt (G.edist_triangle : G.edist b c ≤ G.edist b a + G.edist a c)
        (ENat.add_lt_top.mpr ⟨by rwa [SimpleGraph.edist_comm], hac_lt⟩)
    have he_ac : e ∈ pathSet G a c := (mem_pathSet_iff_edist_add_eq hG hac_lt).mpr <| by
      have h1 := hadd_e a (left_mem_pathSet_of_edist_lt_top hab_lt)
      rw [@SimpleGraph.edist_comm _ G c a, @SimpleGraph.edist_comm _ G c e,
        @SimpleGraph.edist_comm _ G e a, add_comm] at h1
      exact h1.symm
    have he_bc : e ∈ pathSet G b c := (mem_pathSet_iff_edist_add_eq hG hbc_lt).mpr <| by
      have h1 := hadd_e b (right_mem_pathSet_of_edist_lt_top hab_lt)
      rw [@SimpleGraph.edist_comm _ G c b, @SimpleGraph.edist_comm _ G c e,
        @SimpleGraph.edist_comm _ G e b, add_comm] at h1
      exact h1.symm
    have he_notC : e ∉ C := fun heC ↦
      Set.notMem_empty e (hp_empty ▸ ⟨he_ab, heC⟩)
    have hinter_bc : pathSet G b c ∩ C = {c} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_bc, hzC⟩ ↦ ?_, fun hzc ↦ by
        subst hzc; exact ⟨right_mem_pathSet_of_edist_lt_top hbc_lt, hcC⟩⟩
      rcases ((pathSet_split_of_mem hG he_bc).2.1 ▸ hz_bc :
          z ∈ pathSet G b e ∪ pathSet G e c) with hz_be | hz_ec
      · have hz_ab : z ∈ pathSet G a b := by
          rw [(pathSet_split_of_mem hG he_ab).2.1, pathSet_comm G e b]; exact Or.inr hz_be
        exact False.elim (Set.notMem_empty z (hp_empty ▸ ⟨hz_ab, hzC⟩))
      · have hz_ac : z ∈ pathSet G a c := (pathSet_split_of_mem hG he_ac).2.1 ▸ Or.inr hz_ec
        exact Set.mem_singleton_iff.mp (hinter_ac.subset ⟨hz_ac, hzC⟩)
    let k₁ := G.dist a e; let r := G.dist e b; let s := G.dist e c
    have hae_lt : G.edist a e < ⊤ :=
      lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG he_ab).1.symm ▸ hab_lt)
    have heb_lt : G.edist e b < ⊤ :=
      lt_of_le_of_lt le_add_self ((pathSet_split_of_mem hG he_ab).1.symm ▸ hab_lt)
    have hec_lt : G.edist e c < ⊤ := by rwa [SimpleGraph.edist_comm]
    have hae_eq : G.edist a e = k₁ := edist_eq_coe_dist_forking hae_lt
    have heb_eq : G.edist e b = r := edist_eq_coe_dist_forking heb_lt
    have hec_eq : G.edist e c = s := edist_eq_coe_dist_forking hec_lt
    have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦ he_notC <| by
      rwa [edist_eq_zero_iff.mp (hec_eq.trans (by rw [hs0]; rfl))]
    have hab_eq : G.edist a b = (k₁ + r : ℕ) := by
      rw [← (pathSet_split_of_mem hG he_ab).1, hae_eq, heb_eq, Nat.cast_add]
    have hac_eq : G.edist a c = (k₁ + s : ℕ) := by
      rw [← (pathSet_split_of_mem hG he_ac).1, hae_eq, hec_eq, Nat.cast_add]
    have hbc_eq : G.edist b c = (r + s : ℕ) := by
      rw [← (pathSet_split_of_mem hG he_bc).1, @SimpleGraph.edist_comm _ G b e, heb_eq, hec_eq,
        Nat.cast_add]
    obtain ⟨w_seq, hw_inj, hw_prop⟩ := hseq c hcC
    have hb_seq : ∀ i : ℕ, ∃ b_i : V, G.edist b_i c = (r + s : ℕ) ∧
        pathSet G b_i c ∩ C = {c} ∧ w_seq i ∈ pathSet G c b_i := fun i ↦ by
      obtain ⟨b_i, hb_i⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf
        (Set.finite_singleton c) (w_seq i) (r + s - 1)
      have hstep := avoidBranchSphere_step_of_convClosure hG hconvC hcC
        (hw_prop i).1 (hw_prop i).2 hb_i
      rw [show r + s - 1 + 1 = r + s by omega] at hstep
      exact ⟨b_i, hstep⟩
    choose b_seq hb_seq using hb_seq
    have hadd_b := edist_eq_add_of_pathSet_inter_eq_singleton hG hconvC hcC hbc_lt hinter_bc
    let φ : Language.graph.Formula (Fin 1 ⊕ Fin 2) :=
      graphDistFormula (k₁ + r) (.inl 0) (.inr 0) ⊓
        graphDistFormula (k₁ + s) (.inl 0) (.inr 1)
    refine not_nonForkingSets_of_dividesOver G (a := ![a]) (φ := φ)
      (fun i ↦ by fin_cases i; exact ha)
      (u := ![b, c]) (fun j ↦ by fin_cases j; exacts [Or.inr hb, Or.inl hcC]) ?_ ?_ hnf
    · simp only [φ, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hab_eq, hac_eq⟩
    · refine Formula.dividesOver_iff.mpr ⟨2, le_rfl, fun i ↦ ![b_seq i, c], fun i ↦ ?_, ?_⟩
      · refine sameTupleTypeOver_of_edist_eq G rfl hM C (fun j₁ j₂ ↦ ?_) (fun j z hzC ↦ ?_)
        · fin_cases j₁ <;> fin_cases j₂ <;> dsimp only
          · simp [SimpleGraph.edist_self]
          · exact (hb_seq i).1.trans hbc_eq.symm
          · change G.edist c (b_seq i) = G.edist c b
            rw [@SimpleGraph.edist_comm _ G c (b_seq i), (hb_seq i).1,
              @SimpleGraph.edist_comm _ G c b, hbc_eq]
          · simp [SimpleGraph.edist_self]
        · fin_cases j <;> dsimp only
          · change G.edist (b_seq i) z = G.edist b z
            have hbi_lt : G.edist (b_seq i) c < ⊤ :=
              (hb_seq i).1 ▸ ENat.natCast_lt_top (r + s)
            rw [edist_eq_add_of_pathSet_inter_eq_singleton hG hconvC hcC hbi_lt (hb_seq i).2.1
              z hzC, hadd_b z hzC, (hb_seq i).1, hbc_eq]
          · rfl
      · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨x, hx⟩
        obtain ⟨i₁, i₂, hine, rfl⟩ := Finset.card_eq_two.mp hJ
        have h1 := hx i₁ (Finset.mem_insert_self _ _)
        have h2 := hx i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [φ, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
        have hmem_cx : ∀ i : ℕ, G.edist (x 0) (b_seq i) = (k₁ + r : ℕ) →
            G.edist (x 0) c = (k₁ + s : ℕ) → w_seq i ∈ pathSet G c (x 0) := by
          intro i hxb hxc
          obtain ⟨eᵢ, ⟨heᵢ_p, -, heᵢ_ec, heᵢ_iff⟩, _⟩ := exists_center_in_pathSet_of_bounds hG
            (hb_seq i).1 (by omega : k₁ + r ≤ (k₁ + s) + (r + s))
            (by omega : k₁ + s ≤ (k₁ + r) + (r + s))
            (by omega : r + s ≤ (k₁ + r) + (k₁ + s)) ⟨k₁, by omega⟩
          have hℓ : (k₁ + r + (k₁ + s) - (r + s)) / 2 = k₁ := by omega
          rw [hℓ] at heᵢ_ec heᵢ_iff
          have hxe_p := (heᵢ_iff (x 0)).mp ⟨hxb, hxc⟩
          have hcx_lt : G.edist c (x 0) < ⊤ := by
            rw [SimpleGraph.edist_comm, hxc]; exact ENat.natCast_lt_top _
          have heᵢ_cx : eᵢ ∈ pathSet G c (x 0) :=
            (mem_pathSet_iff_edist_add_eq hG hcx_lt).mpr <| by
              have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG
                (convClosure_pathSet hG (b_seq i) c) heᵢ_p (hxe_p.1 ▸ ENat.natCast_lt_top k₁)
                hxe_p.2 c (right_mem_pathSet_of_edist_lt_top
                  ((hb_seq i).1 ▸ ENat.natCast_lt_top _))
              rw [@SimpleGraph.edist_comm _ G c (x 0), hadd, @SimpleGraph.edist_comm _ G (x 0) eᵢ,
                @SimpleGraph.edist_comm _ G c eᵢ, add_comm]
          have hw_ceᵢ : w_seq i ∈ pathSet G c eᵢ := by
            have heᵢ_cb : eᵢ ∈ pathSet G c (b_seq i) := pathSet_comm G (b_seq i) c ▸ heᵢ_p
            rcases ((pathSet_split_of_mem hG heᵢ_cb).2.1 ▸ (hb_seq i).2.2 :
                w_seq i ∈ pathSet G c eᵢ ∪ pathSet G eᵢ (b_seq i)) with hw1 | hw2
            · exact hw1
            · have hcb_split := (pathSet_split_of_mem hG (hb_seq i).2.2).1
              have hew_split := (pathSet_split_of_mem hG hw2).1
              have hcw : G.edist c (w_seq i) = 1 := edist_eq_one_iff_adj.mpr (hw_prop i).1
              have hce_s : G.edist c eᵢ = s := by
                rwa [SimpleGraph.edist_comm, show k₁ + s - k₁ = s by omega] at heᵢ_ec
              have heb_r : G.edist eᵢ (b_seq i) = r := by
                have hsp := (pathSet_split_of_mem hG heᵢ_cb).1
                rw [hce_s, @SimpleGraph.edist_comm _ G c (b_seq i), (hb_seq i).1] at hsp
                have heb_lt : G.edist eᵢ (b_seq i) < ⊤ :=
                  lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.natCast_lt_top _)
                obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp heb_lt.ne
                rw [← hd', ← Nat.cast_add, Nat.cast_inj] at hsp
                exact hd'.symm.trans (congrArg Nat.cast (by omega))
              rw [hcw, @SimpleGraph.edist_comm _ G c (b_seq i), (hb_seq i).1] at hcb_split
              rw [heb_r] at hew_split
              have hwb_lt : G.edist (w_seq i) (b_seq i) < ⊤ :=
                lt_of_le_of_lt le_add_self (hcb_split.symm ▸ ENat.natCast_lt_top _)
              have hew_lt : G.edist eᵢ (w_seq i) < ⊤ :=
                lt_of_le_of_lt le_self_add (hew_split.symm ▸ ENat.natCast_lt_top r)
              obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp hwb_lt.ne
              obtain ⟨d₂, hd₂⟩ := ENat.ne_top_iff_exists.mp hew_lt.ne
              rw [← hd₁, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hcb_split
              rw [← hd₁, ← hd₂, ← Nat.cast_add, Nat.cast_inj] at hew_split
              have hd₂0 : d₂ = 0 := by omega
              have hwe : w_seq i = eᵢ :=
                (edist_eq_zero_iff.mp (hd₂.symm.trans (by rw [hd₂0, Nat.cast_zero]))).symm
              rw [hwe]; exact right_mem_pathSet_of_edist_lt_top (hce_s ▸ ENat.natCast_lt_top s)
          exact (pathSet_split_of_mem hG heᵢ_cx).2.1 ▸ Or.inl hw_ceᵢ
        exact hine (hw_inj (first_step_unique_in_pathSet_local hG (hw_prop i₁).1 (hw_prop i₂).1
          (hmem_cx i₁ h1.1 h1.2) (hmem_cx i₂ h2.1 h2.2)))
  · have hb_not_conn : b ∉ connClosure G C := fun hb_c ↦
      ha_conn (connClosure_of_edist_lt_top_forking hab_lt hb_c)
    let m := G.dist a b
    have hab_eq : G.edist a b = m := edist_eq_coe_dist_forking hab_lt
    obtain ⟨ray, hray0, hray_ed⟩ := exists_ray_of_T_infty_forking hG hinf b
    let b_seq : ℕ → V := fun i ↦ ray ((2 * m + 1) * i)
    have hb_top : ∀ u ∈ C, G.edist b u = ⊤ := fun u hu ↦
      eq_top_iff.mpr (not_lt.mp fun hlt ↦ hb_not_conn (mem_connClosure_iff.mpr ⟨u, hu, hlt⟩))
    have hbi_top : ∀ i : ℕ, ∀ u ∈ C, G.edist (b_seq i) u = ⊤ := fun i u hu ↦ by
      by_contra hne
      have hbi_u : G.edist (b_seq i) u < ⊤ := lt_top_iff_ne_top.mpr hne
      have hbbi : G.edist b (b_seq i) < ⊤ := by
        rw [← hray0, hray_ed 0 ((2 * m + 1) * i) (Nat.zero_le _)]
        exact ENat.natCast_lt_top _
      exact (lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hbbi, hbi_u⟩)).ne (hb_top u hu)
    let φ : Language.graph.Formula (Fin 1 ⊕ Fin 1) := graphDistFormula m (.inl 0) (.inr 0)
    refine not_nonForkingSets_of_dividesOver G (a := ![a]) (φ := φ)
      (fun i ↦ by fin_cases i; exact ha) (u := ![b])
      (fun j ↦ Or.inr (by rw [Subsingleton.elim j 0]; exact hb)) ?_ ?_ hnf
    · simp only [φ, realize_graphDistFormula_iff_edist_eq, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero]; exact hab_eq
    · refine Formula.dividesOver_iff.mpr ⟨2, le_rfl, fun i ↦ ![b_seq i], fun i ↦ ?_, ?_⟩
      · refine sameTupleTypeOver_of_edist_eq G rfl hM C (fun j₁ j₂ ↦ by
            rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0]; simp [SimpleGraph.edist_self])
          fun j u hu ↦ by
            rw [Subsingleton.elim j 0]; exact (hbi_top i u hu).trans (hb_top u hu).symm
      · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨x, hx⟩
        obtain ⟨i₁, i₂, hine, rfl⟩ := Finset.card_eq_two.mp hJ
        have h1 := hx i₁ (Finset.mem_insert_self _ _)
        have h2 := hx i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [φ, realize_graphDistFormula_iff_edist_eq, Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero] at h1 h2
        have htri : G.edist (b_seq i₁) (b_seq i₂) ≤ (2 * m : ℕ) := by
          have htri' : G.edist (b_seq i₁) (b_seq i₂) ≤
              G.edist (b_seq i₁) (x 0) + G.edist (x 0) (b_seq i₂) := G.edist_triangle
          rwa [@SimpleGraph.edist_comm _ G (b_seq i₁) (x 0), h1, h2,
            ← Nat.cast_add, ← two_mul] at htri'
        rcases lt_or_gt_of_ne hine with hlt | hlt
        · rw [hray_ed _ _ (Nat.mul_le_mul_left _ hlt.le), Nat.cast_le,
            ← Nat.mul_sub_left_distrib] at htri
          nlinarith [show 1 ≤ i₂ - i₁ by omega]
        · rw [@SimpleGraph.edist_comm _ G (b_seq i₁) (b_seq i₂),
            hray_ed _ _ (Nat.mul_le_mul_left _ hlt.le), Nat.cast_le,
            ← Nat.mul_sub_left_distrib] at htri
          nlinarith [show 1 ≤ i₁ - i₂ by omega]

private lemma exists_seq_adj_notMem_of_finite {V : Type*} {G : SimpleGraph V}
    (hinf : ∀ v, (G.neighborSet v).Infinite) {C : Set V} (hC : C.Finite) :
    ∀ c ∈ C, ∃ w : ℕ → V, Function.Injective w ∧ ∀ i, G.Adj c (w i) ∧ w i ∉ C := fun c _ ↦ by
  let emb := ((hinf c).sdiff hC).natEmbedding
  exact ⟨fun i ↦ (emb i).1, fun _ _ h ↦ emb.injective (Subtype.ext h), fun i ↦ (emb i).2⟩

private lemma exists_seq_adj_notMem_of_saturated {V : Type*} (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hinf : ∀ v, (G.neighborSet v).Infinite) {κ : Cardinal.{_}}
    (hSat : let _ := Sg; Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {C : Set V} (hC_card : #C < κ) :
    ∀ c ∈ C, ∃ w : ℕ → V, Function.Injective w ∧ ∀ i, G.Adj c (w i) ∧ w i ∉ C := by
  classical
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  intro c _
  have hstep : ∀ S : Finset V, ∃ v : V, G.Adj c v ∧ v ∉ C ∧ v ∉ S := fun S ↦ by
    let CS : Set V := C ∪ (S : Set V)
    let P : Set V := insert c CS
    have hS_card : #(S : Set V) < κ :=
      (Cardinal.lt_aleph0_of_finite ↥(S : Set V)).trans_le hκ
    have hCS_card : #CS < κ :=
      (Cardinal.mk_union_le C (S : Set V)).trans_lt (Cardinal.add_lt_of_lt hκ hC_card hS_card)
    have hP_card : #P < κ :=
      Cardinal.mk_insert_le.trans_lt (Cardinal.add_one_lt_of_lt hκ hCS_card)
    let cP : ↥P := ⟨c, Set.mem_insert c _⟩
    let adjF : Language.graph[[P]].Formula Unit :=
      Relations.formula₂ (L := Language.graph[[P]]) (Sum.inl adj)
        (Language.graph.con cP).term (Term.var ())
    let neF : ↥CS → Language.graph[[P]].Formula Unit := fun u ↦
      ∼(Term.equal (Term.var ())
        (Language.graph.con ⟨u.1, Set.mem_insert_of_mem c u.2⟩).term)
    let Φ : Set (Language.graph[[P]].Formula Unit) := insert adjF (Set.range neF)
    have hfin : ∀ Δ : Finset (Language.graph[[P]].Formula Unit),
        (Δ : Set (Language.graph[[P]].Formula Unit)) ⊆ Φ →
        ∃ d : V, ∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d) := fun Δ hΔ ↦ by
      let Δ' : Finset (Language.graph[[P]].Formula Unit) := Δ.erase adjF
      have hex : ∀ ψ ∈ Δ', ∃ u : ↥CS, neF u = ψ := fun ψ hψ ↦ by
        rcases hΔ (Finset.mem_of_mem_erase hψ) with h_eq | ⟨u, hu⟩
        · exact absurd h_eq (Finset.ne_of_mem_erase hψ)
        · exact ⟨u, hu⟩
      let bad : Finset V := Δ'.attach.image fun ψ ↦ (Classical.choose (hex ψ.1 ψ.2)).1
      obtain ⟨d, hd_mem, hd_not⟩ := ((hinf c).sdiff bad.finite_toSet).nonempty
      refine ⟨d, fun ψ hψ ↦ ?_⟩
      by_cases hadj_eq : ψ = adjF
      · subst hadj_eq
        change G.Adj c d
        exact hd_mem
      · let ψ' : ↥Δ' := ⟨ψ, Finset.mem_erase.mpr ⟨hadj_eq, hψ⟩⟩
        have hu : neF (Classical.choose (hex ψ'.1 ψ'.2)) = ψ :=
          Classical.choose_spec (hex ψ'.1 ψ'.2)
        rw [← hu]
        simp only [neF, Formula.realize_not, Formula.realize_equal, Term.realize_var,
          Term.realize_constants]
        intro hdeq
        exact hd_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨ψ', Finset.mem_attach _ _, hdeq.symm⟩))
    obtain ⟨v, hv⟩ := hSat P hP_card Φ hfin
    refine ⟨v, ?_, fun hvC ↦ ?_, fun hvS ↦ ?_⟩
    · exact (hv adjF (Set.mem_insert _ _) : G.Adj c v)
    · have hne := hv (neF ⟨v, Or.inl hvC⟩) (Set.mem_insert_of_mem _ ⟨_, rfl⟩)
      simp only [neF, Formula.realize_not, Formula.realize_equal, Term.realize_var,
        Term.realize_constants] at hne
      exact hne rfl
    · have hne := hv (neF ⟨v, Or.inr hvS⟩) (Set.mem_insert_of_mem _ ⟨_, rfl⟩)
      simp only [neF, Formula.realize_not, Formula.realize_equal, Term.realize_var,
        Term.realize_constants] at hne
      exact hne rfl
  let seqPrefix : ∀ n : ℕ, Fin n → V :=
    Nat.rec (fun i ↦ i.elim0) fun n prev ↦
      Fin.snoc prev (Classical.choose (hstep (Finset.univ.image prev)))
  have hprop : ∀ n : ℕ, (∀ i : Fin n, G.Adj c (seqPrefix n i) ∧ seqPrefix n i ∉ C) ∧
      Function.Injective (seqPrefix n) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ n ih =>
      have hv := Classical.choose_spec (hstep (Finset.univ.image (seqPrefix n)))
      refine ⟨fun i ↦ Fin.lastCases
          (by simpa [seqPrefix] using And.intro hv.1 hv.2.1)
          (fun j ↦ by simpa [seqPrefix] using ih.1 j) i, fun i j hij ↦ ?_⟩
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j₀ =>
          simp only [seqPrefix, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hv.2.2 (hij ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
      | cast i₀ =>
        induction j using Fin.lastCases with
        | last =>
          simp only [seqPrefix, Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hv.2.2 (hij.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
        | cast j₀ =>
          simp only [seqPrefix, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (ih.2 hij)
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      seqPrefix n (Fin.castLE hmn j) = seqPrefix m j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      exact fun j ↦ (Fin.snoc_castSucc _ _ (Fin.castLE hmk j)).trans (ih j)
  let w : ℕ → V := fun i ↦ seqPrefix (i + 1) (Fin.last i)
  refine ⟨w, fun i j hij ↦ ?_, fun i ↦ (hprop (i + 1)).1 (Fin.last i)⟩
  wlog hlt : i < j generalizing i j with H
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (H j i hij.symm hgt).symm
  have h1 : w i = seqPrefix (j + 1) ⟨i, by omega⟩ :=
    (hcoh (by omega : i + 1 ≤ j + 1) (Fin.last i)).symm
  have h2 : w j = seqPrefix (j + 1) (Fin.last j) := rfl
  have heq : (⟨i, by omega⟩ : Fin (j + 1)) = Fin.last j :=
    (hprop (j + 1)).2 (h1.symm.trans (hij.trans h2))
  have hval := congrArg Fin.val heq
  dsimp only [Fin.val_last] at hval; omega

private lemma nonForkingSets_of_path_inter_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) {A B C : Set V}
    (hC : let _ := Sg; Language.graph.acl V C = C)
    (hpath : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support) :
    let _ := Sg; NonForkingSets Language.graph A C B := by
  classical
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  rw [nonForkingSets_iff]; intro n a ha ψ hψ_real hψ_fork
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have _ : Infinite V := Infinite.of_injective
    (fun k ↦ (Set.Infinite.natEmbedding _ (hinf v₀) k).1)
    fun _ _ h ↦ (Set.Infinite.natEmbedding _ (hinf v₀)).injective (Subtype.ext h)
  obtain ⟨N, sN, e, hsat, -⟩ :=
    Language.exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk Language.graph V
  let _ := sN
  let κ : Cardinal.{_} := Order.succ (Cardinal.lift.{0} #V)
  have hSatN : Language.graph.IsTypeSaturated N κ := IsTypeSaturated.of_isLambdaSaturated hsat
  have hκ : ℵ₀ ≤ κ := by
    dsimp only [κ]; rw [Cardinal.lift_id']
    exact (Cardinal.aleph0_le_mk V).trans (Order.le_succ #V)
  have _ : Nonempty N := e.nonempty_iff.mpr inferInstance
  have hMN : N ⊨ T_infty := (Theory.model_iff _).mpr fun σ hσ ↦
    (e.map_sentence σ).mp (hM.realize_of_mem σ hσ)
  obtain ⟨G_N, hGN⟩ := structure_eq_fromRel_of_model_simpleGraph
    (hMN.mono (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  subst hGN
  let _ : Language.graph.Structure N := G_N.structure
  have hGN_acyc : G_N.IsAcyclic := ((model_T_infty_iff G_N).mp hMN).1
  let φ₀ : Language.graph.Formula (↥(C ∪ B) ⊕ Fin n) := BoundedFormula.constantsVarsEquiv ψ
  let S : Finset ↥(C ∪ B) := φ₀.freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
  let C₀ : Finset V := (S.image Subtype.val).filter (· ∈ C)
  let B₀ : Finset V := (S.image Subtype.val).filter (· ∉ C)
  have hB₀_sub : (B₀ : Set V) ⊆ B := fun b hb ↦ by
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    rcases Finset.mem_image.mp hb'.1 with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu.resolve_left hb'.2
  have hex_c : ∀ p : Fin n × ↥B₀, G.edist (a p.1) p.2.1 < ⊤ →
      ∃ c ∈ C, c ∈ pathSet G (a p.1) p.2.1 := fun p hlt ↦ by
    obtain ⟨q, hq, _⟩ := existsUnique_isPath_of_edist_lt_top hG hlt
    obtain ⟨c, hcC, hcq⟩ := hpath (a p.1) (ha p.1) p.2.1 (hB₀_sub p.2.2) q hq
    exact ⟨c, hcC, mem_pathSet_iff.mpr ⟨q, hq, hcq⟩⟩
  let C_extra : Finset V := (Finset.univ : Finset (Fin n × ↥B₀)).biUnion fun p ↦
    if h : G.edist (a p.1) p.2.1 < ⊤ then {Classical.choose (hex_c p h)} else ∅
  let C_fin : Set V := (C₀ : Set V) ∪ (C_extra : Set V)
  have hC_fin_sub : C_fin ⊆ C := Set.union_subset
    (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
    fun c hc ↦ by
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hc) with ⟨p, -, hp⟩
      split_ifs at hp with hlt
      · rw [Finset.mem_singleton] at hp; exact hp ▸ (Classical.choose_spec (hex_c p hlt)).1
      · simp at hp
  have hC_fin_finite : C_fin.Finite := C₀.finite_toSet.union C_extra.finite_toSet
  let C₁ : Set N := convClosure G_N (e '' C_fin)
  let B₁ : Set N := e '' (B₀ : Set V)
  let C₁' : Set N := C₁ ∪ B₁
  have hC₁_fin : C₁.Finite := finite_convClosure hGN_acyc (hC_fin_finite.image e)
  have hB₁_fin : B₁.Finite := B₀.finite_toSet.image e
  have hC₁'_fin : C₁'.Finite := hC₁_fin.union hB₁_fin
  have hC₁_card : #C₁ < κ := by
    have : Finite ↥C₁ := hC₁_fin.to_subtype; exact (Cardinal.lt_aleph0_of_finite ↥C₁).trans_le hκ
  have hC₁'_card : #C₁' < κ := by
    have : Finite ↥C₁' := hC₁'_fin.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥C₁').trans_le hκ
  have hC₁_sub : C₁ ⊆ e '' C := by
    have heC_conv : convClosure G_N (e '' C) = e '' C := by
      rw [← acl_eq_convClosure_T_infty G_N (e '' C), e.image_acl C, hC]
    exact (convClosure_mono (Set.image_mono hC_fin_sub)).trans heC_conv.le
  have hS_mem : ∀ u ∈ S, e u.1 ∈ C₁' := fun u hu ↦ by
    by_cases huC : u.1 ∈ C
    · exact Or.inl (subset_convClosure G_N _ ⟨u.1, Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val hu, huC⟩), rfl⟩)
    · exact Or.inr ⟨u.1, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem Subtype.val hu, huC⟩, rfl⟩
  have he_edist : ∀ {x y : V} {k : ℕ}, G.edist x y = k → G_N.edist (e x) (e y) = k := by
    intro x y k hed
    have hrealV : @Formula.Realize Language.graph V G.structure _
        (graphDistFormula k (0 : Fin 2) 1) ![x, y] :=
      (realize_graphDistFormula_iff_edist_eq G k (0 : Fin 2) 1 ![x, y]).mpr hed
    have hrealN := (e.map_formula (graphDistFormula k (0 : Fin 2) 1) ![x, y]).mpr hrealV
    have hcomp : e ∘ ![x, y] = ![e x, e y] := by ext i; fin_cases i <;> rfl
    rw [hcomp] at hrealN
    exact (realize_graphDistFormula_iff_edist_eq G_N k (0 : Fin 2) 1 ![e x, e y]).mp hrealN
  have hinter_N : ∀ i : Fin n, ∀ b₁ ∈ B₁, G_N.edist (e (a i)) b₁ < ⊤ →
      ∃ c₁ ∈ C₁, c₁ ∈ pathSet G_N (e (a i)) b₁ := by
    rintro i _ ⟨b₀, hb₀, rfl⟩ hlt_N
    have hlt_V : G.edist (a i) b₀ < ⊤ := by
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt_N.ne
      have hreal_N : @Formula.Realize Language.graph N G_N.structure _
          (graphDistFormula d (0 : Fin 2) 1) (e ∘ ![a i, b₀]) := by
        have hcomp : e ∘ ![a i, b₀] = ![e (a i), e b₀] := by ext j; fin_cases j <;> rfl
        rw [hcomp, realize_graphDistFormula_iff_edist_eq]; exact hd.symm
      have hed_V : G.edist (a i) b₀ = d :=
        (realize_graphDistFormula_iff_edist_eq G d (0 : Fin 2) 1 ![a i, b₀]).mp
          ((e.map_formula (graphDistFormula d (0 : Fin 2) 1) ![a i, b₀]).mp hreal_N)
      exact hed_V ▸ ENat.natCast_lt_top d
    let p : Fin n × ↥B₀ := (i, ⟨b₀, hb₀⟩)
    let c := Classical.choose (hex_c p hlt_V)
    have hc_spec := Classical.choose_spec (hex_c p hlt_V)
    have hc_fin : c ∈ C_fin := Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ p, by
        split_ifs with hp
        · exact Finset.mem_singleton_self _
        · exact absurd hlt_V hp⟩))
    have hc_mem_C₁ : e c ∈ C₁ := subset_convClosure G_N _ ⟨c, hc_fin, rfl⟩
    have hc_p := hc_spec.2
    have hsplit := (pathSet_split_of_mem hG hc_p).1
    have hac_lt : G.edist (a i) c < ⊤ :=
      lt_of_le_of_lt le_self_add (hsplit.symm ▸ hlt_V)
    have hcb_lt : G.edist c b₀ < ⊤ :=
      lt_of_le_of_lt le_add_self (hsplit.symm ▸ hlt_V)
    have hsum_N : G_N.edist (e (a i)) (e c) + G_N.edist (e c) (e b₀) =
        G_N.edist (e (a i)) (e b₀) := by
      have hed_ab := edist_eq_coe_dist_forking hlt_V
      have hed_ac := edist_eq_coe_dist_forking hac_lt
      have hed_cb := edist_eq_coe_dist_forking hcb_lt
      rw [he_edist hed_ac, he_edist hed_cb, he_edist hed_ab]
      rw [hed_ac, hed_cb, hed_ab, ← Nat.cast_add, Nat.cast_inj] at hsplit
      rw [← Nat.cast_add, hsplit]
    exact ⟨e c, hc_mem_C₁, (mem_pathSet_iff_edist_add_eq hGN_acyc hlt_N).mpr hsum_N⟩
  have hrank_eq := exactTupleRank_union_eq_of_path_inter hGN_acyc (convClosure_idem hGN_acyc _)
    (e ∘ a) hinter_N
  let idx : ↥φ₀.freeVarFinset → ↥C₁' ⊕ Fin n := fun z ↦ match z with
    | ⟨.inl u, hu⟩ => .inl ⟨e u.1, hS_mem u
        (Finset.mem_biUnion.mpr ⟨.inl u, hu, Finset.mem_singleton_self u⟩)⟩
    | ⟨.inr i, _⟩ => .inr i
  let ψN : Language.graph[[C₁']].Formula (Fin n) :=
    BoundedFormula.constantsVarsEquiv.symm (φ₀.restrictFreeVar idx)
  let eCB := Equiv.Set.image e (C ∪ B) e.injective
  let ψ_img : Language.graph[[e '' (C ∪ B)]].Formula (Fin n) :=
    (Language.graph.lhomWithConstantsMap eCB).onFormula ψ
  have hψN_eq : ∀ w : Fin n → N, ψN.toAmbient.Realize w ↔ ψ_img.toAmbient.Realize w := by
    intro w
    have h1 : ψN.toAmbient.Realize w ↔
        φ₀.Realize (Sum.elim (fun u : ↥(C ∪ B) ↦ e u.1) w) := by
      rw [Formula.realize_toAmbient, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
      dsimp only [ψN]
      rw [_root_.Equiv.apply_symm_apply, Formula.Realize]
      exact BoundedFormula.realize_restrictFreeVar (φ := φ₀) (f := idx)
        (v := Sum.elim (fun a : ↥C₁' ↦ (↑(Language.graph.con a) : N)) w)
        (xs := (default : Fin 0 → N))
        (Sum.elim (fun u : ↥(C ∪ B) ↦ e u.1) w) fun z ↦ by
          rcases z with ⟨_ | _, _⟩ <;> rfl
    have h2 : ψ_img.toAmbient.Realize w ↔
        φ₀.Realize (Sum.elim (fun u : ↥(C ∪ B) ↦ e u.1) w) := by
      have hcomp : ψ_img.toAmbient =
          (Language.graph.lhomWithConstantsMap (fun u : ↥(C ∪ B) ↦ e u.1)).onFormula ψ := by
        rw [Formula.toAmbient_def]
        change ((Language.graph.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
          (Language.graph.lhomWithConstantsMap eCB).onBoundedFormula) ψ = _
        rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_forking]; rfl
      rw [hcomp, realize_lhomWithConstantsMap_formula_forking]
    exact h1.trans h2.symm
  have hψN_real : ψN.Realize (e ∘ a) := by
    rw [← Formula.realize_toAmbient, hψN_eq]
    have hcomp : ψ_img.toAmbient =
        (Language.graph.lhomWithConstantsMap (fun u : ↥(C ∪ B) ↦ e u.1)).onFormula ψ := by
      rw [Formula.toAmbient_def]
      change ((Language.graph.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
        (Language.graph.lhomWithConstantsMap eCB).onBoundedFormula) ψ = _
      rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_forking]; rfl
    rw [hcomp, realize_lhomWithConstantsMap_formula_forking]
    have hsum : Sum.elim (fun u : ↥(C ∪ B) ↦ e u.1) (e ∘ a) =
        e ∘ Sum.elim Subtype.val a := by ext (_ | _) <;> rfl
    have hψ_const : ψ.Realize a ↔ Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim Subtype.val a) := by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; rfl
    rw [hsum, e.map_formula]
    exact hψ_const.mp hψ_real
  have hψN_fork : (ψN.toAmbient).ForksOver C₁ :=
    ((forksOver_map_elementary_forking e ψ hψ_fork).of_imp fun w hw ↦
      (hψN_eq w).mp hw).anti_base hC₁_sub
  have hC₁_ranks := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G_N rfl hMN hSatN hκ
    hC₁_fin (e ∘ a)
  have hC₁'_ranks := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G_N rfl hMN hSatN hκ
    hC₁'_fin (e ∘ a)
  obtain ⟨θ, hθ_mem, hθ_rm⟩ := exists_minimal_formula_of_hasTypeOrdMorleyRank hC₁_ranks.2
  have hθ_real : θ.Realize (e ∘ a) :=
    (Theory.CompleteType.formula_mem_typeOf).mp hθ_mem
  let θ' : Language.graph[[C₁']].Formula (Fin n) :=
    (Language.graph.lhomWithConstantsMap (Set.inclusion Set.subset_union_left)).onFormula θ
  have hθ'_real : θ'.Realize (e ∘ a) := by
    rw [← Formula.realize_toAmbient, Formula.toAmbient_onFormula_inclusion,
      Formula.realize_toAmbient]
    exact hθ_real
  have hconj_mem : Formula.equivSentence (θ' ⊓ ψN) ∈
      (Language.graph[[C₁']].completeTheory N).typeOf (e ∘ a) := by
    rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_inf]
    exact ⟨hθ'_real, hψN_real⟩
  have hconj_rm : (θ.toAmbient ⊓ ψN.toAmbient).OrdMorleyRankGeIn N
      (exactTupleRank G_N C₁ (e ∘ a)) := by
    rw [← Formula.toAmbient_onFormula_inclusion Set.subset_union_left θ, ← Formula.toAmbient_inf,
      ← hrank_eq]
    exact (Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp
      (hasTypeOrdMorleyRank_iff.mp hC₁'_ranks.2).1) _ hconj_mem
  have hsucc := ordMorleyRankGeIn_succ_of_forksOver hSatN hκ hC₁_card θ hψN_fork hconj_rm
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hθ_rm
  exact hθ_rm.2 hsucc

/-- **Proposition 3.14 (`Language.graph`, finite `C`)**: in any nonempty model `V ⊨ T_infty`, for
`acl`-closed subsets `A, B, C` with `C.Finite`, `NonForkingSets Language.graph A C B` holds iff
every simple path from `A` to `B` meets `C`. -/
theorem nonForkingSets_T_infty_iff_of_finite {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) {A B C : Set V} (hC_fin : C.Finite)
    (_hA : let _ := Sg; Language.graph.acl V A = A)
    (_hB : let _ := Sg; Language.graph.acl V B = B)
    (hC : let _ := Sg; Language.graph.acl V C = C) :
    (let _ := Sg; NonForkingSets Language.graph A C B) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support := by
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  have hinf := ((model_T_infty_iff G).mp hM).2
  exact ⟨path_inter_of_nonForkingSets_T_infty G rfl hM hC
      (exists_seq_adj_notMem_of_finite hinf hC_fin),
    nonForkingSets_of_path_inter_T_infty G rfl hM hC⟩

/-- **Proposition 3.14 (`Language.graph`, saturated model)**: in any nonempty
$\kappa$-type-saturated model `V ⊨ T_infty` (`ℵ₀ ≤ κ`), for `acl`-closed subsets `A, B, C` with
`#C < κ`, `NonForkingSets Language.graph A C B` holds iff every simple path from `A` to `B` meets
`C`. -/
theorem nonForkingSets_T_infty_iff {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) {κ : Cardinal.{_}}
    (hSat : let _ := Sg; Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A B C : Set V} (hC_card : #C < κ)
    (_hA : let _ := Sg; Language.graph.acl V A = A)
    (_hB : let _ := Sg; Language.graph.acl V B = B)
    (hC : let _ := Sg; Language.graph.acl V C = C) :
    (let _ := Sg; NonForkingSets Language.graph A C B) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support := by
  subst hSg
  let _ : Language.graph.Structure V := G.structure
  have hinf := ((model_T_infty_iff G).mp hM).2
  exact ⟨path_inter_of_nonForkingSets_T_infty G rfl hM hC
      (exists_seq_adj_notMem_of_saturated G rfl hinf hSat hκ hC_card),
    nonForkingSets_of_path_inter_T_infty G rfl hM hC⟩

/-- **Proposition 3.14 (`distLang`, finite `C`)**: in any nonempty model `V ⊨ T_infty_dist`, for
`acl`-closed subsets `A, B, C` with `C.Finite`, `NonForkingSets distLang A C B` holds iff every
simple path from `A` to `B` meets `C`. -/
theorem nonForkingSets_T_infty_dist_iff_of_finite {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist) {A B C : Set V} (hC_fin : C.Finite)
    (hA : let _ := Sd; distLang.acl V A = A)
    (hB : let _ := Sd; distLang.acl V B = B)
    (hC : let _ := Sd; distLang.acl V C = C) :
    (let _ := Sd; NonForkingSets distLang A C B) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support := by
  subst hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  dsimp only at hA hB hC ⊢
  rw [← nonForkingSets_graph_iff_distLang G rfl rfl]
  rw [← acl_graph_eq_acl_distLang G A] at hA
  rw [← acl_graph_eq_acl_distLang G B] at hB
  rw [← acl_graph_eq_acl_distLang G C] at hC
  exact nonForkingSets_T_infty_iff_of_finite G rfl
    ((distStructure_models_T_infty_dist_iff G).mp hM) hC_fin hA hB hC

/-- **Proposition 3.14 (`distLang`, saturated model)**: in any nonempty $\kappa$-type-saturated
model `V ⊨ T_infty_dist` (`ℵ₀ ≤ κ`), for `acl`-closed subsets `A, B, C` with `#C < κ`,
`NonForkingSets distLang A C B` holds iff every simple path from `A` to `B` meets `C`. -/
theorem nonForkingSets_T_infty_dist_iff {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist) {κ : Cardinal.{_}}
    (hSat : let _ := Sd; distLang.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A B C : Set V} (hC_card : #C < κ)
    (hA : let _ := Sd; distLang.acl V A = A)
    (hB : let _ := Sd; distLang.acl V B = B)
    (hC : let _ := Sd; distLang.acl V C = C) :
    (let _ := Sd; NonForkingSets distLang A C B) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, p.IsPath → ∃ c ∈ C, c ∈ p.support := by
  subst hSd
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  dsimp only at hA hB hC ⊢
  rw [← nonForkingSets_graph_iff_distLang G rfl rfl]
  rw [← acl_graph_eq_acl_distLang G A] at hA
  rw [← acl_graph_eq_acl_distLang G B] at hB
  rw [← acl_graph_eq_acl_distLang G C] at hC
  exact nonForkingSets_T_infty_iff G rfl ((distStructure_models_T_infty_dist_iff G).mp hM)
    ((isTypeSaturated_graph_iff_distLang G rfl rfl κ).mpr hSat) hκ hC_card hA hB hC

/-! ## Section 4: Remark 5.9 — $\mathcal{T}_\infty$ Is Not One-Based -/

/-- `T : L.Theory` is **one-based** if `T` is stable and in every nonempty $\kappa$-type-saturated
`M ⊨ T` ($\max(\aleph_0, |L|) < \kappa$), for every small `N ≺ M` (`#N < κ`), `N`-invariant
global `p`, and Morley sequence `seq : ℕ → Fin n → M` of `p` over `N`, `⋃ i, range (seq i)` is
independent from `N` over `range (seq 0)` (for stable `T`, $M^{\mathrm{eq}}$ one-basedness:
$A \mathrel{\downarrow}_{\mathrm{acl}^{\mathrm{eq}}(A) \cap \mathrm{acl}^{\mathrm{eq}}(B)} B$). -/
def IsOneBasedTheory (L : Language.{u, v}) (T : L.Theory) : Prop :=
  T.IsStable ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}},
    max ℵ₀ L.card < κ → L.IsTypeSaturated M κ → M ⊨ T → ∀ (N : L.ElementarySubstructure M),
    #(N : Set M) < κ → ∀ {n : ℕ} (p : (L[[M]].completeTheory M).CompleteType (Fin n)),
    p.IsInvariantOver (N : Set M) → ∀ seq : ℕ → Fin n → M, p.IsMorleySeq (N : Set M) seq →
    NonForkingSets L (⋃ i : ℕ, Set.range (seq i)) (Set.range (seq 0)) (N : Set M)
theorem isOneBasedTheory_def (L : Language.{u, v}) (T : L.Theory) : IsOneBasedTheory L T =
    (T.IsStable ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}},
      max ℵ₀ L.card < κ → L.IsTypeSaturated M κ → M ⊨ T → ∀ (N : L.ElementarySubstructure M),
      #(N : Set M) < κ → ∀ {n : ℕ} (p : (L[[M]].completeTheory M).CompleteType (Fin n)),
      p.IsInvariantOver (N : Set M) → ∀ seq : ℕ → Fin n → M, p.IsMorleySeq (N : Set M) seq →
      NonForkingSets L (⋃ i : ℕ, Set.range (seq i)) (Set.range (seq 0)) (N : Set M)) := by rfl
theorem isOneBasedTheory_iff {L : Language.{u, v}} {T : L.Theory} : IsOneBasedTheory L T ↔
    T.IsStable ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}},
      max ℵ₀ L.card < κ → L.IsTypeSaturated M κ → M ⊨ T → ∀ (N : L.ElementarySubstructure M),
      #(N : Set M) < κ → ∀ {n : ℕ} (p : (L[[M]].completeTheory M).CompleteType (Fin n)),
      p.IsInvariantOver (N : Set M) → ∀ seq : ℕ → Fin n → M, p.IsMorleySeq (N : Set M) seq →
      NonForkingSets L (⋃ i : ℕ, Set.range (seq i)) (Set.range (seq 0)) (N : Set M) := Iff.rfl

/-- A first-order `L`-structure `M` is **one-based** if `L.completeTheory M` is one-based. -/
def IsOneBasedStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsOneBasedTheory L (L.completeTheory M)
theorem isOneBasedStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsOneBasedStructure L M = IsOneBasedTheory L (L.completeTheory M) := by rfl
theorem isOneBasedStructure_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsOneBasedStructure L M ↔ IsOneBasedTheory L (L.completeTheory M) := Iff.rfl

private lemma not_isOneBasedTheory_core {L : Language.{0, 0}} {T : L.Theory}
    (hcard_L : L.card ≤ (ℵ₀ : Cardinal.{0})) (hsat : T.IsSatisfiable)
    (hmodel : ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → L.IsTypeSaturated M ℵ₁ →
      ∃ (G : SimpleGraph M) (adjRel : L.Relations 2),
        @Theory.Model _ M G.structure T_infty ∧ (@Language.IsTypeSaturated _ M G.structure ℵ₁) ∧
        (∀ x y : M, Structure.RelMap adjRel ![x, y] ↔ G.Adj x y) ∧
        ∀ {x y c : M}, NonForkingSets L {x} {y} {c} →
          @NonForkingSets _ M G.structure {x} {y} {c}) : ¬ IsOneBasedTheory L T := by
  rintro ⟨_, h1b⟩
  obtain ⟨M, sM, hne, hM, hlam⟩ := hsat.exists_model_isLambdaSaturated_aleph1.{0, 0, 0}
  let _ := sM; let _ := hne; have hSat := IsTypeSaturated.of_isLambdaSaturated hlam
  obtain ⟨G, adjRel, hMg, hSat_g, hadjRel, hnf_tr⟩ := hmodel M hM hSat
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hMg
  have _ : Infinite M := @Infinite.of_injective _ _
    (hinf (Classical.arbitrary M)).to_subtype Subtype.val Subtype.val_injective
  obtain ⟨N, -, hN_mk⟩ := exists_elementarySubstructure_card_eq (L := L) (∅ : Set M)
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact
      hcard_L) (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact Cardinal.aleph0_le_mk M)
  have hN_card : #(N : Set M) < ℵ₁ := by
    rw [Cardinal.lift_id, Cardinal.lift_id] at hN_mk; exact hN_mk ▸ Cardinal.aleph0_lt_aleph_one
  obtain ⟨⟨c, hc⟩⟩ := (inferInstance : Nonempty N)
  obtain ⟨w, -, hw⟩ := @exists_seq_adj_notMem_of_saturated M G G.structure rfl hinf ℵ₁ hSat_g
    Cardinal.aleph0_lt_aleph_one.le (N : Set M) hN_card c hc
  obtain ⟨p, hp_ext, hp_coheir⟩ :=
    N.exists_coheir_extension ((L[[(N : Set M)]].completeTheory M).typeOf ![w 0])
  obtain ⟨seq, hseq, -⟩ := hp_coheir.isInvariantOver.exists_morleySeq_nat
    Set.Subset.rfl Cardinal.aleph0_lt_aleph_one hN_card hSat
  have heq_real {B : Set M} (b : M) (hb : b ∈ B) (u : Fin 1 → M) :
      ((Term.var (0 : Fin 1)).equal (L.con (⟨b, hb⟩ : ↥B)).term).Realize u ↔ u 0 = b := by
    simp only [Formula.realize_equal, Term.realize_var, Term.realize_constants]; rfl
  have hreal (i : ℕ) (χ : L[[(N : Set M)]].Formula (Fin 1)) (hχ : χ.Realize ![w 0]) :
      χ.Realize (seq i) := by
    have h := hseq i ((L.lhomWithConstantsMap (Set.inclusion Set.subset_union_left)).onFormula χ)
      (by rw [Formula.toAmbient_onFormula_inclusion]
          exact hp_ext χ (Theory.CompleteType.formula_mem_typeOf.mpr hχ))
    rwa [← Formula.realize_toAmbient, Formula.toAmbient_onFormula_inclusion,
      Formula.realize_toAmbient] at h
  have h0N : seq 0 0 ∉ (N : Set M) := fun hm ↦ by
    have h0 := hreal 0 (∼((Term.var 0).equal (L.con (⟨seq 0 0, hm⟩ : ↥(N : Set M))).term))
      (by rw [Formula.realize_not, heq_real]; exact fun h ↦ (hw 0).2 (h.symm ▸ hm : ![w 0] 0 ∈ _))
    rw [Formula.realize_not, heq_real] at h0; exact h0 rfl
  have h10 : seq 1 0 ≠ seq 0 0 := fun heq ↦ by
    let eqF : L[[((N : Set M) ∪ {m | ∃ j < (1 : ℕ), ∃ v : Fin 1, seq j v = m} :
        Set M)]].Formula (Fin 1) := (Term.var 0).equal
      (L.con ⟨seq 0 0, Set.mem_union_right _ ⟨0, Nat.zero_lt_one, 0, rfl⟩⟩).term
    by_cases hmem : Formula.equivSentence eqF.toAmbient ∈ p
    · obtain ⟨y, hyN, hy⟩ := hp_coheir eqF.toAmbient hmem
      rw [Formula.realize_toAmbient] at hy; dsimp only [eqF] at hy; rw [heq_real] at hy
      exact h0N (hy ▸ hyN 0)
    · have h1 := hseq 1 eqF.not ((p.not_mem_iff _).mpr hmem)
      dsimp only [eqF] at h1; rw [Formula.realize_not, heq_real] at h1; exact h1 heq
  let adjRel' : L[[(N : Set M)]].Relations 2 := Sum.inl adjRel
  have hadjF (u : Fin 1 → M) : (Relations.formula₂ adjRel'
      (L.con (⟨c, hc⟩ : ↥(N : Set M))).term (Term.var 0)).Realize u ↔ G.Adj c (u 0) := by
    rw [Formula.realize_rel₂]
    simp only [adjRel', Term.realize_constants, Term.realize_var, withConstants_relMap_sumInl]
    exact hadjRel c (u 0)
  have hadj1 := (hadjF (seq 1)).mp (hreal 1 _ ((hadjF ![w 0]).mpr (hw 0).1))
  have hr0 : Set.range (seq 0) = {seq 0 0} := by ext z; simp [Fin.exists_fin_one, eq_comm]
  have hnf_sub : NonForkingSets L {seq 1 0} {seq 0 0} {c} := by
    have hnf_all := h1b M ((max_le le_rfl hcard_L).trans_lt Cardinal.aleph0_lt_aleph_one)
      hSat hM N hN_card p hp_coheir.isInvariantOver seq hseq
    rw [hr0, nonForkingSets_iff] at hnf_all; rw [nonForkingSets_iff]
    exact fun m x hx ↦ (hnf_all m x fun k ↦
      Set.mem_iUnion.mpr ⟨1, 0, (hx k).symm⟩).mono_right (Set.singleton_subset_iff.mpr hc)
  have hacl (v : M) : @Language.acl Language.graph M G.structure {v} = {v} :=
    (@acl_eq_convClosure_T_infty M G hMg {v}).trans (convClosure_singleton_forking hG v)
  obtain ⟨z, hz, hsupp⟩ := ((@nonForkingSets_T_infty_iff_of_finite M _ G G.structure rfl hMg
    {seq 1 0} {c} {seq 0 0} (Set.finite_singleton _) (hacl _) (hacl _) (hacl _)).mp
    (hnf_tr hnf_sub)) (seq 1 0) rfl c rfl hadj1.symm.toWalk hadj1.symm.isPath_toWalk
  rw [Set.mem_singleton_iff.mp hz, hadj1.symm.support_toWalk, List.mem_cons,
    List.mem_singleton] at hsupp; exact hsupp.elim h10.symm fun h0c ↦ h0N (h0c.symm ▸ hc)

private lemma not_isOneBasedTheory_of_T_infty_subset {T : Language.graph.Theory}
    (hsub : T_infty ⊆ T) (hsat : T.IsSatisfiable) : ¬ IsOneBasedTheory Language.graph T := by
  have : Countable Language.graph.Symbols := Function.Surjective.countable (f := fun _ : Unit ↦
    (Sum.inr ⟨2, Language.graphRel.adj⟩ : Language.graph.Symbols)) fun
    | .inl ⟨_, f⟩ => Empty.elim f | .inr ⟨_, .adj⟩ => ⟨(), rfl⟩
  refine not_isOneBasedTheory_core (by rw [Language.card]; exact Cardinal.mk_le_aleph0) hsat
    fun M _ _ hM hSat ↦ ?_
  obtain ⟨G, hSg⟩ := structure_eq_fromRel_of_model_simpleGraph ((hM.mono hsub).mono
    (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  subst hSg; let _ : Language.graph.Structure M := G.structure
  exact ⟨G, adj, hM.mono hsub, hSat, (fun _ _ ↦ Iff.rfl), fun h ↦ h⟩

private lemma not_isOneBasedTheory_of_T_infty_dist_subset {T : distLang.Theory}
    (hsub : T_infty_dist ⊆ T) (hsat : T.IsSatisfiable) : ¬ IsOneBasedTheory distLang T := by
  refine not_isOneBasedTheory_core (by rw [Language.card]; exact Cardinal.mk_le_aleph0) hsat
    fun M _ _ hM hSat ↦ ?_
  obtain ⟨hMg, -, hdist⟩ := ofDistGraph_models_T_infty M (hM := hM.mono hsub)
  let G := ofDistGraph M
  refine ⟨G, distRelSym 1, hMg, (isTypeSaturated_graph_iff_distLang G rfl hdist ℵ₁).mpr hSat,
    fun u v ↦ ?_, fun {x y c} ↦ (nonForkingSets_graph_iff_distLang G rfl hdist {x} {y} {c}).mpr⟩
  rw [← hdist, relMap_distStructure]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, edist_eq_one_iff_adj]; rfl

/-- **Remark 5.9 (structure form, `Language.graph`)**: `V ⊨ T_infty` is not one-based. -/
theorem not_isOneBasedStructure_of_model_T_infty {V : Type*} [Nonempty V]
    [Language.graph.Structure V] (hM : V ⊨ T_infty) : ¬ IsOneBasedStructure Language.graph V :=
  not_isOneBasedTheory_of_T_infty_subset (Theory.model_iff_subset_completeTheory.mp hM)
    (Theory.Model.isSatisfiable (T := Language.graph.completeTheory V) V)

/-- **Remark 5.9 (structure form, `distLang`)**: `V ⊨ T_infty_dist` is not one-based. -/
theorem not_isOneBasedStructure_of_model_T_infty_dist {V : Type*} [Nonempty V]
    [distLang.Structure V] (hM : V ⊨ T_infty_dist) : ¬ IsOneBasedStructure distLang V :=
  not_isOneBasedTheory_of_T_infty_dist_subset (Theory.model_iff_subset_completeTheory.mp hM)
    (Theory.Model.isSatisfiable (T := distLang.completeTheory V) V)

/-- **Remark 5.9 ($\Gamma_\infty$)**: `GammaInftyGraph` is not one-based in either language. -/
theorem not_isOneBased_gammaInftyGraph :
    (¬ @IsOneBasedStructure Language.graph (List ℕ) GammaInftyGraph.structure) ∧
      (¬ @IsOneBasedStructure distLang (List ℕ) (distStructure GammaInftyGraph)) :=
  ⟨@not_isOneBasedStructure_of_model_T_infty (List ℕ) ⟨[]⟩ GammaInftyGraph.structure
      gammaInftyGraph_models_T_infty,
    @not_isOneBasedStructure_of_model_T_infty_dist (List ℕ) ⟨[]⟩
      (distStructure GammaInftyGraph) gammaInftyGraph_models_T_infty_dist⟩

/-- **Remark 5.9 (`Language.graph`)**: `T_infty` is not one-based. -/
theorem not_isOneBased_T_infty : ¬ IsOneBasedTheory Language.graph T_infty :=
  not_isOneBasedTheory_of_T_infty_subset Subset.rfl (@Theory.Model.isSatisfiable _ _ (List ℕ)
    ⟨[]⟩ GammaInftyGraph.structure gammaInftyGraph_models_T_infty)

/-- **Remark 5.9 (`distLang`)**: `T_infty_dist` is not one-based. -/
theorem not_isOneBased_T_infty_dist : ¬ IsOneBasedTheory distLang T_infty_dist :=
  not_isOneBasedTheory_of_T_infty_dist_subset Subset.rfl (@Theory.Model.isSatisfiable _ _
    (List ℕ) ⟨[]⟩ (distStructure GammaInftyGraph) gammaInftyGraph_models_T_infty_dist)

end Papers.arxiv_2309_00991
