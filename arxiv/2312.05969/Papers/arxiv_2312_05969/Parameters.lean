module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Mathlib.Basic.Finite.Sum
public import Papers.arxiv_2312_05969.Constructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parameter Table, Connectedness, and Chromatic Number of Constructed Triples

This module computes the vertex counts, edge counts, maximum cuts (`vertexCount`, `edgeCount`,
`SimpleGraph.maxCutSize`), connectedness (`Connected`), and chromatic numbers (`chromaticNumber`)
for the base building blocks and the three infinite families of constructed graphs from
`arXiv:2312.05969v1`, under standard Lean axioms.

## Main declarations

- **Operation parameter identities**:
  `vertexCount_attachLeaves`, `vertexCount_doubleOver`, `edgeCount_attachLeaves`,
  `maxCutSize_attachLeaves`, `edgeCount_doubleOver_of_indep`, `maxCutSize_doubleOver_of_indep`.
- **Parameter table (`table:graphs`)**:
  `params_graphTPrime`, `params_graphDb0`, `params_graphDb01TPrime`,
  `params_graphTripleTwoThird`, `params_graphTripleThreeThird`, `params_top_fin_two`,
  `params_cycleGraph_even`.
- **Connectedness preservation and base cases**:
  `connected_graphTPrime`, `connected_graphDb01TPrime`, `connected_graphTripleTwoThird`,
  `connected_graphTripleThreeThird`, `connected_top_fin_two`, `connected_cycleGraph`.
- **Chromatic-number preservation**:
  `chromaticNumber_doubleOver`, `chromaticNumber_attachLeaves`, `chromaticNumber_graphTPrime`,
  `chromaticNumber_graphDb01TPrime`, `chromaticNumber_graphTripleTwoThird`,
  `chromaticNumber_graphTripleThreeThird`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 1 (Introduction): connectedness and chromatic-number preservation for `\mathcal{H}_3(T)`.
- Section 3: vertex, edge, and max-cut behavior under `F^{(k)}`
  and `db_I(F)`.
- Appendix B: exact `(n, m, b)`
  formulas for `e`, `C_{2N}`, `T'`, `db_{0,1}(T')`, `db_{1,2}(db_0^2(T)'')`, and
  `db_{1,2}(db_0(T^{(N)})'')`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_05969

/-! ### 1. Vertex, Edge, and Max-Cut Identities under Operations -/

section OperationParams

/-- Vertex count of $F^{(k)}$ equals `vertexCount F.graph + k`. -/
theorem vertexCount_attachLeaves {V : Type*} [Finite V] (k : ℕ) (F : PartLabeledGraph V) :
    vertexCount (attachLeaves k F).graph = vertexCount F.graph + k := by
  have : Fintype V := Fintype.ofFinite V
  rw [vertexCount_eq_card, vertexCount_eq_card, Fintype.card_sum, Fintype.card_fin]

/-- Vertex count of $\mathrm{db}_I(F)$ satisfies
`vertexCount (doubleOver I F).graph + |IsKept I F| = 2 * vertexCount F.graph`. -/
theorem vertexCount_doubleOver {V : Type*} [Finite V] (I : Finset ℕ) (F : PartLabeledGraph V) :
    vertexCount (doubleOver I F).graph + Nat.card {u : V // IsKept I F u} =
      2 * vertexCount F.graph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [vertexCount_eq_card, vertexCount_eq_card, Nat.card_eq_fintype_card]
  convert card_doubleOverVert I F

private theorem card_isKept_zero {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) : Nat.card {u : V // IsKept ({0} : Finset ℕ) F u} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
    Subtype.ext (((isKept_zero_iff hu₀ _).mp h₁).trans ((isKept_zero_iff hu₀ _).mp h₂).symm)⟩,
    ⟨⟨u₀, (isKept_iff ({0} : Finset ℕ) F u₀).mpr ⟨0, Finset.mem_singleton_self 0, hu₀⟩⟩⟩⟩

private theorem card_isKept_one_two_attachTwo {V : Type*} (F : PartLabeledGraph V) :
    Nat.card {x : V ⊕ Fin 2 // IsKept ({1, 2} : Finset ℕ) (attachTwo F) x} = 2 := by
  refine (Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | Sum.inr j => j
        | Sum.inl _ =>
            False.elim (by obtain ⟨_, hj⟩ := (isKept_one_two_attachTwo _).mp hx; cases hj)
      invFun := fun j ↦ ⟨Sum.inr j, (isKept_one_two_attachTwo _).mpr ⟨j, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with _ | _
        · obtain ⟨_, hj⟩ := (isKept_one_two_attachTwo _).mp hx; cases hj
        · rfl
      right_inv := fun _ ↦ rfl }).trans (Nat.card_fin 2)

/-- Edge count of $F^{(k)}$ when label $0$ is present equals `edgeCount F.graph + k`. -/
theorem edgeCount_attachLeaves {V : Type*} [Finite V] {k : ℕ} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) :
    edgeCount (attachLeaves k F).graph = edgeCount F.graph + k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card (attachLeaves k F).graph.Dart =
      Fintype.card (F.graph.Dart ⊕ (Fin k ⊕ Fin k)) :=
    Fintype.card_congr
      { toFun := fun d ↦
          match h1 : d.fst, h2 : d.snd with
          | Sum.inl u, Sum.inl v => Sum.inl ⟨(u, v), by
              have ha := d.adj
              rw [h1, h2, attachLeaves_graph, attachLeavesGraph_adj_inl_inl] at ha
              exact ha⟩
          | Sum.inl _, Sum.inr j => Sum.inr (Sum.inl j)
          | Sum.inr j, Sum.inl _ => Sum.inr (Sum.inr j)
          | Sum.inr j, Sum.inr j' => False.elim (by
              have ha := d.adj
              rw [h1, h2, attachLeaves_graph] at ha
              exact attachLeavesGraph_adj_inr_inr k F j j' ha)
        invFun := fun s ↦
          match s with
          | Sum.inl d => ⟨(Sum.inl d.fst, Sum.inl d.snd), by
              rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inl]; exact d.adj⟩
          | Sum.inr (Sum.inl j) => ⟨(Sum.inl u₀, Sum.inr j), by
              rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inr]; exact hu₀⟩
          | Sum.inr (Sum.inr j) => ⟨(Sum.inr j, Sum.inl u₀), by
              rw [attachLeaves_graph, attachLeavesGraph_adj_inr_inl]; exact hu₀⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          rw [attachLeaves_graph] at hab
          rcases a with u | j <;> rcases b with v | j'
          · rfl
          · rw [attachLeavesGraph_adj_inl_inr] at hab
            cases Option.some.inj (hu₀.symm.trans hab); rfl
          · rw [attachLeavesGraph_adj_inr_inl] at hab
            cases Option.some.inj (hu₀.symm.trans hab); rfl
          · exact False.elim (attachLeavesGraph_adj_inr_inr k F j j' hab)
        right_inv := by rintro (d | (j | j)) <;> rfl }
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h1 := two_mul_edgeCount_eq_card_dart (attachLeaves k F).graph
  have h2 := two_mul_edgeCount_eq_card_dart F.graph
  omega

/-- Maximum cut of $F^{(k)}$ when label $0$ is present equals `F.graph.maxCutSize + k`. -/
theorem maxCutSize_attachLeaves {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {F : PartLabeledGraph V} [DecidableRel F.graph.Adj] {u₀ : V} (hu₀ : F.label 0 = some u₀) :
    (attachLeaves k F).graph.maxCutSize = F.graph.maxCutSize + k := by
  apply le_antisymm
  · rw [SimpleGraph.maxCutSize_def, Finset.sup_le_iff]
    intro X _
    let X₀ : Finset V := Finset.univ.filter fun u : V ↦ Sum.inl u ∈ X
    let f : ↥((attachLeaves k F).graph.interedges X Xᶜ) →
        ↥(F.graph.interedges X₀ X₀ᶜ) ⊕ Fin k := fun ⟨⟨a, b⟩, hd⟩ ↦
      match a, b with
      | Sum.inl u, Sum.inl v =>
          Sum.inl ⟨(u, v), by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
              Finset.mem_compl, attachLeaves_graph, attachLeavesGraph_adj_inl_inl] at hd
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
              Finset.mem_compl]
            exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1.1⟩,
              fun h ↦ hd.1.2 (Finset.mem_filter.mp h).2⟩, hd.2⟩⟩
      | Sum.inl _, Sum.inr j => Sum.inr j
      | Sum.inr j, Sum.inl _ => Sum.inr j
      | Sum.inr j, Sum.inr j' => False.elim (by
          rw [SimpleGraph.interedges_def, Finset.mem_filter, attachLeaves_graph] at hd
          exact attachLeavesGraph_adj_inr_inr k F j j' hd.2)
    have hinj : Function.Injective f := by
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        attachLeaves_graph] at h₁ h₂
      rcases a₁ with u₁ | j₁ <;> rcases b₁ with v₁ | j₁' <;>
        rcases a₂ with u₂ | j₂ <;> rcases b₂ with v₂ | j₂'
      · cases Sum.inl.inj heq; rfl
      · simp [f] at heq
      · simp [f] at heq
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₂ j₂' h₂.2)
      · simp [f] at heq
      · cases Sum.inr.inj heq
        rw [attachLeavesGraph_adj_inl_inr] at h₁ h₂
        cases Option.some.inj (hu₀.symm.trans h₁.2)
        cases Option.some.inj (hu₀.symm.trans h₂.2)
        rfl
      · cases Sum.inr.inj heq
        exact False.elim (h₁.1.2 h₂.1.1)
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₂ j₂' h₂.2)
      · simp [f] at heq
      · cases Sum.inr.inj heq
        exact False.elim (h₂.1.2 h₁.1.1)
      · cases Sum.inr.inj heq
        rw [attachLeavesGraph_adj_inr_inl] at h₁ h₂
        cases Option.some.inj (hu₀.symm.trans h₁.2)
        cases Option.some.inj (hu₀.symm.trans h₂.2)
        rfl
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₂ j₂' h₂.2)
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₁ j₁' h₁.2)
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₁ j₁' h₁.2)
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₁ j₁' h₁.2)
      · exact False.elim (attachLeavesGraph_adj_inr_inr k F j₁ j₁' h₁.2)
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.add_le_add_right (F.graph.cutEdgeCount_compl_le_maxCutSize X₀) k)
  · obtain ⟨X₀, Y₀, hXY₀⟩ := F.graph.exists_isMaxCut
    have hcut0 : (F.graph.interedges X₀ X₀ᶜ).card = F.graph.maxCutSize := by
      have h := ((F.graph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY₀).2
      rwa [← hXY₀.1.compl_eq, SimpleGraph.cutEdgeCount_def] at h
    let X : Finset (V ⊕ Fin k) := by
      classical exact Finset.univ.filter fun z ↦ Sum.elim (· ∈ X₀) (fun _ ↦ u₀ ∉ X₀) z
    have mem_X : ∀ z : V ⊕ Fin k, z ∈ X ↔ Sum.elim (· ∈ X₀) (fun _ ↦ u₀ ∉ X₀) z := by
      intro z; classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    let g : ↥(F.graph.interedges X₀ X₀ᶜ) ⊕ Fin k →
        ↥((attachLeaves k F).graph.interedges X Xᶜ) := fun p ↦
      match p with
      | Sum.inl ⟨⟨u, v⟩, hadj⟩ =>
          ⟨(Sum.inl u, Sum.inl v), by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
              Finset.mem_compl] at hadj ⊢
            refine ⟨⟨(mem_X _).mpr hadj.1.1,
              fun h ↦ hadj.1.2 ((mem_X _).mp h)⟩, ?_⟩
            rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inl]
            exact hadj.2⟩
      | Sum.inr j =>
          if h : u₀ ∈ X₀ then
            ⟨(Sum.inl u₀, Sum.inr j), by
              rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
                Finset.mem_compl, attachLeaves_graph, attachLeavesGraph_adj_inl_inr]
              exact ⟨⟨(mem_X _).mpr h, fun hm ↦ by simpa [h] using (mem_X _).mp hm⟩, hu₀⟩⟩
          else
            ⟨(Sum.inr j, Sum.inl u₀), by
              rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
                Finset.mem_compl, attachLeaves_graph, attachLeavesGraph_adj_inr_inl]
              exact ⟨⟨(mem_X _).mpr h, fun hm ↦ h ((mem_X _).mp hm)⟩, hu₀⟩⟩
    have hginj : Function.Injective g := by
      rintro (⟨⟨u₁, v₁⟩, h₁⟩ | j₁) (⟨⟨u₂, v₂⟩, h₂⟩ | j₂) hgeq
      · have hprod := congrArg Subtype.val hgeq
        dsimp only [g] at hprod
        exact congrArg Sum.inl (Subtype.ext (Prod.ext (Sum.inl.inj (Prod.ext_iff.mp hprod).1)
          (Sum.inl.inj (Prod.ext_iff.mp hprod).2)))
      · exfalso
        have hprod := congrArg Subtype.val hgeq
        dsimp only [g] at hprod
        split_ifs at hprod <;> simp at hprod
      · exfalso
        have hprod := congrArg Subtype.val hgeq
        dsimp only [g] at hprod
        split_ifs at hprod <;> simp at hprod
      · have hprod := congrArg Subtype.val hgeq
        dsimp only [g] at hprod
        split_ifs at hprod with h <;> exact congrArg Sum.inr (by simpa using hprod)
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hcut0] at hcard
    exact hcard.trans ((attachLeaves k F).graph.cutEdgeCount_compl_le_maxCutSize X)

private def doubleOverDartBool {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V} :
    DoubleOverVert I F → DoubleOverVert I F → Bool
  | .right _, _ | _, .right _ => true
  | _, _ => false

private noncomputable def doubleOverDartEquivOfIndep {V : Type*} {I : Finset ℕ}
    {F : PartLabeledGraph V}
    (hindep : ∀ u v : V, IsKept I F u → IsKept I F v → ¬ F.graph.Adj u v) :
    Bool × F.graph.Dart ≃ (doubleOver I F).graph.Dart where
  toFun p :=
    if p.1 then
      ⟨(doubleOverRightHom I F p.2.fst, doubleOverRightHom I F p.2.snd),
        (doubleOverRightHom I F).map_rel p.2.adj⟩
    else
      ⟨(doubleOverLeftHom I F p.2.fst, doubleOverLeftHom I F p.2.snd),
        (doubleOverLeftHom I F).map_rel p.2.adj⟩
  invFun d :=
    (doubleOverDartBool d.fst d.snd,
     ⟨(doubleOverFoldHom I F d.fst, doubleOverFoldHom I F d.snd),
      (doubleOverFoldHom I F).map_rel d.adj⟩)
  left_inv := fun ⟨b, ⟨⟨u, v⟩, huv⟩⟩ ↦ by
    have hnotboth : ¬ (IsKept I F u ∧ IsKept I F v) := fun ⟨hu, hv⟩ ↦ hindep u v hu hv huv
    apply Prod.ext
    · cases b
      · change doubleOverDartBool (doubleOverLeftHom I F u) (doubleOverLeftHom I F v) = false
        by_cases hu : IsKept I F u <;> by_cases hv : IsKept I F v
        · exact False.elim (hnotboth ⟨hu, hv⟩)
        · rw [doubleOverLeftHom_apply_of_isKept hu, doubleOverLeftHom_apply_of_not_isKept hv]
          rfl
        · rw [doubleOverLeftHom_apply_of_not_isKept hu, doubleOverLeftHom_apply_of_isKept hv]
          rfl
        · rw [doubleOverLeftHom_apply_of_not_isKept hu, doubleOverLeftHom_apply_of_not_isKept hv]
          rfl
      · change doubleOverDartBool (doubleOverRightHom I F u) (doubleOverRightHom I F v) = true
        by_cases hu : IsKept I F u <;> by_cases hv : IsKept I F v
        · exact False.elim (hnotboth ⟨hu, hv⟩)
        · rw [doubleOverRightHom_apply_of_isKept hu, doubleOverRightHom_apply_of_not_isKept hv]
          rfl
        · rw [doubleOverRightHom_apply_of_not_isKept hu, doubleOverRightHom_apply_of_isKept hv]
          rfl
        · rw [doubleOverRightHom_apply_of_not_isKept hu, doubleOverRightHom_apply_of_not_isKept hv]
          rfl
    · apply SimpleGraph.Dart.ext _ _; apply Prod.ext
      · cases b
        · change doubleOverFoldHom I F (doubleOverLeftHom I F u) = u
          by_cases hu : IsKept I F u
          · rw [doubleOverLeftHom_apply_of_isKept hu, doubleOverFoldHom_shared]
          · rw [doubleOverLeftHom_apply_of_not_isKept hu, doubleOverFoldHom_left]
        · change doubleOverFoldHom I F (doubleOverRightHom I F u) = u
          by_cases hu : IsKept I F u
          · rw [doubleOverRightHom_apply_of_isKept hu, doubleOverFoldHom_shared]
          · rw [doubleOverRightHom_apply_of_not_isKept hu, doubleOverFoldHom_right]
      · cases b
        · change doubleOverFoldHom I F (doubleOverLeftHom I F v) = v
          by_cases hv : IsKept I F v
          · rw [doubleOverLeftHom_apply_of_isKept hv, doubleOverFoldHom_shared]
          · rw [doubleOverLeftHom_apply_of_not_isKept hv, doubleOverFoldHom_left]
        · change doubleOverFoldHom I F (doubleOverRightHom I F v) = v
          by_cases hv : IsKept I F v
          · rw [doubleOverRightHom_apply_of_isKept hv, doubleOverFoldHom_shared]
          · rw [doubleOverRightHom_apply_of_not_isKept hv, doubleOverFoldHom_right]
  right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    rw [doubleOver_graph] at hxy
    apply SimpleGraph.Dart.ext _ _; apply Prod.ext
    · rcases x with ⟨u, hu⟩ | ⟨u, hnu⟩ | ⟨u, hnu⟩ <;>
        rcases y with ⟨v, hv⟩ | ⟨v, hnv⟩ | ⟨v, hnv⟩
      · rw [doubleOverGraph_adj_shared_shared] at hxy; exact False.elim (hindep u v hu hv hxy)
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.shared ⟨u, hu⟩)) = _
        simp only [doubleOverFoldHom_shared]
        exact doubleOverLeftHom_apply_of_isKept hu
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.shared ⟨u, hu⟩)) = _
        simp only [doubleOverFoldHom_shared]
        exact doubleOverRightHom_apply_of_isKept hu
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.left ⟨u, hnu⟩)) = _
        simp only [doubleOverFoldHom_left]
        exact doubleOverLeftHom_apply_of_not_isKept hnu
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.left ⟨u, hnu⟩)) = _
        simp only [doubleOverFoldHom_left]
        exact doubleOverLeftHom_apply_of_not_isKept hnu
      · exact False.elim (doubleOverGraph_adj_left_right I F ⟨u, hnu⟩ ⟨v, hnv⟩ hxy)
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.right ⟨u, hnu⟩)) = _
        simp only [doubleOverFoldHom_right]
        exact doubleOverRightHom_apply_of_not_isKept hnu
      · exact False.elim (doubleOverGraph_adj_right_left I F ⟨u, hnu⟩ ⟨v, hnv⟩ hxy)
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.right ⟨u, hnu⟩)) = _
        simp only [doubleOverFoldHom_right]
        exact doubleOverRightHom_apply_of_not_isKept hnu
    · rcases x with ⟨u, hu⟩ | ⟨u, hnu⟩ | ⟨u, hnu⟩ <;>
        rcases y with ⟨v, hv⟩ | ⟨v, hnv⟩ | ⟨v, hnv⟩
      · rw [doubleOverGraph_adj_shared_shared] at hxy; exact False.elim (hindep u v hu hv hxy)
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.left ⟨v, hnv⟩)) = _
        simp only [doubleOverFoldHom_left]
        exact doubleOverLeftHom_apply_of_not_isKept hnv
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.right ⟨v, hnv⟩)) = _
        simp only [doubleOverFoldHom_right]
        exact doubleOverRightHom_apply_of_not_isKept hnv
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.shared ⟨v, hv⟩)) = _
        simp only [doubleOverFoldHom_shared]
        exact doubleOverLeftHom_apply_of_isKept hv
      · change (doubleOverLeftHom I F) (doubleOverFoldHom I F (.left ⟨v, hnv⟩)) = _
        simp only [doubleOverFoldHom_left]
        exact doubleOverLeftHom_apply_of_not_isKept hnv
      · exact False.elim (doubleOverGraph_adj_left_right I F ⟨u, hnu⟩ ⟨v, hnv⟩ hxy)
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.shared ⟨v, hv⟩)) = _
        simp only [doubleOverFoldHom_shared]
        exact doubleOverRightHom_apply_of_isKept hv
      · exact False.elim (doubleOverGraph_adj_right_left I F ⟨u, hnu⟩ ⟨v, hnv⟩ hxy)
      · change (doubleOverRightHom I F) (doubleOverFoldHom I F (.right ⟨v, hnv⟩)) = _
        simp only [doubleOverFoldHom_right]
        exact doubleOverRightHom_apply_of_not_isKept hnv

/-- When the kept vertices form an independent set in $F$, $\mathrm{db}_I(F)$ has twice as many
edges as $F$. -/
theorem edgeCount_doubleOver_of_indep {V : Type*} [Finite V] {I : Finset ℕ}
    {F : PartLabeledGraph V}
    (hindep : ∀ u v : V, IsKept I F u → IsKept I F v → ¬ F.graph.Adj u v) :
    edgeCount (doubleOver I F).graph = 2 * edgeCount F.graph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (DoubleOverVert I F) := Fintype.ofFinite _
  have hcard := Fintype.card_congr (doubleOverDartEquivOfIndep hindep)
  simp only [Fintype.card_prod, Fintype.card_bool] at hcard
  have h1 := two_mul_edgeCount_eq_card_dart (doubleOver I F).graph
  have h2 := two_mul_edgeCount_eq_card_dart F.graph
  omega

private theorem maxCutSize_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj] (h : G = H) :
    @SimpleGraph.maxCutSize V _ _ G dG = @SimpleGraph.maxCutSize V _ _ H dH := by
  subst h
  simp only [SimpleGraph.maxCutSize_def, SimpleGraph.cutEdgeCount_def]
  congr 1; ext X; congr 1; ext ⟨u, v⟩
  simp [SimpleGraph.interedges_def]

/-- When the kept vertices form an independent set in $F$, the maximum cut of $\mathrm{db}_I(F)$
is twice `F.graph.maxCutSize`. -/
theorem maxCutSize_doubleOver_of_indep {V : Type*} [Fintype V] [DecidableEq V] {I : Finset ℕ}
    {F : PartLabeledGraph V} [DecidableRel F.graph.Adj]
    (hindep : ∀ u v : V, IsKept I F u → IsKept I F v → ¬ F.graph.Adj u v) :
    (doubleOver I F).graph.maxCutSize = 2 * F.graph.maxCutSize := by
  apply le_antisymm
  · rw [SimpleGraph.maxCutSize_def, Finset.sup_le_iff]
    intro X _
    let XL : Finset V := by classical exact Finset.univ.filter fun u ↦ doubleOverLeftHom I F u ∈ X
    let XR : Finset V := by classical exact Finset.univ.filter fun u ↦ doubleOverRightHom I F u ∈ X
    have mem_XL : ∀ u : V, u ∈ XL ↔ doubleOverLeftHom I F u ∈ X := by
      intro u; classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    have mem_XR : ∀ u : V, u ∈ XR ↔ doubleOverRightHom I F u ∈ X := by
      intro u; classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    let f : ↥((doubleOver I F).graph.interedges X Xᶜ) →
        ↥(F.graph.interedges XL XLᶜ) ⊕ ↥(F.graph.interedges XR XRᶜ) := fun ⟨⟨a, b⟩, hd⟩ ↦
      have hadj : (doubleOver I F).graph.Adj a b := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at hd; exact hd.2
      let p := (doubleOverDartEquivOfIndep hindep).symm ⟨(a, b), hadj⟩
      if hb : p.1 = false then
        Sum.inl ⟨p.2.toProd, by
          rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_compl] at hd
          have heq := (doubleOverDartEquivOfIndep hindep).apply_symm_apply ⟨(a, b), hadj⟩
          change (if p.1 then _ else _) = _ at heq
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at heq
          have hfst : doubleOverLeftHom I F p.2.fst = a :=
            congrArg (fun z : (doubleOver I F).graph.Dart ↦ z.fst) heq
          have hsnd : doubleOverLeftHom I F p.2.snd = b :=
            congrArg (fun z : (doubleOver I F).graph.Dart ↦ z.snd) heq
          rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          exact ⟨⟨(mem_XL _).mpr (hfst ▸ hd.1.1),
            fun hmem ↦ hd.1.2 (hsnd ▸ (mem_XL _).mp hmem)⟩, p.2.adj⟩⟩
      else
        Sum.inr ⟨p.2.toProd, by
          have hb' : p.1 = true := Bool.eq_true_of_not_eq_false hb
          rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product,
            Finset.mem_compl] at hd
          have heq := (doubleOverDartEquivOfIndep hindep).apply_symm_apply ⟨(a, b), hadj⟩
          change (if p.1 then _ else _) = _ at heq
          simp only [hb', ↓reduceIte] at heq
          have hfst : doubleOverRightHom I F p.2.fst = a :=
            congrArg (fun z : (doubleOver I F).graph.Dart ↦ z.fst) heq
          have hsnd : doubleOverRightHom I F p.2.snd = b :=
            congrArg (fun z : (doubleOver I F).graph.Dart ↦ z.snd) heq
          rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          exact ⟨⟨(mem_XR _).mpr (hfst ▸ hd.1.1),
            fun hmem ↦ hd.1.2 (hsnd ▸ (mem_XR _).mp hmem)⟩, p.2.adj⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hfeq
      have ha₁ : (doubleOver I F).graph.Adj a₁ b₁ := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at h₁; exact h₁.2
      have ha₂ : (doubleOver I F).graph.Adj a₂ b₂ := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at h₂; exact h₂.2
      have hp : (doubleOverDartEquivOfIndep hindep).symm ⟨(a₁, b₁), ha₁⟩ =
          (doubleOverDartEquivOfIndep hindep).symm ⟨(a₂, b₂), ha₂⟩ := by
        dsimp only [f] at hfeq
        cases hb₁ : ((doubleOverDartEquivOfIndep hindep).symm ⟨(a₁, b₁), ha₁⟩).1 <;>
          cases hb₂ : ((doubleOverDartEquivOfIndep hindep).symm ⟨(a₂, b₂), ha₂⟩).1
        · simp only [hb₁, hb₂, ↓reduceDIte] at hfeq
          exact Prod.ext (hb₁.trans hb₂.symm)
            (SimpleGraph.Dart.ext _ _ (congrArg Subtype.val (Sum.inl.inj hfeq)))
        · simp [hb₁, hb₂] at hfeq
        · simp [hb₁, hb₂] at hfeq
        · simp only [hb₁, hb₂, Bool.true_eq_false, ↓reduceDIte] at hfeq
          exact Prod.ext (hb₁.trans hb₂.symm)
            (SimpleGraph.Dart.ext _ _ (congrArg Subtype.val (Sum.inr.inj hfeq)))
      have hd := (doubleOverDartEquivOfIndep hindep).symm.injective hp
      have hprod : (a₁, b₁) = (a₂, b₂) :=
        congrArg (fun d : (doubleOver I F).graph.Dart ↦ d.toProd) hd
      exact Subtype.ext hprod
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_sum, Fintype.card_coe] at hcard
    have hL := F.graph.cutEdgeCount_compl_le_maxCutSize XL
    have hR := F.graph.cutEdgeCount_compl_le_maxCutSize XR
    rw [SimpleGraph.cutEdgeCount_def] at hL hR ⊢
    omega
  · obtain ⟨X₀, Y₀, hXY₀⟩ := F.graph.exists_isMaxCut
    have hcut0 : (F.graph.interedges X₀ X₀ᶜ).card = F.graph.maxCutSize := by
      have h := ((F.graph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY₀).2
      rwa [← hXY₀.1.compl_eq, SimpleGraph.cutEdgeCount_def] at h
    let X : Finset (DoubleOverVert I F) :=
      Finset.univ.filter fun z ↦ doubleOverFoldHom I F z ∈ X₀
    let g : Bool × ↥(F.graph.interedges X₀ X₀ᶜ) →
        ↥((doubleOver I F).graph.interedges X Xᶜ) := fun ⟨b, ⟨⟨u, v⟩, hd⟩⟩ ↦
      have hadj : F.graph.Adj u v := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at hd; exact hd.2
      let dart := doubleOverDartEquivOfIndep hindep (b, ⟨(u, v), hadj⟩)
      ⟨dart.toProd, by
        have hsym := (doubleOverDartEquivOfIndep hindep).symm_apply_apply (b, ⟨(u, v), hadj⟩)
        have hf1 : doubleOverFoldHom I F dart.fst = u :=
          congrArg (fun q : Bool × F.graph.Dart ↦ q.2.fst) hsym
        have hf2 : doubleOverFoldHom I F dart.snd = v :=
          congrArg (fun q : Bool × F.graph.Dart ↦ q.2.snd) hsym
        rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          at hd ⊢
        exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [X, hf1] using hd.1.1⟩,
          fun hmem ↦ hd.1.2 (by simpa [X, hf2] using (Finset.mem_filter.mp hmem).2)⟩,
          dart.adj⟩⟩
    have hginj : Function.Injective g := by
      rintro ⟨b₁, ⟨⟨u₁, v₁⟩, h₁⟩⟩ ⟨b₂, ⟨⟨u₂, v₂⟩, h₂⟩⟩ hgeq
      have hprod := congrArg Subtype.val hgeq
      dsimp only [g] at hprod
      have ha₁ : F.graph.Adj u₁ v₁ := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at h₁; exact h₁.2
      have ha₂ : F.graph.Adj u₂ v₂ := by
        rw [SimpleGraph.interedges_def, Finset.mem_filter] at h₂; exact h₂.2
      have hd : doubleOverDartEquivOfIndep hindep (b₁, ⟨(u₁, v₁), ha₁⟩) =
          doubleOverDartEquivOfIndep hindep (b₂, ⟨(u₂, v₂), ha₂⟩) :=
        SimpleGraph.Dart.ext _ _ hprod
      have hp := (doubleOverDartEquivOfIndep hindep).injective hd
      exact Prod.ext (congrArg (fun q : Bool × F.graph.Dart ↦ q.1) hp)
        (Subtype.ext (congrArg (fun q : Bool × F.graph.Dart ↦ q.2.toProd) hp))
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hcut0] at hcard
    exact hcard.trans ((doubleOver I F).graph.cutEdgeCount_compl_le_maxCutSize X)

private theorem indep_isKept_zero {V : Type*} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) :
    ∀ u v : V, IsKept ({0} : Finset ℕ) F u → IsKept ({0} : Finset ℕ) F v → ¬ F.graph.Adj u v := by
  intro u v hu hv
  rw [(isKept_zero_iff hu₀ u).mp hu, (isKept_zero_iff hu₀ v).mp hv]
  exact F.graph.loopless.irrefl u₀

private theorem indep_isKept_one_two_attachTwo {V : Type*} (F : PartLabeledGraph V) :
    ∀ x y : V ⊕ Fin 2, IsKept ({1, 2} : Finset ℕ) (attachTwo F) x →
      IsKept ({1, 2} : Finset ℕ) (attachTwo F) y → ¬ (attachTwo F).graph.Adj x y := by
  intro x y hx hy
  obtain ⟨j, rfl⟩ := (isKept_one_two_attachTwo x).mp hx
  obtain ⟨j', rfl⟩ := (isKept_one_two_attachTwo y).mp hy
  rw [attachTwo_def, attachLeaves_graph]
  exact attachLeavesGraph_adj_inr_inr 2 F j j'

end OperationParams

/-! ### 2. Explicit Parameter Table for Constructed Graphs -/

section ParameterTable

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for $T'$. -/
theorem params_graphTPrime {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) :
    vertexCount (graphTPrime T v₀) = vertexCount T + 1 ∧
      edgeCount (graphTPrime T v₀) = edgeCount T + 1 ∧
      (graphTPrime T v₀).maxCutSize = T.maxCutSize + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [graphTPrime_def, attachOne_def, vertexCount_attachLeaves, ofRooted_graph]
  · rw [graphTPrime_def, attachOne_def, edgeCount_attachLeaves (ofRooted_label_zero T v₀),
      ofRooted_graph]
  · exact (maxCutSize_eq_of_eq (graphTPrime_def T v₀)).trans
      ((maxCutSize_attachLeaves (ofRooted_label_zero T v₀)).trans
        (congrArg (· + 1) (maxCutSize_eq_of_eq (ofRooted_graph T v₀))))

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for $\mathrm{db}_0(T)$. -/
theorem params_graphDb0 {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) :
    vertexCount (graphDb0 T v₀) = 2 * vertexCount T - 1 ∧
      edgeCount (graphDb0 T v₀) = 2 * edgeCount T ∧
      (graphDb0 T v₀).maxCutSize = 2 * T.maxCutSize := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hv := vertexCount_doubleOver ({0} : Finset ℕ) (ofRooted T v₀)
  rw [card_isKept_zero h0, ofRooted_graph] at hv
  refine ⟨by rw [graphDb0_def]; omega, ?_, ?_⟩
  · rw [graphDb0_def, edgeCount_doubleOver_of_indep (indep_isKept_zero h0), ofRooted_graph]
  · exact (maxCutSize_eq_of_eq (graphDb0_def T v₀)).trans
      ((maxCutSize_doubleOver_of_indep (indep_isKept_zero h0)).trans
        (congrArg (2 * ·) (maxCutSize_eq_of_eq (ofRooted_graph T v₀))))

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for $\mathrm{db}_{0,1}(T')$. -/
theorem params_graphDb01TPrime {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) :
    vertexCount (graphDb01TPrime T v₀) = 2 * vertexCount T ∧
      edgeCount (graphDb01TPrime T v₀) = 2 * edgeCount T + 1 ∧
      (graphDb01TPrime T v₀).maxCutSize = 2 * T.maxCutSize + 1 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have e := doubleOverZeroOneAttachOneIso h0
  have h0' := doubleOver_zero_label_zero h0
  obtain ⟨hn, hm, hb⟩ := params_graphDb0 T v₀
  have hpos : 1 ≤ vertexCount T := by
    rw [vertexCount_eq_card]; exact Fintype.card_pos_iff.mpr ⟨v₀⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [graphDb01TPrime_def, Iso.vertexCount_eq e, attachOne_def, vertexCount_attachLeaves,
      ← graphDb0_def]
    omega
  · rw [graphDb01TPrime_def, Iso.edgeCount_eq e, attachOne_def, edgeCount_attachLeaves h0',
      ← graphDb0_def]
    omega
  · calc (graphDb01TPrime T v₀).maxCutSize
        = (doubleOver ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))).graph.maxCutSize :=
          maxCutSize_eq_of_eq (graphDb01TPrime_def T v₀)
      _ = (attachOne (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph.maxCutSize :=
          SimpleGraph.Iso.maxCutSize_eq e
      _ = (attachLeaves 1 (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph.maxCutSize :=
          maxCutSize_eq_of_eq rfl
      _ = (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)).graph.maxCutSize + 1 :=
          maxCutSize_attachLeaves h0'
      _ = (graphDb0 T v₀).maxCutSize + 1 :=
          congrArg (· + 1) (maxCutSize_eq_of_eq (graphDb0_def T v₀).symm)
      _ = 2 * T.maxCutSize + 1 := by omega

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for
$\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$. -/
theorem params_graphTripleTwoThird {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) :
    vertexCount (graphTripleTwoThird T v₀) = 8 * vertexCount T - 4 ∧
      edgeCount (graphTripleTwoThird T v₀) = 8 * edgeCount T + 4 ∧
      (graphTripleTwoThird T v₀).maxCutSize = 8 * T.maxCutSize + 4 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  let F₁ := doubleOver ({0} : Finset ℕ) (ofRooted T v₀)
  have h1 := doubleOver_zero_label_zero h0
  let F₂ := doubleOver ({0} : Finset ℕ) F₁
  have h2 := doubleOver_zero_label_zero h1
  have hpos : 1 ≤ vertexCount T := by
    rw [vertexCount_eq_card]; exact Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv1 := vertexCount_doubleOver ({0} : Finset ℕ) (ofRooted T v₀)
  rw [card_isKept_zero h0, ofRooted_graph] at hv1
  have hv2 := vertexCount_doubleOver ({0} : Finset ℕ) F₁
  rw [card_isKept_zero h1] at hv2
  have hv3 := vertexCount_doubleOver ({1, 2} : Finset ℕ) (attachTwo F₂)
  rw [card_isKept_one_two_attachTwo F₂, attachTwo_def, vertexCount_attachLeaves] at hv3
  dsimp only [F₁, F₂] at hv1 hv2 hv3
  refine ⟨?_, ?_, ?_⟩
  · rw [graphTripleTwoThird_def, attachTwo_def]; omega
  · rw [graphTripleTwoThird_def,
      edgeCount_doubleOver_of_indep (indep_isKept_one_two_attachTwo F₂),
      attachTwo_def, edgeCount_attachLeaves h2,
      edgeCount_doubleOver_of_indep (indep_isKept_zero h1),
      edgeCount_doubleOver_of_indep (indep_isKept_zero h0), ofRooted_graph]
    omega
  · calc (graphTripleTwoThird T v₀).maxCutSize
        = (doubleOver ({1, 2} : Finset ℕ) (attachTwo F₂)).graph.maxCutSize :=
          maxCutSize_eq_of_eq (graphTripleTwoThird_def T v₀)
      _ = 2 * (attachTwo F₂).graph.maxCutSize :=
          maxCutSize_doubleOver_of_indep (indep_isKept_one_two_attachTwo F₂)
      _ = 2 * (attachLeaves 2 F₂).graph.maxCutSize :=
          congrArg (2 * ·) (maxCutSize_eq_of_eq rfl)
      _ = 2 * (F₂.graph.maxCutSize + 2) :=
          congrArg (2 * ·) (maxCutSize_attachLeaves h2)
      _ = 2 * (2 * F₁.graph.maxCutSize + 2) := by
          rw [maxCutSize_doubleOver_of_indep (indep_isKept_zero h1)]
      _ = 2 * (2 * (2 * (ofRooted T v₀).graph.maxCutSize) + 2) := by
          rw [maxCutSize_doubleOver_of_indep (indep_isKept_zero h0)]
      _ = 8 * T.maxCutSize + 4 := by
          rw [maxCutSize_eq_of_eq (ofRooted_graph T v₀)]; ring

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for
$\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$. -/
theorem params_graphTripleThreeThird {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) :
    vertexCount (graphTripleThreeThird T v₀) = 8 * vertexCount T ∧
      edgeCount (graphTripleThreeThird T v₀) = 4 * edgeCount T + 4 + 4 * vertexCount T ∧
      (graphTripleThreeThird T v₀).maxCutSize = 4 * T.maxCutSize + 4 + 4 * vertexCount T := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  let FN := attachLeaves (Fintype.card V) (ofRooted T v₀)
  have hN : FN.label 0 = some (Sum.inl v₀) := by
    dsimp only [FN]; rw [attachLeaves_label_zero, h0]; rfl
  let DFN := doubleOver ({0} : Finset ℕ) FN
  have hD := doubleOver_zero_label_zero hN
  have hvt : Fintype.card V = vertexCount T := (vertexCount_eq_card T).symm
  have hpos : 1 ≤ vertexCount T := by
    rw [vertexCount_eq_card]; exact Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv1 := vertexCount_doubleOver ({0} : Finset ℕ) FN
  rw [card_isKept_zero hN, vertexCount_attachLeaves, ofRooted_graph] at hv1
  have hv2 := vertexCount_doubleOver ({1, 2} : Finset ℕ) (attachTwo DFN)
  rw [card_isKept_one_two_attachTwo DFN, attachTwo_def, vertexCount_attachLeaves] at hv2
  dsimp only [FN, DFN] at hv1 hv2
  refine ⟨?_, ?_, ?_⟩
  · rw [graphTripleThreeThird_def, attachTwo_def]; omega
  · rw [graphTripleThreeThird_def,
      edgeCount_doubleOver_of_indep (indep_isKept_one_two_attachTwo DFN),
      attachTwo_def, edgeCount_attachLeaves hD,
      edgeCount_doubleOver_of_indep (indep_isKept_zero hN),
      edgeCount_attachLeaves h0, ofRooted_graph]
    omega
  · calc (graphTripleThreeThird T v₀).maxCutSize
        = (doubleOver ({1, 2} : Finset ℕ) (attachTwo DFN)).graph.maxCutSize :=
          maxCutSize_eq_of_eq (graphTripleThreeThird_def T v₀)
      _ = 2 * (attachTwo DFN).graph.maxCutSize :=
          maxCutSize_doubleOver_of_indep (indep_isKept_one_two_attachTwo DFN)
      _ = 2 * (attachLeaves 2 DFN).graph.maxCutSize :=
          congrArg (2 * ·) (maxCutSize_eq_of_eq rfl)
      _ = 2 * (DFN.graph.maxCutSize + 2) :=
          congrArg (2 * ·) (maxCutSize_attachLeaves hD)
      _ = 2 * (2 * FN.graph.maxCutSize + 2) := by
          rw [maxCutSize_doubleOver_of_indep (indep_isKept_zero hN)]
      _ = 2 * (2 * ((ofRooted T v₀).graph.maxCutSize + Fintype.card V) + 2) := by
          rw [maxCutSize_attachLeaves h0]
      _ = 4 * T.maxCutSize + 4 + 4 * vertexCount T := by
          rw [maxCutSize_eq_of_eq (ofRooted_graph T v₀), hvt]; ring

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for the single edge `⊤` on `Fin 2`. -/
theorem params_top_fin_two :
    vertexCount (⊤ : SimpleGraph (Fin 2)) = 2 ∧
      edgeCount (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).maxCutSize = 1 := by
  have hm : edgeCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
    rw [edgeCount_eq_card_edgeFinset]; decide
  have hb : (⊤ : SimpleGraph (Fin 2)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk id fun {u v} huv ↦ huv⟩
  exact ⟨by simp [vertexCount_eq_card], hm,
    ((maxCutSize_eq_edgeCount_iff_isBipartite _).mpr hb).trans hm⟩

/-- Parameter formulas `(vertexCount, edgeCount, maxCutSize)` for even cycles `cycleGraph (2 * a)`
with $a \ge 2$. -/
theorem params_cycleGraph_even {a : ℕ} (ha : 2 ≤ a) :
    vertexCount (SimpleGraph.cycleGraph (2 * a)) = 2 * a ∧
      edgeCount (SimpleGraph.cycleGraph (2 * a)) = 2 * a ∧
      (SimpleGraph.cycleGraph (2 * a)).maxCutSize = 2 * a := by
  have hm : edgeCount (SimpleGraph.cycleGraph (2 * a)) = 2 * a := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * a = k + 3 := ⟨2 * a - 3, by omega⟩
    rw [hk, edgeCount_eq_card_edgeFinset]
    have hsum := (SimpleGraph.cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
    simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hbip : (SimpleGraph.cycleGraph (2 * a)).IsBipartite :=
    SimpleGraph.IsBipartite.cycleGraph_of_even ⟨a, by ring⟩
  exact ⟨by simp, hm, ((maxCutSize_eq_edgeCount_iff_isBipartite _).mpr hbip).trans hm⟩

end ParameterTable

/-! ### 3. Connectedness and Chromatic-Number Preservation -/

section ConnectedAndChromatic

private theorem connected_attachLeaves {V : Type*} {k : ℕ} {F : PartLabeledGraph V} {u₀ : V}
    (hconn : F.graph.Connected) (hu₀ : F.label 0 = some u₀) :
    (attachLeaves k F).graph.Connected := by
  have : Nonempty (V ⊕ Fin k) := ⟨Sum.inl u₀⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach : ∀ z : V ⊕ Fin k, (attachLeaves k F).graph.Reachable (Sum.inl u₀) z := by
    rintro (u | j)
    · simpa only [attachLeavesInlHom_apply] using (hconn u₀ u).map (attachLeavesInlHom k F)
    · exact SimpleGraph.Adj.reachable (by
        rw [attachLeaves_graph, attachLeavesGraph_adj_inl_inr]; exact hu₀)
  exact (hreach x).symm.trans (hreach y)

private theorem connected_doubleOver {V : Type*} {I : Finset ℕ} {F : PartLabeledGraph V} {u₀ : V}
    (hconn : F.graph.Connected) (hu₀ : IsKept I F u₀) :
    (doubleOver I F).graph.Connected := by
  let w₀ : DoubleOverVert I F := .shared ⟨u₀, hu₀⟩
  have : Nonempty (DoubleOverVert I F) := ⟨w₀⟩
  refine ⟨fun x y ↦ ?_⟩
  have hL : doubleOverLeftHom I F u₀ = w₀ := doubleOverLeftHom_apply_of_isKept hu₀
  have hR : doubleOverRightHom I F u₀ = w₀ := doubleOverRightHom_apply_of_isKept hu₀
  have hreach : ∀ z : DoubleOverVert I F, (doubleOver I F).graph.Reachable w₀ z := by
    rintro (⟨u, hu⟩ | ⟨u, hnu⟩ | ⟨u, hnu⟩)
    · have hr := (hconn u₀ u).map (doubleOverLeftHom I F)
      rwa [hL, doubleOverLeftHom_apply_of_isKept hu] at hr
    · have hr := (hconn u₀ u).map (doubleOverLeftHom I F)
      rwa [hL, doubleOverLeftHom_apply_of_not_isKept hnu] at hr
    · have hr := (hconn u₀ u).map (doubleOverRightHom I F)
      rwa [hR, doubleOverRightHom_apply_of_not_isKept hnu] at hr
  exact (hreach x).symm.trans (hreach y)

/-- If $T$ is connected, then $T'$ is connected. -/
theorem connected_graphTPrime {V : Type*} {T : SimpleGraph V} (hconn : T.Connected) (v₀ : V) :
    (graphTPrime T v₀).Connected := by
  have hc0 : (ofRooted T v₀).graph.Connected := by rwa [ofRooted_graph]
  rw [graphTPrime_def]
  exact connected_attachLeaves hc0 (ofRooted_label_zero T v₀)

/-- If $T$ is connected, then $\mathrm{db}_{0,1}(T')$ is connected. -/
theorem connected_graphDb01TPrime {V : Type*} {T : SimpleGraph V} (hconn : T.Connected) (v₀ : V) :
    (graphDb01TPrime T v₀).Connected := by
  have hc0 : (ofRooted T v₀).graph.Connected := by rwa [ofRooted_graph]
  rw [graphDb01TPrime_def]
  exact connected_doubleOver (connected_attachLeaves hc0 (ofRooted_label_zero T v₀))
    ((isKept_iff _ _ (Sum.inr 0)).mpr ⟨1, by simp, by simp [attachOne_def]⟩)

/-- If $T$ is connected, then $\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$ is connected. -/
theorem connected_graphTripleTwoThird {V : Type*} {T : SimpleGraph V} (hconn : T.Connected)
    (v₀ : V) : (graphTripleTwoThird T v₀).Connected := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have h2 := doubleOver_zero_label_zero h1
  have hc0 : (ofRooted T v₀).graph.Connected := by rwa [ofRooted_graph]
  have hc1 := connected_doubleOver (I := {0}) (F := ofRooted T v₀) hc0
    ((isKept_iff _ _ _).mpr ⟨0, Finset.mem_singleton_self 0, h0⟩)
  have hc2 := connected_doubleOver (I := {0}) hc1
    ((isKept_iff _ _ _).mpr ⟨0, Finset.mem_singleton_self 0, h1⟩)
  rw [graphTripleTwoThird_def]
  exact connected_doubleOver (connected_attachLeaves hc2 h2)
    ((isKept_one_two_attachTwo (Sum.inr 0)).mpr ⟨0, rfl⟩)

/-- If $T$ is connected, then $\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$ is connected. -/
theorem connected_graphTripleThreeThird {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) (v₀ : V) : (graphTripleThreeThird T v₀).Connected := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves (Fintype.card V) (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hD := doubleOver_zero_label_zero hN
  have hc0 : (ofRooted T v₀).graph.Connected := by rwa [ofRooted_graph]
  have hcN := connected_attachLeaves (k := Fintype.card V) hc0 h0
  have hcD := connected_doubleOver (I := {0}) hcN
    ((isKept_iff _ _ _).mpr ⟨0, Finset.mem_singleton_self 0, hN⟩)
  rw [graphTripleThreeThird_def]
  exact connected_doubleOver (connected_attachLeaves hcD hD)
    ((isKept_one_two_attachTwo (Sum.inr 0)).mpr ⟨0, rfl⟩)

/-- The single-edge graph `⊤` on `Fin 2` is connected. -/
theorem connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  SimpleGraph.connected_top

/-- Every cycle graph `cycleGraph n` on $n \ge 2$ vertices is connected. -/
theorem connected_cycleGraph {n : ℕ} (hn : 2 ≤ n) : (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : Nonempty (Fin (m + 2)) := ⟨0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ k : ℕ, (hk : k < m + 2) →
      (SimpleGraph.cycleGraph (m + 2)).Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      intro hk
      refine (ih (Nat.lt_of_succ_lt hk)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.cycleGraph_adj]
      right
      ext
      rw [Fin.sub_val_of_le (Nat.le_succ k)]
      have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_succ_succ m)
      dsimp only
      rw [h1]
      omega
  exact (hreach u.1 u.2).symm.trans (hreach v.1 v.2)

/-- Doubling over any label set preserves chromatic number unconditionally via the retraction
onto $F$. -/
theorem chromaticNumber_doubleOver {V : Type*} (I : Finset ℕ) (F : PartLabeledGraph V) :
    (doubleOver I F).graph.chromaticNumber = F.graph.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom (doubleOverFoldHom I F))
    (SimpleGraph.chromaticNumber_mono_of_hom (doubleOverLeftHom I F))

/-- Attaching leaves preserves chromatic number whenever `2 ≤ F.graph.chromaticNumber`. -/
theorem chromaticNumber_attachLeaves {V : Type*} {k : ℕ} {F : PartLabeledGraph V} {u₀ : V}
    (hu₀ : F.label 0 = some u₀) (hχ : 2 ≤ F.graph.chromaticNumber) :
    (attachLeaves k F).graph.chromaticNumber = F.graph.chromaticNumber := by
  apply le_antisymm _ (SimpleGraph.chromaticNumber_mono_of_hom (attachLeavesInlHom k F))
  refine SimpleGraph.chromaticNumber_le_of_forall_imp fun n ⟨C⟩ ↦ ?_
  have hn2 : 2 ≤ n := by
    have hle := C.colorable.chromaticNumber_le
    rw [Fintype.card_fin] at hle
    exact_mod_cast hχ.trans hle
  let alt : Fin n := if (C u₀).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have halt : alt ≠ C u₀ := by
    dsimp only [alt]
    split_ifs with h0 <;> intro heq <;> have := congrArg Fin.val heq <;> simp_all
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim C (fun _ ↦ alt)) ?_⟩
  intro x y hxy
  rw [attachLeaves_graph] at hxy
  rcases x with u | j <;> rcases y with v | j'
  · rw [attachLeavesGraph_adj_inl_inl] at hxy; exact C.valid hxy
  · rw [attachLeavesGraph_adj_inl_inr] at hxy
    cases Option.some.inj (hu₀.symm.trans hxy); exact halt.symm
  · rw [attachLeavesGraph_adj_inr_inl] at hxy
    cases Option.some.inj (hu₀.symm.trans hxy); exact halt
  · exact False.elim (attachLeavesGraph_adj_inr_inr k F j j' hxy)

/-- When $2 \le \chi(T)$, $T'$ has the same chromatic number as $T$. -/
theorem chromaticNumber_graphTPrime {V : Type*} {T : SimpleGraph V} (v₀ : V)
    (hχ : 2 ≤ T.chromaticNumber) : (graphTPrime T v₀).chromaticNumber = T.chromaticNumber := by
  have hχ0 : 2 ≤ (ofRooted T v₀).graph.chromaticNumber := by rwa [ofRooted_graph]
  rw [graphTPrime_def]
  exact (chromaticNumber_attachLeaves (ofRooted_label_zero T v₀) hχ0).trans (by rw [ofRooted_graph])

/-- When $2 \le \chi(T)$, $\mathrm{db}_{0,1}(T')$ has the same chromatic number as $T$. -/
theorem chromaticNumber_graphDb01TPrime {V : Type*} {T : SimpleGraph V} (v₀ : V)
    (hχ : 2 ≤ T.chromaticNumber) :
    (graphDb01TPrime T v₀).chromaticNumber = T.chromaticNumber := by
  have hχ0 : 2 ≤ (ofRooted T v₀).graph.chromaticNumber := by rwa [ofRooted_graph]
  rw [graphDb01TPrime_def, chromaticNumber_doubleOver]
  exact (chromaticNumber_attachLeaves (ofRooted_label_zero T v₀) hχ0).trans (by rw [ofRooted_graph])

/-- When $2 \le \chi(T)$, $\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$ has the same chromatic number
as $T$. -/
theorem chromaticNumber_graphTripleTwoThird {V : Type*} {T : SimpleGraph V} (v₀ : V)
    (hχ : 2 ≤ T.chromaticNumber) :
    (graphTripleTwoThird T v₀).chromaticNumber = T.chromaticNumber := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have h2 := doubleOver_zero_label_zero h1
  have hχ0 : 2 ≤ (ofRooted T v₀).graph.chromaticNumber := by rwa [ofRooted_graph]
  have hχ1 : 2 ≤ (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)).graph.chromaticNumber := by
    rwa [chromaticNumber_doubleOver]
  have hχ2 : 2 ≤ (doubleOver ({0} : Finset ℕ)
      (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph.chromaticNumber := by
    rwa [chromaticNumber_doubleOver]
  rw [graphTripleTwoThird_def, chromaticNumber_doubleOver, chromaticNumber_attachLeaves h2 hχ2,
    chromaticNumber_doubleOver, chromaticNumber_doubleOver, ofRooted_graph]

/-- When $2 \le \chi(T)$, $\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$ has the same chromatic
number as $T$. -/
theorem chromaticNumber_graphTripleThreeThird {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hχ : 2 ≤ T.chromaticNumber) :
    (graphTripleThreeThird T v₀).chromaticNumber = T.chromaticNumber := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves (Fintype.card V) (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hD := doubleOver_zero_label_zero hN
  have hχ0 : 2 ≤ (ofRooted T v₀).graph.chromaticNumber := by rwa [ofRooted_graph]
  have hχN : 2 ≤ (attachLeaves (Fintype.card V) (ofRooted T v₀)).graph.chromaticNumber := by
    rwa [chromaticNumber_attachLeaves h0 hχ0]
  have hχD : 2 ≤ (doubleOver ({0} : Finset ℕ)
      (attachLeaves (Fintype.card V) (ofRooted T v₀))).graph.chromaticNumber := by
    rwa [chromaticNumber_doubleOver]
  rw [graphTripleThreeThird_def, chromaticNumber_doubleOver, chromaticNumber_attachLeaves hD hχD,
    chromaticNumber_doubleOver, chromaticNumber_attachLeaves h0 hχ0, ofRooted_graph]

end ConnectedAndChromatic

end Papers.arxiv_2312_05969
