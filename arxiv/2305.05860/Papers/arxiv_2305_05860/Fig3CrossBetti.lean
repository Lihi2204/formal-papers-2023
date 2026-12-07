module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Multiplex
public import Papers.arxiv_2305_05860.CrossHomology
public import Papers.arxiv_2305_05860.CrossKitesCones

import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Cross-Betti Vectors of the Synthetic Bicomplex of Figure 3

Complete formal verification of all five cross-Betti vectors reported in the paper for the
14-node `2`-dimensional crossimplicial bicomplex `fig3Bicomplex` (`cross-hom.tex:253`):
`\beta_{0,-1} = (2, 3)`, `\beta_{-1,0} = (2, 1)`, `\beta_{1,-1} = (1, 6)`,
`\beta_{-1,1} = (5, 0)`, and `\beta_{0,0} = (3, 2)`.

## Main declarations

- `Papers.arxiv_2305_05860.bettiTop_fig3Bicomplex_zero_neg_one`,
  `Papers.arxiv_2305_05860.bettiBot_fig3Bicomplex_zero_neg_one`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig3Bicomplex_zero_neg_one`.
- `Papers.arxiv_2305_05860.bettiTop_fig3Bicomplex_neg_one_zero`,
  `Papers.arxiv_2305_05860.bettiBot_fig3Bicomplex_neg_one_zero`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig3Bicomplex_neg_one_zero`.
- `Papers.arxiv_2305_05860.bettiTop_fig3Bicomplex_one_neg_one`,
  `Papers.arxiv_2305_05860.bettiBot_fig3Bicomplex_one_neg_one`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig3Bicomplex_one_neg_one`.
- `Papers.arxiv_2305_05860.bettiTop_fig3Bicomplex_neg_one_one`,
  `Papers.arxiv_2305_05860.bettiBot_fig3Bicomplex_neg_one_one`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig3Bicomplex_neg_one_one`.
- `Papers.arxiv_2305_05860.bettiTop_fig3Bicomplex_zero_zero`,
  `Papers.arxiv_2305_05860.bettiBot_fig3Bicomplex_zero_zero`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig3Bicomplex_zero_zero`.

## Source correspondence

- `cross-hom.tex:253`: `\beta^{(1)}_{0,-1} = 2`, `\beta^{(2)}_{0,-1} = 3`,
  `\beta^{(1)}_{-1,0} = 2`, `\beta^{(2)}_{-1,0} = 1`, `\beta^{(1)}_{1,-1} = 1`,
  `\beta^{(2)}_{1,-1} = 6`, `\beta^{(1)}_{-1,1} = 5`, `\beta^{(2)}_{-1,1} = 0`,
  `\beta^{(1)}_{0,0} = 3`, `\beta^{(2)}_{0,0} = 2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

section Fig3CrossBetti

private theorem subsingleton_of_eq_singleton {α : Type*} (P : α → Prop) (a : α)
    (h : ∀ x, P x → x = a) : Subsingleton {x : α // P x} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((h x hx).trans (h y hy).symm)⟩

/-- Top `(0, -1)`-cross-Betti number of `fig3Bicomplex` is `2`. -/
theorem bettiTop_fig3Bicomplex_zero_neg_one : bettiTop fig3Bicomplex ℝ 0 (-1) = 2 :=
  (bettiTop_zero_neg_one fig3Bicomplex ℝ).trans card_connectedComponent_topGraph_fig3Bicomplex

/-- Bottom `(0, -1)`-cross-Betti number of `fig3Bicomplex` is `3` (top nodes `v^1_3, v^1_5, v^1_7`
have no cross-edges to `V₂`). -/
theorem bettiBot_fig3Bicomplex_zero_neg_one : bettiBot fig3Bicomplex ℝ 0 (-1) = 3 := by
  rw [bettiBot_zero_neg_one]
  have heq : {v₁ : Fin 8 | ∀ v₂ : Fin 6, ({v₁}, {v₂}) ∉ fig3Bicomplex} =
      (({3, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext v₁
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_fig3Bicomplex_zero_zero_iff]
    have hdec : ∀ v₁ : Fin 8, (∀ v₂ : Fin 6, (v₁, v₂) ∉ fig3CrossEdges) ↔
        v₁ = 3 ∨ v₁ = 5 ∨ v₁ = 7 := by decide
    exact hdec v₁
  rw [heq, Set.ncard_coe_finset]
  decide

/-- `\beta_{0,-1}(\mathrm{fig3Bicomplex}) = (2, 3)` (`cross-hom.tex:253`). -/
theorem crossBettiVector_fig3Bicomplex_zero_neg_one :
    crossBettiVector fig3Bicomplex ℝ 0 (-1) = (2, 3) := by
  rw [crossBettiVector_def, bettiTop_fig3Bicomplex_zero_neg_one,
    bettiBot_fig3Bicomplex_zero_neg_one]

/-- Top `(-1, 0)`-cross-Betti number of `fig3Bicomplex` is `2` (bottom nodes `v^2_0, v^2_3` have no
cross-edges to `V₁`). -/
theorem bettiTop_fig3Bicomplex_neg_one_zero : bettiTop fig3Bicomplex ℝ (-1) 0 = 2 := by
  rw [bettiTop_neg_one_zero]
  have heq : {v₂ : Fin 6 | ∀ v₁ : Fin 8, ({v₁}, {v₂}) ∉ fig3Bicomplex} =
      (({0, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext v₂
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_fig3Bicomplex_zero_zero_iff]
    have hdec : ∀ v₂ : Fin 6, (∀ v₁ : Fin 8, (v₁, v₂) ∉ fig3CrossEdges) ↔
        v₂ = 0 ∨ v₂ = 3 := by decide
    exact hdec v₂
  rw [heq, Set.ncard_coe_finset]
  decide

/-- Bottom `(-1, 0)`-cross-Betti number of `fig3Bicomplex` is `1`. -/
theorem bettiBot_fig3Bicomplex_neg_one_zero : bettiBot fig3Bicomplex ℝ (-1) 0 = 1 :=
  (bettiBot_neg_one_zero fig3Bicomplex ℝ).trans card_connectedComponent_botGraph_fig3Bicomplex

/-- `\beta_{-1,0}(\mathrm{fig3Bicomplex}) = (2, 1)` (`cross-hom.tex:253`). -/
theorem crossBettiVector_fig3Bicomplex_neg_one_zero :
    crossBettiVector fig3Bicomplex ℝ (-1) 0 = (2, 1) := by
  rw [crossBettiVector_def, bettiTop_fig3Bicomplex_neg_one_zero,
    bettiBot_fig3Bicomplex_neg_one_zero]

private theorem fig3_topComplex_card_le_three :
    ∀ σ ∈ fig3Bicomplex.topComplex, σ.card ≤ 3 := by
  intro σ hσ
  rcases hσ.2 with ⟨p, hp, hsub, _⟩ | h1
  · exact (Finset.card_le_card hsub).trans (by
      have hp3 : p.1.card + p.2.card ≤ 3 := by
        simp only [fig3Generators_def, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> decide
      omega)
  · simp only [Finset.card_empty, add_zero] at h1
    omega

private theorem fig3_topComplex_faceCount_zero : fig3Bicomplex.topComplex.faceCount 0 = 8 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset (Fin 8) |
      σ ∈ fig3Bicomplex.topComplex.toPreAbstractSimplicialComplex ∧ σ.card = 0 + 1} =
      ((Finset.univ.image (fun v : Fin 8 ↦ ({v} : Finset (Fin 8)))) : Set (Finset (Fin 8))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨fig3Bicomplex.topComplex.singleton_mem v, Finset.card_singleton v⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_fin]

private theorem fig3_topComplex_faceCount_one : fig3Bicomplex.topComplex.faceCount 1 = 8 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  suffices h : Set.ncard {σ : Finset (Fin 8) |
      σ ∈ fig3Bicomplex.topComplex.toPreAbstractSimplicialComplex ∧ σ.card = 1 + 1} =
      Nat.card (fig3Bicomplex.Cell 1 (-1)) by
    rw [h, card_cell_one_neg_one_fig3Bicomplex]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun σ ↦ ⟨(σ.1, ∅), ⟨σ.2.1.1, σ.2.1.2⟩, by simp [σ.2.2], by simp⟩
      invFun := fun c ↦
        have hc1 : 0 < c.1.1.card := by have := c.card_fst; omega
        ⟨c.1.1, ⟨Or.inl (Finset.card_pos.mp hc1),
          by have h0 : c.1.2 = ∅ := Finset.card_eq_zero.mp (by have := c.card_snd; omega)
             rw [← h0]; exact c.2.1.2⟩,
          by have := c.card_fst; omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun c ↦ CrossBicomplex.Cell.ext
        (Prod.ext rfl (Finset.card_eq_zero.mp (by have := c.card_snd; omega)).symm) }

private theorem fig3_topComplex_faceCount_two : fig3Bicomplex.topComplex.faceCount 2 = 1 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset (Fin 8) |
      σ ∈ fig3Bicomplex.topComplex.toPreAbstractSimplicialComplex ∧ σ.card = 2 + 1} =
      {({5, 6, 7} : Finset (Fin 8))} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hσ, hc⟩
      have hcell : (σ, (∅ : Finset (Fin 6))) ∈ fig3Bicomplex.crossimplices 2 (-1) :=
        ⟨⟨hσ.1, hσ.2⟩, by simp [hc], by simp⟩
      exact congrArg Prod.fst (mem_fig3Bicomplex_cell_two_neg_one_iff.mp hcell)
    · rintro rfl
      exact ⟨⟨by decide, (mem_fig3Bicomplex_cell_two_neg_one_iff.mpr rfl).1.2⟩, by decide⟩
  rw [heq, Set.ncard_singleton]

private theorem fig3_topComplex_bettiNumber_two :
    fig3Bicomplex.topComplex.bettiNumber ℝ 2 = 0 := by
  rw [AbstractSimplicialComplex.bettiNumber_def]
  have hker : LinearMap.ker (fig3Bicomplex.topComplex.orderedOutBoundary ℝ 2) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : TauCeti.OrderedSimplicialChain.boundary ℝ 1 z = 0 := hz
    rw [Submodule.mem_bot]
    ext c
    have hc_mem : (c.1.1, (∅ : Finset (Fin 6))) ∈ fig3Bicomplex.crossimplices 2 (-1) :=
      ⟨⟨c.1.2.1, c.1.2.2⟩, by exact_mod_cast c.2, by simp⟩
    have hc_eq : c.1.1 = {5, 6, 7} :=
      congrArg Prod.fst (mem_fig3Bicomplex_cell_two_neg_one_iff.mp hc_mem)
    have hz_single : z = Finsupp.single c (z c) := by
      ext d
      by_cases hdc : d = c
      · subst hdc; simp
      · exfalso
        have hd_mem : (d.1.1, (∅ : Finset (Fin 6))) ∈ fig3Bicomplex.crossimplices 2 (-1) :=
          ⟨⟨d.1.2.1, d.1.2.2⟩, by exact_mod_cast d.2, by simp⟩
        have hd_eq : d.1.1 = {5, 6, 7} :=
          congrArg Prod.fst (mem_fig3Bicomplex_cell_two_neg_one_iff.mp hd_mem)
        exact hdc (Subtype.ext (Subtype.ext (hd_eq.trans hc_eq.symm)))
    have hsing : TauCeti.OrderedSimplicialChain.boundary ℝ 1 (Finsupp.single c (z c)) =
        z c • TauCeti.OrderedSimplicialChain.boundary ℝ 1 (Finsupp.single c 1) := by
      have h1 : Finsupp.single c (z c) = z c • Finsupp.single c (1 : ℝ) := by simp
      rw [h1, map_smul]
    have hcoeff := congrArg (fun f ↦ f (c.face 0)) hz'
    rw [hz_single, hsing, TauCeti.OrderedSimplicialChain.boundary_single,
      Fin.sum_univ_three, Finsupp.zero_apply] at hcoeff
    have hne01 : c.face 0 ≠ c.face 1 := fun h ↦ by
      have := c.face_injective h; simp at this
    have hne02 : c.face 0 ≠ c.face 2 := fun h ↦ by
      have := c.face_injective h; simp at this
    simpa [hne01, hne02] using hcoeff
  have : Subsingleton (LinearMap.ker (fig3Bicomplex.topComplex.orderedOutBoundary ℝ 2)) := by
    rw [hker]; infer_instance
  have hle := Submodule.finrank_quotient_le
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
      (K := fig3Bicomplex.topComplex) ℝ 2) |>.comap
        (LinearMap.ker (fig3Bicomplex.topComplex.orderedOutBoundary ℝ 2)).subtype)
  have h0 :
      Module.finrank ℝ (LinearMap.ker (fig3Bicomplex.topComplex.orderedOutBoundary ℝ 2)) = 0 :=
    Module.finrank_zero_of_subsingleton
  change Module.finrank ℝ (LinearMap.ker (fig3Bicomplex.topComplex.orderedOutBoundary ℝ 2) ⧸ _) = 0
  omega

/-- Top `(1, -1)`-cross-Betti number of `fig3Bicomplex` is `1`. -/
theorem bettiTop_fig3Bicomplex_one_neg_one : bettiTop fig3Bicomplex ℝ 1 (-1) = 1 := by
  rw [bettiTop_one_neg_one]
  have hfaces : fig3Bicomplex.topComplex.faces.Finite := Set.toFinite _
  have hchi1 := fig3Bicomplex.topComplex.eulerChar_eq_sum_faceCount hfaces
    fig3_topComplex_card_le_three
  have hchi2 := fig3Bicomplex.topComplex.eulerChar_eq_sum_bettiNumber (𝔽 := ℝ) (d := 3)
    fig3_topComplex_card_le_three
  have hb0 : fig3Bicomplex.topComplex.bettiNumber ℝ 0 = 2 := by
    have h0 := (topCrossHomologyEquiv fig3Bicomplex ℝ 0).finrank_eq
    exact h0.symm.trans bettiTop_fig3Bicomplex_zero_neg_one
  have hb2 := fig3_topComplex_bettiNumber_two
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hchi1 hchi2
  rw [fig3_topComplex_faceCount_zero, fig3_topComplex_faceCount_one,
    fig3_topComplex_faceCount_two] at hchi1
  rw [hb0, hb2] at hchi2
  omega

/-- Bottom `(1, -1)`-cross-Betti number of `fig3Bicomplex` is `6` (`6` of the `8` top edges do not
form a top cross-triangle with any bottom node). -/
theorem bettiBot_fig3Bicomplex_one_neg_one : bettiBot fig3Bicomplex ℝ 1 (-1) = 6 := by
  rw [bettiBot_one_neg_one]
  let e := cellOneNegOneEquivEdgeSet fig3Bicomplex
  have he_symm_pair : ∀ (u v : Fin 8) (hed : s(u, v) ∈ fig3Bicomplex.topGraph.edgeSet),
      (e.symm ⟨s(u, v), hed⟩).1 = ({u, v}, (∅ : Finset (Fin 6))) := fun u v hed ↦ by
    change Sym2.lift ⟨fun (x y : Fin 8) ↦ (({x, y} : Finset (Fin 8)), (∅ : Finset (Fin 6))), _⟩
      s(u, v) = ({u, v}, ∅)
    rw [Sym2.lift_mk]
  have himg : e '' {c : fig3Bicomplex.Cell 1 (-1) | ∀ v₂ : Fin 6, (c.1.1, {v₂}) ∉ fig3Bicomplex} =
      {ed : fig3Bicomplex.topGraph.edgeSet |
        ed.1 ≠ s(0, 1) ∧ ed.1 ≠ s(1, 2)} := by
    ext ed
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun h01 ↦ hc 1 ?_, fun h12 ↦ hc 1 ?_⟩
      · have hed01 : s(0, 1) ∈ fig3Bicomplex.topGraph.edgeSet := h01 ▸ (e c).2
        have hc' : c = e.symm ⟨s(0, 1), hed01⟩ := e.eq_symm_apply.mpr (Subtype.ext h01)
        have hpair : c.1.1 = {0, 1} :=
          congrArg Prod.fst ((congrArg (fun d ↦ d.1) hc').trans (he_symm_pair 0 1 hed01))
        rw [hpair]; exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
      · have hed12 : s(1, 2) ∈ fig3Bicomplex.topGraph.edgeSet := h12 ▸ (e c).2
        have hc' : c = e.symm ⟨s(1, 2), hed12⟩ := e.eq_symm_apply.mpr (Subtype.ext h12)
        have hpair : c.1.1 = {1, 2} :=
          congrArg Prod.fst ((congrArg (fun d ↦ d.1) hc').trans (he_symm_pair 1 2 hed12))
        rw [hpair]; exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1
    · rintro ⟨hn01, hn12⟩
      refine ⟨e.symm ed, fun v₂ hmem ↦ ?_, e.apply_symm_apply ed⟩
      have hc2 : (((e.symm ed).1.1, ({v₂} : Finset (Fin 6))).1.card : ℤ) = 1 + 1 := by
        simpa using (e.symm ed).card_fst
      have hcard0 : (e.symm ed).1.2.card = 0 := by have := (e.symm ed).card_snd; omega
      have hsnd0 : (e.symm ed).1.2 = ∅ := Finset.card_eq_zero.mp hcard0
      rcases mem_fig3Bicomplex_cell_one_zero_iff.mp ⟨hmem, hc2, by simp⟩ with h | h
      · apply hn01
        have hed01 : s(0, 1) ∈ fig3Bicomplex.topGraph.edgeSet := by
          rw [topGraph_fig3Bicomplex, fig3TopGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
          decide
        have hfst : (e.symm ed).1.1 = {0, 1} := congrArg Prod.fst h
        have hpair : (e.symm ed).1 = ({0, 1}, (∅ : Finset (Fin 6))) := Prod.ext hfst hsnd0
        have hce : e.symm ed = e.symm ⟨s(0, 1), hed01⟩ :=
          CrossBicomplex.Cell.ext (hpair.trans (he_symm_pair 0 1 hed01).symm)
        exact congrArg Subtype.val (e.symm.injective hce)
      · apply hn12
        have hed12 : s(1, 2) ∈ fig3Bicomplex.topGraph.edgeSet := by
          rw [topGraph_fig3Bicomplex, fig3TopGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
          decide
        have hfst : (e.symm ed).1.1 = {1, 2} := congrArg Prod.fst h
        have hpair : (e.symm ed).1 = ({1, 2}, (∅ : Finset (Fin 6))) := Prod.ext hfst hsnd0
        have hce : e.symm ed = e.symm ⟨s(1, 2), hed12⟩ :=
          CrossBicomplex.Cell.ext (hpair.trans (he_symm_pair 1 2 hed12).symm)
        exact congrArg Subtype.val (e.symm.injective hce)
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  let rem : Finset (Sym2 (Fin 8)) := {s(1, 3), s(2, 3), s(3, 4), s(5, 6), s(6, 7), s(5, 7)}
  have hbij : Set.ncard {ed : fig3Bicomplex.topGraph.edgeSet |
      ed.1 ≠ s(0, 1) ∧ ed.1 ≠ s(1, 2)} = rem.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun ed _ ↦ ed.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rintro ⟨ed, hed⟩ ⟨hn01, hn12⟩
      rw [topGraph_fig3Bicomplex, fig3TopGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hed
      have hmem : ed ∈ fig3TopEdgeList := hed.1
      simp only [fig3TopEdgeList_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hn01
      · exact absurd rfl hn12
      · simp [rem]
      · simp [rem]
      · simp [rem]
      · simp [rem]
      · simp [rem]
      · simp [rem]
    · intro ed hed
      have hed' : ed ∈ fig3Bicomplex.topGraph.edgeSet := by
        rw [topGraph_fig3Bicomplex, fig3TopGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
        fin_cases ed <;> revert hed <;> decide
      have hne : ed ≠ s(0, 1) ∧ ed ≠ s(1, 2) := by
        fin_cases ed <;> revert hed <;> decide
      exact ⟨⟨ed, hed'⟩, hne, rfl⟩
  rw [hbij]
  decide

/-- `\beta_{1,-1}(\mathrm{fig3Bicomplex}) = (1, 6)` (`cross-hom.tex:253`). -/
theorem crossBettiVector_fig3Bicomplex_one_neg_one :
    crossBettiVector fig3Bicomplex ℝ 1 (-1) = (1, 6) := by
  rw [crossBettiVector_def, bettiTop_fig3Bicomplex_one_neg_one,
    bettiBot_fig3Bicomplex_one_neg_one]

/-- Top `(-1, 1)`-cross-Betti number of `fig3Bicomplex` is `5` (`5` of the `7` bottom edges do not
form a bottom cross-triangle with any top node). -/
theorem bettiTop_fig3Bicomplex_neg_one_one : bettiTop fig3Bicomplex ℝ (-1) 1 = 5 := by
  rw [bettiTop_neg_one_one]
  let e := cellNegOneOneEquivEdgeSet fig3Bicomplex
  have he_symm_pair : ∀ (u v : Fin 6) (hed : s(u, v) ∈ fig3Bicomplex.botGraph.edgeSet),
      (e.symm ⟨s(u, v), hed⟩).1 = ((∅ : Finset (Fin 8)), {u, v}) := fun u v hed ↦ by
    change (Sym2.lift ⟨fun (x y : Fin 6) ↦ (({x, y} : Finset (Fin 6)), (∅ : Finset (Fin 8))), _⟩
      s(u, v)).swap = ((∅ : Finset (Fin 8)), {u, v})
    rw [Sym2.lift_mk]; rfl
  have himg : e '' {c : fig3Bicomplex.Cell (-1) 1 | ∀ v₁ : Fin 8, ({v₁}, c.1.2) ∉ fig3Bicomplex} =
      {ed : fig3Bicomplex.botGraph.edgeSet |
        ed.1 ≠ s(1, 2) ∧ ed.1 ≠ s(4, 5)} := by
    ext ed
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun h12 ↦ hc 6 ?_, fun h45 ↦ hc 6 ?_⟩
      · have hed12 : s(1, 2) ∈ fig3Bicomplex.botGraph.edgeSet := h12 ▸ (e c).2
        have hc' : c = e.symm ⟨s(1, 2), hed12⟩ := e.eq_symm_apply.mpr (Subtype.ext h12)
        have hpair : c.1.2 = {1, 2} :=
          congrArg Prod.snd ((congrArg (fun d ↦ d.1) hc').trans (he_symm_pair 1 2 hed12))
        rw [hpair]; exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1
      · have hed45 : s(4, 5) ∈ fig3Bicomplex.botGraph.edgeSet := h45 ▸ (e c).2
        have hc' : c = e.symm ⟨s(4, 5), hed45⟩ := e.eq_symm_apply.mpr (Subtype.ext h45)
        have hpair : c.1.2 = {4, 5} :=
          congrArg Prod.snd ((congrArg (fun d ↦ d.1) hc').trans (he_symm_pair 4 5 hed45))
        rw [hpair]; exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inr rfl)).1
    · rintro ⟨hn12, hn45⟩
      refine ⟨e.symm ed, fun v₁ hmem ↦ ?_, e.apply_symm_apply ed⟩
      have hc2 : ((({v₁} : Finset (Fin 8)), (e.symm ed).1.2).2.card : ℤ) = 1 + 1 := by
        simpa using (e.symm ed).card_snd
      have hcard0 : (e.symm ed).1.1.card = 0 := by have := (e.symm ed).card_fst; omega
      have hfst0 : (e.symm ed).1.1 = ∅ := Finset.card_eq_zero.mp hcard0
      rcases mem_fig3Bicomplex_cell_zero_one_iff.mp ⟨hmem, by simp, hc2⟩ with h | h
      · apply hn12
        have hed12 : s(1, 2) ∈ fig3Bicomplex.botGraph.edgeSet := by
          rw [botGraph_fig3Bicomplex, fig3BotGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
          decide
        have hsnd : (e.symm ed).1.2 = {1, 2} := congrArg Prod.snd h
        have hpair : (e.symm ed).1 = ((∅ : Finset (Fin 8)), {1, 2}) := Prod.ext hfst0 hsnd
        have hce : e.symm ed = e.symm ⟨s(1, 2), hed12⟩ :=
          CrossBicomplex.Cell.ext (hpair.trans (he_symm_pair 1 2 hed12).symm)
        exact congrArg Subtype.val (e.symm.injective hce)
      · apply hn45
        have hed45 : s(4, 5) ∈ fig3Bicomplex.botGraph.edgeSet := by
          rw [botGraph_fig3Bicomplex, fig3BotGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
          decide
        have hsnd : (e.symm ed).1.2 = {4, 5} := congrArg Prod.snd h
        have hpair : (e.symm ed).1 = ((∅ : Finset (Fin 8)), {4, 5}) := Prod.ext hfst0 hsnd
        have hce : e.symm ed = e.symm ⟨s(4, 5), hed45⟩ :=
          CrossBicomplex.Cell.ext (hpair.trans (he_symm_pair 4 5 hed45).symm)
        exact congrArg Subtype.val (e.symm.injective hce)
  rw [← Set.ncard_image_of_injective _ e.injective, himg]
  let rem : Finset (Sym2 (Fin 6)) := {s(0, 1), s(0, 2), s(2, 3), s(3, 4), s(3, 5)}
  have hbij : Set.ncard {ed : fig3Bicomplex.botGraph.edgeSet |
      ed.1 ≠ s(1, 2) ∧ ed.1 ≠ s(4, 5)} = rem.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun ed _ ↦ ed.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rintro ⟨ed, hed⟩ ⟨hn12, hn45⟩
      rw [botGraph_fig3Bicomplex, fig3BotGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hed
      have hmem : ed ∈ fig3BotEdgeList := hed.1
      simp only [fig3BotEdgeList_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [rem]
      · exact absurd rfl hn12
      · simp [rem]
      · simp [rem]
      · simp [rem]
      · exact absurd rfl hn45
      · simp [rem]
    · intro ed hed
      have hed' : ed ∈ fig3Bicomplex.botGraph.edgeSet := by
        rw [botGraph_fig3Bicomplex, fig3BotGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
        fin_cases ed <;> revert hed <;> decide
      have hne : ed ≠ s(1, 2) ∧ ed ≠ s(4, 5) := by
        fin_cases ed <;> revert hed <;> decide
      exact ⟨⟨ed, hed'⟩, hne, rfl⟩
  rw [hbij]
  decide

private theorem fig3_botComplex_card_le_three :
    ∀ σ ∈ fig3Bicomplex.botComplex, σ.card ≤ 3 := by
  intro σ hσ
  rcases hσ.2 with ⟨p, hp, _, hsub⟩ | h1
  · exact (Finset.card_le_card hsub).trans (by
      have hp3 : p.1.card + p.2.card ≤ 3 := by
        simp only [fig3Generators_def, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> decide
      omega)
  · simp only [Finset.card_empty, zero_add] at h1
    omega

private theorem fig3_botComplex_faceCount_zero : fig3Bicomplex.botComplex.faceCount 0 = 6 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset (Fin 6) |
      σ ∈ fig3Bicomplex.botComplex.toPreAbstractSimplicialComplex ∧ σ.card = 0 + 1} =
      ((Finset.univ.image (fun v : Fin 6 ↦ ({v} : Finset (Fin 6)))) : Set (Finset (Fin 6))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨fig3Bicomplex.botComplex.singleton_mem v, Finset.card_singleton v⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_fin]

private theorem fig3_botComplex_faceCount_one : fig3Bicomplex.botComplex.faceCount 1 = 7 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  suffices h : Set.ncard {σ : Finset (Fin 6) |
      σ ∈ fig3Bicomplex.botComplex.toPreAbstractSimplicialComplex ∧ σ.card = 1 + 1} =
      Nat.card (fig3Bicomplex.Cell (-1) 1) by
    rw [h, card_cell_neg_one_one_fig3Bicomplex]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun σ ↦ ⟨(∅, σ.1), ⟨σ.2.1.1, σ.2.1.2⟩, by simp, by simp [σ.2.2]⟩
      invFun := fun c ↦
        have hc2 : 0 < c.1.2.card := by have := c.card_snd; omega
        ⟨c.1.2, ⟨Or.inr (Finset.card_pos.mp hc2),
          by have h0 : c.1.1 = ∅ := Finset.card_eq_zero.mp (by have := c.card_fst; omega)
             rw [← h0]; exact c.2.1.2⟩,
          by have := c.card_snd; omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun c ↦ CrossBicomplex.Cell.ext
        (Prod.ext (Finset.card_eq_zero.mp (by have := c.card_fst; omega)).symm rfl) }

private theorem fig3_botComplex_faceCount_two : fig3Bicomplex.botComplex.faceCount 2 = 2 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset (Fin 6) |
      σ ∈ fig3Bicomplex.botComplex.toPreAbstractSimplicialComplex ∧ σ.card = 2 + 1} =
      (({({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}} : Finset (Finset (Fin 6))) :
        Set (Finset (Fin 6))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hσ, hc⟩
      have hcell : ((∅ : Finset (Fin 8)), σ) ∈ fig3Bicomplex.crossimplices (-1) 2 :=
        ⟨⟨hσ.1, hσ.2⟩, by simp, by simp [hc]⟩
      rcases mem_fig3Bicomplex_cell_neg_one_two_iff.mp hcell with h | h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (congrArg Prod.snd h)
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide, (mem_fig3Bicomplex_cell_neg_one_two_iff.mpr (Or.inl rfl)).1.2⟩,
          by decide⟩
      · exact ⟨⟨by decide, (mem_fig3Bicomplex_cell_neg_one_two_iff.mpr (Or.inr rfl)).1.2⟩,
          by decide⟩
  rw [heq, Set.ncard_coe_finset]
  decide

private theorem fig3_botComplex_bettiNumber_two :
    fig3Bicomplex.botComplex.bettiNumber ℝ 2 = 0 := by
  rw [AbstractSimplicialComplex.bettiNumber_def]
  have h012 : ({0, 1, 2} : Finset (Fin 6)) ∈ fig3Bicomplex.botComplex :=
    ⟨by decide, (mem_fig3Bicomplex_cell_neg_one_two_iff.mpr (Or.inl rfl)).1.2⟩
  have h345 : ({3, 4, 5} : Finset (Fin 6)) ∈ fig3Bicomplex.botComplex :=
    ⟨by decide, (mem_fig3Bicomplex_cell_neg_one_two_iff.mpr (Or.inr rfl)).1.2⟩
  let c0 : fig3Bicomplex.botComplex.RealizationCell 2 :=
    ⟨⟨{0, 1, 2}, h012⟩, by change ({0, 1, 2} : Finset (Fin 6)).card = 2 + 1; decide⟩
  let c1 : fig3Bicomplex.botComplex.RealizationCell 2 :=
    ⟨⟨{3, 4, 5}, h345⟩, by change ({3, 4, 5} : Finset (Fin 6)).card = 2 + 1; decide⟩
  have hne01 : c0 ≠ c1 := fun h ↦ by
    have hv := congrArg (fun c ↦ c.1.1) h
    have hdec : ({0, 1, 2} : Finset (Fin 6)) ≠ {3, 4, 5} := by decide
    exact hdec hv
  have hker : LinearMap.ker (fig3Bicomplex.botComplex.orderedOutBoundary ℝ 2) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : TauCeti.OrderedSimplicialChain.boundary ℝ 1 z = 0 := hz
    rw [Submodule.mem_bot]
    have hz_sum : z = Finsupp.single c0 (z c0) + Finsupp.single c1 (z c1) := by
      ext d
      have hd_mem : ((∅ : Finset (Fin 8)), d.1.1) ∈ fig3Bicomplex.crossimplices (-1) 2 :=
        ⟨⟨d.1.2.1, d.1.2.2⟩, by simp, by exact_mod_cast d.2⟩
      rcases mem_fig3Bicomplex_cell_neg_one_two_iff.mp hd_mem with h | h
      · have hdc0 : d = c0 := Subtype.ext (Subtype.ext (congrArg Prod.snd h))
        subst hdc0; simp [Finsupp.add_apply, hne01]
      · have hdc1 : d = c1 := Subtype.ext (Subtype.ext (congrArg Prod.snd h))
        subst hdc1; simp [Finsupp.add_apply, hne01.symm]
    have hdisj : ∀ (i j : Fin 3), c0.face i ≠ c1.face j := fun i j h ↦ by
      have hsub0 : (c0.face i).1.1 ⊆ ({0, 1, 2} : Finset (Fin 6)) := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _
      have hsub1 : (c1.face j).1.1 ⊆ ({3, 4, 5} : Finset (Fin 6)) := by
        rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _
      have hcard : 0 < (c0.face i).1.1.card := by have := (c0.face i).2; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
      have hx0 : x ∈ ({0, 1, 2} : Finset (Fin 6)) := hsub0 hx
      have hx1 : x ∈ ({3, 4, 5} : Finset (Fin 6)) := hsub1 (h ▸ hx)
      have hdec : ∀ x : Fin 6, x ∈ ({0, 1, 2} : Finset (Fin 6)) →
          x ∈ ({3, 4, 5} : Finset (Fin 6)) → False := by decide
      exact hdec x hx0 hx1
    have hbd_sum : TauCeti.OrderedSimplicialChain.boundary ℝ 1
        (Finsupp.single c0 (z c0) + Finsupp.single c1 (z c1)) =
        z c0 • TauCeti.OrderedSimplicialChain.boundary ℝ 1 (Finsupp.single c0 1) +
        z c1 • TauCeti.OrderedSimplicialChain.boundary ℝ 1 (Finsupp.single c1 1) := by
      have h1 : Finsupp.single c0 (z c0) = z c0 • Finsupp.single c0 (1 : ℝ) := by simp
      have h2 : Finsupp.single c1 (z c1) = z c1 • Finsupp.single c1 (1 : ℝ) := by simp
      rw [h1, h2, map_add, map_smul, map_smul]
    have hc0_zero : z c0 = 0 := by
      have hcoeff := congrArg (fun f ↦ f (c0.face 0)) hz'
      rw [hz_sum, hbd_sum, TauCeti.OrderedSimplicialChain.boundary_single,
        TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three, Fin.sum_univ_three,
        Finsupp.zero_apply, Finsupp.add_apply] at hcoeff
      have hne01' : c0.face 0 ≠ c0.face 1 := fun h ↦ by
        have := c0.face_injective h; simp at this
      have hne02' : c0.face 0 ≠ c0.face 2 := fun h ↦ by
        have := c0.face_injective h; simp at this
      simpa [hne01', hne02', hdisj 0 0, hdisj 0 1, hdisj 0 2] using hcoeff
    have hc1_zero : z c1 = 0 := by
      have hcoeff := congrArg (fun f ↦ f (c1.face 0)) hz'
      rw [hz_sum, hbd_sum, TauCeti.OrderedSimplicialChain.boundary_single,
        TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three, Fin.sum_univ_three,
        Finsupp.zero_apply, Finsupp.add_apply] at hcoeff
      have hne01' : c1.face 0 ≠ c1.face 1 := fun h ↦ by
        have := c1.face_injective h; simp at this
      have hne02' : c1.face 0 ≠ c1.face 2 := fun h ↦ by
        have := c1.face_injective h; simp at this
      simpa [hne01', hne02', (hdisj 0 0).symm, (hdisj 1 0).symm, (hdisj 2 0).symm] using hcoeff
    rw [hz_sum, hc0_zero, hc1_zero]; simp
  have : Subsingleton (LinearMap.ker (fig3Bicomplex.botComplex.orderedOutBoundary ℝ 2)) := by
    rw [hker]; infer_instance
  have hle := Submodule.finrank_quotient_le
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
      (K := fig3Bicomplex.botComplex) ℝ 2) |>.comap
        (LinearMap.ker (fig3Bicomplex.botComplex.orderedOutBoundary ℝ 2)).subtype)
  have h0 :
      Module.finrank ℝ (LinearMap.ker (fig3Bicomplex.botComplex.orderedOutBoundary ℝ 2)) = 0 :=
    Module.finrank_zero_of_subsingleton
  change Module.finrank ℝ (LinearMap.ker (fig3Bicomplex.botComplex.orderedOutBoundary ℝ 2) ⧸ _) = 0
  omega

/-- Bottom `(-1, 1)`-cross-Betti number of `fig3Bicomplex` is `0`. -/
theorem bettiBot_fig3Bicomplex_neg_one_one : bettiBot fig3Bicomplex ℝ (-1) 1 = 0 := by
  rw [bettiBot_neg_one_one]
  have hfaces : fig3Bicomplex.botComplex.faces.Finite := Set.toFinite _
  have hchi1 := fig3Bicomplex.botComplex.eulerChar_eq_sum_faceCount hfaces
    fig3_botComplex_card_le_three
  have hchi2 := fig3Bicomplex.botComplex.eulerChar_eq_sum_bettiNumber (𝔽 := ℝ) (d := 3)
    fig3_botComplex_card_le_three
  have hb0 : fig3Bicomplex.botComplex.bettiNumber ℝ 0 = 1 := by
    have h0 := (botCrossHomologyEquiv fig3Bicomplex ℝ 0).finrank_eq
    exact h0.symm.trans bettiBot_fig3Bicomplex_neg_one_zero
  have hb2 := fig3_botComplex_bettiNumber_two
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hchi1 hchi2
  rw [fig3_botComplex_faceCount_zero, fig3_botComplex_faceCount_one,
    fig3_botComplex_faceCount_two] at hchi1
  rw [hb0, hb2] at hchi2
  omega

/-- `\beta_{-1,1}(\mathrm{fig3Bicomplex}) = (5, 0)` (`cross-hom.tex:253`). -/
theorem crossBettiVector_fig3Bicomplex_neg_one_one :
    crossBettiVector fig3Bicomplex ℝ (-1) 1 = (5, 0) := by
  rw [crossBettiVector_def, bettiTop_fig3Bicomplex_neg_one_one,
    bettiBot_fig3Bicomplex_neg_one_one]

private theorem fig3_topFiber1_adj_iff (x y : fig3Bicomplex.topNeighborSet 1) :
    (fig3Bicomplex.topFiberComplex 1).oneSkeleton.Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
      (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
  constructor
  · rintro ⟨hne, _, hmem⟩
    have hmem' : ({x.1, y.1}, ({1} : Finset (Fin 6))) ∈ fig3Bicomplex := by
      simpa [Finset.map_insert] using hmem
    have hcard : ({x.1, y.1} : Finset (Fin 8)).card = 2 :=
      Finset.card_pair fun h ↦ hne (Subtype.ext h)
    have hne' : x.1 ≠ y.1 := fun h0 ↦ hne (Subtype.ext h0)
    rcases mem_fig3Bicomplex_cell_one_zero_iff.mp ⟨hmem', by simp [hcard], by simp⟩ with h | h
    · have hfst : ({x.1, y.1} : Finset (Fin 8)) = {0, 1} := congrArg Prod.fst h
      have hdec : ∀ a b : Fin 8, ({a, b} : Finset (Fin 8)) = {0, 1} → a ≠ b →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
      exact hdec x.1 y.1 hfst hne'
    · have hfst : ({x.1, y.1} : Finset (Fin 8)) = {1, 2} := congrArg Prod.fst h
      have hdec : ∀ a b : Fin 8, ({a, b} : Finset (Fin 8)) = {1, 2} → a ≠ b →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
      exact hdec x.1 y.1 hfst hne'
  · intro hcases
    have hne' : x.1 ≠ y.1 := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rw [hx, hy] <;> decide
    refine ⟨fun h ↦ hne' (congrArg Subtype.val h), Finset.insert_nonempty _ _, ?_⟩
    have hmem' : ({x.1, y.1}, ({1} : Finset (Fin 6))) ∈ fig3Bicomplex := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy]
        exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig3Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1
    simpa [Finset.map_insert] using hmem'

private theorem fig3_topFiber4_not_adj (x y : fig3Bicomplex.topNeighborSet 4) :
    ¬ (fig3Bicomplex.topFiberComplex 4).oneSkeleton.Adj x y := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
  rintro ⟨hne, _, hmem⟩
  have hmem' : ({x.1, y.1}, ({4} : Finset (Fin 6))) ∈ fig3Bicomplex := by
    simpa [Finset.map_insert] using hmem
  have hcard : ({x.1, y.1} : Finset (Fin 8)).card = 2 :=
    Finset.card_pair fun h ↦ hne (Subtype.ext h)
  rcases mem_fig3Bicomplex_cell_one_zero_iff.mp ⟨hmem', by simp [hcard], by simp⟩ with h | h
  · exact absurd (Finset.singleton_injective (congrArg Prod.snd h)) (by decide)
  · exact absurd (Finset.singleton_injective (congrArg Prod.snd h)) (by decide)

private def fig3TopFiber1Class (x : fig3Bicomplex.topNeighborSet 1) : Fin 3 :=
  if x.1.1 ≤ 2 then 0 else if x.1 = 4 then 1 else 2

private theorem fig3TopFiber1Class_inv :
    ∀ x y : fig3Bicomplex.topNeighborSet 1,
      (fig3Bicomplex.topFiberComplex 1).oneSkeleton.Adj x y →
        fig3TopFiber1Class x = fig3TopFiber1Class y := by
  intro x y hadj
  rw [fig3_topFiber1_adj_iff] at hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp [fig3TopFiber1Class, hx, hy]

private theorem fig3TopFiber1Class_walk {x y : fig3Bicomplex.topNeighborSet 1}
    (p : (fig3Bicomplex.topFiberComplex 1).oneSkeleton.Walk x y) :
    fig3TopFiber1Class x = fig3TopFiber1Class y := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (fig3TopFiber1Class_inv _ _ hadj).trans ih

private def fig3TopFiber1CompEquiv :
    (fig3Bicomplex.topFiberComplex 1).oneSkeleton.ConnectedComponent ≃ Fin 3 where
  toFun := SimpleGraph.ConnectedComponent.lift fig3TopFiber1Class
    (fun _ _ p _ ↦ fig3TopFiber1Class_walk p)
  invFun i :=
    let mk (u : Fin 8) (hu : (u, (1 : Fin 6)) ∈ fig3CrossEdges) :=
      (fig3Bicomplex.topFiberComplex 1).oneSkeleton.connectedComponentMk
        ⟨u, fig3Bicomplex.mem_topNeighborSet_iff.mpr ((mem_fig3Bicomplex_zero_zero_iff u 1).mpr hu)⟩
    if i = 0 then mk 0 (by decide) else if i = 1 then mk 4 (by decide) else mk 6 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨u, hu⟩ ↦ by
    have hx := (mem_fig3Bicomplex_zero_zero_iff u 1).mp (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
    have h01 : (fig3Bicomplex.topFiberComplex 1).oneSkeleton.Adj
        ⟨0, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide))⟩
        ⟨1, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩ :=
      (fig3_topFiber1_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have h12 : (fig3Bicomplex.topFiberComplex 1).oneSkeleton.Adj
        ⟨1, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩
        ⟨2, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 2 1).mpr (by decide))⟩ :=
      (fig3_topFiber1_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have mk01 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h01
    have mk12 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h12
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases u <;> revert hx <;> intro hx <;>
      first | contradiction | simp [fig3TopFiber1Class, ← mk01, ← mk12]
  right_inv i := by
    fin_cases i <;> simp [fig3TopFiber1Class]

private def fig3TopFiber4CompEquiv :
    (fig3Bicomplex.topFiberComplex 4).oneSkeleton.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun x : fig3Bicomplex.topNeighborSet 4 ↦ if x.1 = 4 then (0 : Fin 2) else 1)
    (fun _ _ p _ ↦ by
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (fig3_topFiber4_not_adj _ _))
  invFun i :=
    let mk (u : Fin 8) (hu : (u, (4 : Fin 6)) ∈ fig3CrossEdges) :=
      (fig3Bicomplex.topFiberComplex 4).oneSkeleton.connectedComponentMk
        ⟨u, fig3Bicomplex.mem_topNeighborSet_iff.mpr ((mem_fig3Bicomplex_zero_zero_iff u 4).mpr hu)⟩
    if i = 0 then mk 4 (by decide) else mk 6 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨u, hu⟩ ↦ by
    have hx := (mem_fig3Bicomplex_zero_zero_iff u 4).mp (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases u <;> revert hx <;> intro hx <;>
      first | contradiction | simp
  right_inv i := by
    fin_cases i <;> simp

/-- Connected-component count of each top fiber `(fig3Bicomplex.topFiberComplex v₂).oneSkeleton`. -/
theorem card_topFiber_comp_fig3 (v₂ : Fin 6) :
    Nat.card (fig3Bicomplex.topFiberComplex v₂).oneSkeleton.ConnectedComponent =
      if v₂ = 0 ∨ v₂ = 3 then 0 else if v₂ = 1 then 3 else if v₂ = 4 then 2 else 1 := by
  fin_cases v₂
  · have : IsEmpty (fig3Bicomplex.topNeighborSet 0) := ⟨fun ⟨u, hu⟩ ↦ by
      have hm := (mem_fig3Bicomplex_zero_zero_iff u 0).mp
        (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
      have hdec : ∀ u : Fin 8, (u, 0) ∈ fig3CrossEdges → False := by decide
      exact hdec u hm⟩
    have : IsEmpty (fig3Bicomplex.topFiberComplex 0).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig3TopFiber1CompEquiv).trans (Nat.card_fin 3)
  · have : Subsingleton (fig3Bicomplex.topNeighborSet 2) :=
      subsingleton_of_eq_singleton _ 6 fun u hu ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff u 2).mp
          (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 8, (u, 2) ∈ fig3CrossEdges → u = 6 := by decide
        exact hdec u hx
    have : Unique (fig3Bicomplex.topNeighborSet 2) :=
      { default := ⟨6, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 2).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig3Bicomplex.topFiberComplex 2).oneSkeleton.ConnectedComponent :=
      { default := (fig3Bicomplex.topFiberComplex 2).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : IsEmpty (fig3Bicomplex.topNeighborSet 3) := ⟨fun ⟨u, hu⟩ ↦ by
      have hm := (mem_fig3Bicomplex_zero_zero_iff u 3).mp
        (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
      have hdec : ∀ u : Fin 8, (u, 3) ∈ fig3CrossEdges → False := by decide
      exact hdec u hm⟩
    have : IsEmpty (fig3Bicomplex.topFiberComplex 3).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig3TopFiber4CompEquiv).trans (Nat.card_fin 2)
  · have : Subsingleton (fig3Bicomplex.topNeighborSet 5) :=
      subsingleton_of_eq_singleton _ 6 fun u hu ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff u 5).mp
          (fig3Bicomplex.mem_topNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 8, (u, 5) ∈ fig3CrossEdges → u = 6 := by decide
        exact hdec u hx
    have : Unique (fig3Bicomplex.topNeighborSet 5) :=
      { default := ⟨6, fig3Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 5).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig3Bicomplex.topFiberComplex 5).oneSkeleton.ConnectedComponent :=
      { default := (fig3Bicomplex.topFiberComplex 5).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp

private theorem fig3_botFiber4_not_adj (x y : fig3Bicomplex.botNeighborSet 4) :
    ¬ (fig3Bicomplex.botFiberComplex 4).oneSkeleton.Adj x y := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
  rintro ⟨hne, _, hmem⟩
  have hmem' : (({4} : Finset (Fin 8)), {x.1, y.1}) ∈ fig3Bicomplex := by
    simpa [Finset.map_insert] using hmem
  have hcard : ({x.1, y.1} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair fun h ↦ hne (Subtype.ext h)
  rcases mem_fig3Bicomplex_cell_zero_one_iff.mp ⟨hmem', by simp, by simp [hcard]⟩ with h | h
  · exact absurd (Finset.singleton_injective (congrArg Prod.fst h)) (by decide)
  · exact absurd (Finset.singleton_injective (congrArg Prod.fst h)) (by decide)

private theorem fig3_botFiber6_adj_iff (x y : fig3Bicomplex.botNeighborSet 6) :
    (fig3Bicomplex.botFiberComplex 6).oneSkeleton.Adj x y ↔
      (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) ∨
      (x.1 = 4 ∧ y.1 = 5) ∨ (x.1 = 5 ∧ y.1 = 4) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
  constructor
  · rintro ⟨hne, _, hmem⟩
    have hmem' : (({6} : Finset (Fin 8)), {x.1, y.1}) ∈ fig3Bicomplex := by
      simpa [Finset.map_insert] using hmem
    have hcard : ({x.1, y.1} : Finset (Fin 6)).card = 2 :=
      Finset.card_pair fun h ↦ hne (Subtype.ext h)
    have hne' : x.1 ≠ y.1 := fun h0 ↦ hne (Subtype.ext h0)
    rcases mem_fig3Bicomplex_cell_zero_one_iff.mp ⟨hmem', by simp, by simp [hcard]⟩ with h | h
    · have hsnd : ({x.1, y.1} : Finset (Fin 6)) = {1, 2} := congrArg Prod.snd h
      have hdec : ∀ a b : Fin 6, ({a, b} : Finset (Fin 6)) = {1, 2} → a ≠ b →
          (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by decide
      exact hdec x.1 y.1 hsnd hne'
    · have hsnd : ({x.1, y.1} : Finset (Fin 6)) = {4, 5} := congrArg Prod.snd h
      have hdec : ∀ a b : Fin 6, ({a, b} : Finset (Fin 6)) = {4, 5} → a ≠ b →
          (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by decide
      exact hdec x.1 y.1 hsnd hne'
  · intro hcases
    have hne' : x.1 ≠ y.1 := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rw [hx, hy] <;> decide
    refine ⟨fun h ↦ hne' (congrArg Subtype.val h), Finset.insert_nonempty _ _, ?_⟩
    have hmem' : (({6} : Finset (Fin 8)), {x.1, y.1}) ∈ fig3Bicomplex := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy]
        exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inr rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig3Bicomplex_cell_zero_one_iff.mpr (Or.inr rfl)).1
    simpa [Finset.map_insert] using hmem'

private def fig3BotFiber4CompEquiv :
    (fig3Bicomplex.botFiberComplex 4).oneSkeleton.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun x : fig3Bicomplex.botNeighborSet 4 ↦ if x.1 = 1 then (0 : Fin 2) else 1)
    (fun _ _ p _ ↦ by
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (fig3_botFiber4_not_adj _ _))
  invFun i :=
    let mk (v : Fin 6) (hv : ((4 : Fin 8), v) ∈ fig3CrossEdges) :=
      (fig3Bicomplex.botFiberComplex 4).oneSkeleton.connectedComponentMk
        ⟨v, fig3Bicomplex.mem_botNeighborSet_iff.mpr ((mem_fig3Bicomplex_zero_zero_iff 4 v).mpr hv)⟩
    if i = 0 then mk 1 (by decide) else mk 4 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨v, hv⟩ ↦ by
    have hx := (mem_fig3Bicomplex_zero_zero_iff 4 v).mp (fig3Bicomplex.mem_botNeighborSet_iff.mp hv)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases v <;> revert hx <;> intro hx <;>
      first | contradiction | simp
  right_inv i := by
    fin_cases i <;> simp

private def fig3BotFiber6Class (x : fig3Bicomplex.botNeighborSet 6) : Fin 2 :=
  if x.1.1 ≤ 2 then 0 else 1

private theorem fig3BotFiber6Class_inv :
    ∀ x y : fig3Bicomplex.botNeighborSet 6,
      (fig3Bicomplex.botFiberComplex 6).oneSkeleton.Adj x y →
        fig3BotFiber6Class x = fig3BotFiber6Class y := by
  intro x y hadj
  rw [fig3_botFiber6_adj_iff] at hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp [fig3BotFiber6Class, hx, hy]

private theorem fig3BotFiber6Class_walk {x y : fig3Bicomplex.botNeighborSet 6}
    (p : (fig3Bicomplex.botFiberComplex 6).oneSkeleton.Walk x y) :
    fig3BotFiber6Class x = fig3BotFiber6Class y := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (fig3BotFiber6Class_inv _ _ hadj).trans ih

private def fig3BotFiber6CompEquiv :
    (fig3Bicomplex.botFiberComplex 6).oneSkeleton.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift fig3BotFiber6Class
    (fun _ _ p _ ↦ fig3BotFiber6Class_walk p)
  invFun i :=
    let mk (v : Fin 6) (hv : ((6 : Fin 8), v) ∈ fig3CrossEdges) :=
      (fig3Bicomplex.botFiberComplex 6).oneSkeleton.connectedComponentMk
        ⟨v, fig3Bicomplex.mem_botNeighborSet_iff.mpr ((mem_fig3Bicomplex_zero_zero_iff 6 v).mpr hv)⟩
    if i = 0 then mk 1 (by decide) else mk 4 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨v, hv⟩ ↦ by
    have hx := (mem_fig3Bicomplex_zero_zero_iff 6 v).mp (fig3Bicomplex.mem_botNeighborSet_iff.mp hv)
    have h12 : (fig3Bicomplex.botFiberComplex 6).oneSkeleton.Adj
        ⟨1, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide))⟩
        ⟨2, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 2).mpr (by decide))⟩ :=
      (fig3_botFiber6_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have h45 : (fig3Bicomplex.botFiberComplex 6).oneSkeleton.Adj
        ⟨4, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 4).mpr (by decide))⟩
        ⟨5, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 6 5).mpr (by decide))⟩ :=
      (fig3_botFiber6_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have mk12 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h12
    have mk45 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h45
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases v <;> revert hx <;> intro hx <;>
      first | contradiction | simp [fig3BotFiber6Class, ← mk12, ← mk45]
  right_inv i := by
    fin_cases i <;> simp [fig3BotFiber6Class]

/-- Connected-component count of each bottom fiber
`(fig3Bicomplex.botFiberComplex v₁).oneSkeleton`. -/
theorem card_botFiber_comp_fig3 (v₁ : Fin 8) :
    Nat.card (fig3Bicomplex.botFiberComplex v₁).oneSkeleton.ConnectedComponent =
      if v₁ = 3 ∨ v₁ = 5 ∨ v₁ = 7 then 0 else if v₁ = 4 ∨ v₁ = 6 then 2 else 1 := by
  fin_cases v₁
  · have : Subsingleton (fig3Bicomplex.botNeighborSet 0) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff 0 u).mp
          (fig3Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 6, (0, u) ∈ fig3CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig3Bicomplex.botNeighborSet 0) :=
      { default := ⟨1, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig3Bicomplex.botFiberComplex 0).oneSkeleton.ConnectedComponent :=
      { default := (fig3Bicomplex.botFiberComplex 0).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : Subsingleton (fig3Bicomplex.botNeighborSet 1) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff 1 u).mp
          (fig3Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 6, (1, u) ∈ fig3CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig3Bicomplex.botNeighborSet 1) :=
      { default := ⟨1, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig3Bicomplex.botFiberComplex 1).oneSkeleton.ConnectedComponent :=
      { default := (fig3Bicomplex.botFiberComplex 1).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : Subsingleton (fig3Bicomplex.botNeighborSet 2) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff 2 u).mp
          (fig3Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 6, (2, u) ∈ fig3CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig3Bicomplex.botNeighborSet 2) :=
      { default := ⟨1, fig3Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig3Bicomplex_zero_zero_iff 2 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig3Bicomplex.botFiberComplex 2).oneSkeleton.ConnectedComponent :=
      { default := (fig3Bicomplex.botFiberComplex 2).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : IsEmpty (fig3Bicomplex.botNeighborSet 3) := ⟨fun ⟨v, hv⟩ ↦ by
      have hm := (mem_fig3Bicomplex_zero_zero_iff 3 v).mp
        (fig3Bicomplex.mem_botNeighborSet_iff.mp hv)
      have hdec : ∀ v : Fin 6, (3, v) ∈ fig3CrossEdges → False := by decide
      exact hdec v hm⟩
    have : IsEmpty (fig3Bicomplex.botFiberComplex 3).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig3BotFiber4CompEquiv).trans (Nat.card_fin 2)
  · have : IsEmpty (fig3Bicomplex.botNeighborSet 5) := ⟨fun ⟨v, hv⟩ ↦ by
      have hm := (mem_fig3Bicomplex_zero_zero_iff 5 v).mp
        (fig3Bicomplex.mem_botNeighborSet_iff.mp hv)
      have hdec : ∀ v : Fin 6, (5, v) ∈ fig3CrossEdges → False := by decide
      exact hdec v hm⟩
    have : IsEmpty (fig3Bicomplex.botFiberComplex 5).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig3BotFiber6CompEquiv).trans (Nat.card_fin 2)
  · have : IsEmpty (fig3Bicomplex.botNeighborSet 7) := ⟨fun ⟨v, hv⟩ ↦ by
      have hm := (mem_fig3Bicomplex_zero_zero_iff 7 v).mp
        (fig3Bicomplex.mem_botNeighborSet_iff.mp hv)
      have hdec : ∀ v : Fin 6, (7, v) ∈ fig3CrossEdges → False := by decide
      exact hdec v hm⟩
    have : IsEmpty (fig3Bicomplex.botFiberComplex 7).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp

/-- Top `(0, 0)`-cross-Betti number of `fig3Bicomplex` is `3`. -/
theorem bettiTop_fig3Bicomplex_zero_zero : bettiTop fig3Bicomplex ℝ 0 0 = 3 := by
  rw [bettiTop_zero_zero_eq_sum_fiber, Fin.sum_univ_six]
  simp only [card_topFiber_comp_fig3]
  decide

/-- Bottom `(0, 0)`-cross-Betti number of `fig3Bicomplex` is `2`. -/
theorem bettiBot_fig3Bicomplex_zero_zero : bettiBot fig3Bicomplex ℝ 0 0 = 2 := by
  rw [bettiBot_zero_zero_eq_sum_fiber, Fin.sum_univ_eight]
  simp only [card_botFiber_comp_fig3]
  decide

/-- `\beta_{0,0}(\mathrm{fig3Bicomplex}) = (3, 2)` (`cross-hom.tex:253`). -/
theorem crossBettiVector_fig3Bicomplex_zero_zero :
    crossBettiVector fig3Bicomplex ℝ 0 0 = (3, 2) := by
  rw [crossBettiVector_def, bettiTop_fig3Bicomplex_zero_zero, bettiBot_fig3Bicomplex_zero_zero]

end Fig3CrossBetti

end Papers.arxiv_2305_05860

end
