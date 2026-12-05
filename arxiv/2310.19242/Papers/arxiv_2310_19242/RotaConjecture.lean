module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.RotaBasis
public import Papers.arxiv_2310_19242.Decompositions

/-!
# Graphic Rota Basis Conjecture, Matroid Bridge, and Section 2 Example

Formalization of Conjectures `\label{conj:main}` and `\label{conj:full}`, the exact equivalence
between graphic `TreesToTrees`, matroid transversal bases, and matrix basis arrangements, and the
4-vertex motivating example from Section 2 of Asthana and Goyal (`arXiv:2310.19242v1`).

## Main declarations

* `Papers.arxiv_2310_19242.RotaBasisConjectureGraphic`,
  `Papers.arxiv_2310_19242.rotaBasisConjectureGraphic_iff_forall_fintype`: Rota's Basis
  Conjecture for graphic matroids.
* `Papers.arxiv_2310_19242.treesToTrees_iff_cycleMatroid_hasDisjointTransversalBases`,
  `Papers.arxiv_2310_19242.rotaBasisConjecture_graphic`: exact dictionary between graphic
  rainbow spanning tree decompositions and `G.cycleMatroid.HasDisjointTransversalBases`, and the
  implication from `Matroid.RotaBasisConjecture`.
* `Papers.arxiv_2310_19242.IsMatrixBasisArrangement`,
  `Papers.arxiv_2310_19242.hasDisjointTransversalBases_iff_exists_isMatrixBasisArrangement`,
  `Papers.arxiv_2310_19242.rotaBasisConjectureFor_iff_exists_isMatrixBasisArrangement`: `n × n`
  matrix arrangement formulation of `\label{conj:full}`.
* `Papers.arxiv_2310_19242.introExampleEnds`,
  `Papers.arxiv_2310_19242.introExampleGraph`,
  `Papers.arxiv_2310_19242.isMonoSpanningTreeColoring_introExampleGraph`,
  `Papers.arxiv_2310_19242.treesToTrees_introExampleGraph`: the 4-vertex Section 2 motivating
  example.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v1` (`main.tex`):

* Section 1: `RotaBasisConjectureGraphic`,
  `rotaBasisConjectureGraphic_iff_forall_fintype`.
* Section 2 (`\label{sec:prelim}`, lines 157–215): `introExampleEnds`, `introExampleGraph`,
  `isMonoSpanningTreeColoring_introExampleGraph`, `treesToTrees_introExampleGraph`.
* Section 5: `treesToTrees_iff_cycleMatroid_hasDisjointTransversalBases`,
  `rotaBasisConjecture_graphic`, `IsMatrixBasisArrangement`,
  `hasDisjointTransversalBases_iff_exists_isMatrixBasisArrangement`,
  `rotaBasisConjectureFor_iff_exists_isMatrixBasisArrangement`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph Sym2

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Graphic Rota Basis Conjecture, Matroid Bridge, and Matrix Arrangements -/

section GraphicRotaConjecture

variable {α : Type u} {β : Type v} {ι : Type w} {ι' : Type*} {G : Graph α β} {c : β → ι}

/-- Reindexing an edge coloring by an equivalence `e : ι ≃ ι'` preserves monochromatic spanning
tree colorings. -/
theorem isMonoSpanningTreeColoring_comp_equiv_iff (e : ι ≃ ι') :
    IsMonoSpanningTreeColoring G (e ∘ c) ↔ IsMonoSpanningTreeColoring G c := by
  have hcc : ∀ k : ι', colorClass G (e ∘ c) k = colorClass G c (e.symm k) := by
    intro k
    rw [colorClass_def, colorClass_def]
    congr 1; ext x
    simp only [mem_ofPred_eq, comp_apply, e.eq_symm_apply]
  rw [isMonoSpanningTreeColoring_def, isMonoSpanningTreeColoring_def]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [hcc, Equiv.symm_apply_apply] using h (e k)
  · rw [hcc]; exact h (e.symm k)

/-- Reindexing an edge coloring by an equivalence `e : ι ≃ ι'` preserves `TreesToTrees`. -/
theorem treesToTrees_comp_equiv_iff [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    TreesToTrees G (e ∘ c) ↔ TreesToTrees G c := by
  have hcard : Fintype.card ι' = Fintype.card ι := (Fintype.card_congr e).symm
  have hrb : ∀ T : Graph α β, T.IsRainbowSpanningTree G (e ∘ c) ↔ T.IsRainbowSpanningTree G c :=
    fun T ↦ and_congr_right fun _ ↦ isRainbow_comp_iff_of_injective e.injective
  simp only [treesToTrees_def, isRainbowSpanningTreeDecomp_def, hcard, hrb]

/-- **Rota's Basis Conjecture for Graphic Matroids**: for every connected
finite-vertex multigraph `G` on `n = V(G).ncard` vertices edge-colored with `n - 1` colors so that
each color class is a spanning tree of `G`, `G` can be decomposed into `n - 1` edge-disjoint
rainbow spanning trees. -/
def RotaBasisConjectureGraphic : Prop :=
  ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] (c : β → Fin (V(G).ncard - 1)),
    G.Connected → IsMonoSpanningTreeColoring G c → TreesToTrees G c

/-- Unfolding characterization of `RotaBasisConjectureGraphic`. -/
@[grind =] theorem rotaBasisConjectureGraphic_def :
    RotaBasisConjectureGraphic.{u, v} ↔
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] (c : β → Fin (V(G).ncard - 1)),
        G.Connected → IsMonoSpanningTreeColoring G c → TreesToTrees G c := Iff.rfl

/-- `RotaBasisConjectureGraphic` is equivalent to the same statement quantified over an arbitrary
finite color type `ι : Type w` with `Fintype.card ι = V(G).ncard - 1`. -/
theorem rotaBasisConjectureGraphic_iff_forall_fintype :
    RotaBasisConjectureGraphic.{u, v} ↔
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)]
        (ι : Type w) [Fintype ι] (c : β → ι),
        G.Connected → Fintype.card ι = V(G).ncard - 1 →
        IsMonoSpanningTreeColoring G c → TreesToTrees G c := by
  constructor
  · intro h α β G _ ι _ c hG hcard hmono
    let e : ι ≃ Fin (V(G).ncard - 1) := Fintype.equivFinOfCardEq hcard
    exact (treesToTrees_comp_equiv_iff e).mp
      (h α β G (e ∘ c) hG ((isMonoSpanningTreeColoring_comp_equiv_iff e).mpr hmono))
  · intro h α β G _ c hG hmono
    let e : Fin (V(G).ncard - 1) ≃ ULift.{w} (Fin (V(G).ncard - 1)) := Equiv.ulift.symm
    have hcard : Fintype.card (ULift.{w} (Fin (V(G).ncard - 1))) = V(G).ncard - 1 := by
      rw [Fintype.card_ulift, Fintype.card_fin]
    exact (treesToTrees_comp_equiv_iff e).mp
      (h α β G (ULift.{w} (Fin (V(G).ncard - 1))) (e ∘ c) hG hcard
        ((isMonoSpanningTreeColoring_comp_equiv_iff e).mpr hmono))

/-- **Graphic–Matroid Bridge**: for a connected finite-vertex multigraph `G` with a monochromatic
spanning tree coloring `c : β → ι` satisfying `Fintype.card ι = V(G).ncard - 1`, `TreesToTrees G c`
holds if and only if `G.cycleMatroid` admits `Fintype.card ι` pairwise disjoint transversal bases
for the color-class basis family `fun k ↦ E(colorClass G c k)`. -/
theorem treesToTrees_iff_cycleMatroid_hasDisjointTransversalBases [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c) :
    TreesToTrees G c ↔
      G.cycleMatroid.HasDisjointTransversalBases
        (fun k ↦ E(colorClass G c k)) (Fintype.card ι) := by
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  constructor
  · intro hT
    obtain ⟨D, hD⟩ := (treesToTrees_def G c).mp hT
    obtain ⟨F, -, -, hF⟩ := hD.exists_family
    refine ⟨fun r ↦ (fun e ↦ (e, c e)) '' E(F (eι.symm r)), ?_, ?_⟩
    · intro r₁ r₂ hr
      refine Set.disjoint_image_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1) ?_
      exact hF.pairwise_disjoint (fun h ↦ hr (eι.symm.injective h))
    · intro r
      let i := eι.symm r
      have hFi : (F i).IsRainbowSpanningTree G c := hF.isRainbowSpanningTree i
      have hfst : Prod.fst '' ((fun e ↦ (e, c e)) '' E(F i)) = E(F i) := by ext e; simp
      have hbase : G.cycleMatroid.IsBase E(F i) := by
        rw [hG.cycleMatroid_isBase_iff,
          restrict_edgeSet_eq_of_isSpanningSubgraph hFi.isSpanningSubgraph]
        exact ⟨hFi.le.edgeSet_mono, hFi.isSpanningTree⟩
      rw [Matroid.isTransversalBase_iff, Matroid.isRainbowIndep_iff, hfst]
      refine ⟨⟨?_, ?_, ?_, hbase.indep⟩, hbase⟩
      · rintro _ ⟨e, he, rfl⟩
        exact mem_edgeSet_colorClass_iff.mpr ⟨hFi.le.edgeSet_mono he, rfl⟩
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; dsimp only at h; subst h; rfl
      · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ h
        dsimp only at h
        have heq : e₁ = e₂ := hFi.isRainbow.eq_of_mem he₁ he₂ h
        subst heq; rfl
  · rintro ⟨T, hdisj, htb⟩
    let F : ι → Graph α β := fun i ↦ G.restrict (Prod.fst '' T (eι i))
    have hF : IsRainbowSpanningTreeFamily G c F := by
      refine isRainbowSpanningTreeFamily_of_pairwise_disjoint hmono (fun i ↦ ?_) ?_
      · let r := eι i
        have htr := htb r
        obtain ⟨hIE, hST⟩ := hG.cycleMatroid_isBase_iff.mp htr.2
        refine ⟨hST, (isRainbow_restrict_of_subset hIE).mpr ?_⟩
        rintro e₁ ⟨p₁, hp₁, rfl⟩ e₂ ⟨p₂, hp₂, rfl⟩ hceq
        have hc₁ : c p₁.1 = p₁.2 :=
          (mem_edgeSet_colorClass_iff.mp (htr.1.subset_colouredUniv hp₁)).2
        have hc₂ : c p₂.1 = p₂.2 :=
          (mem_edgeSet_colorClass_iff.mp (htr.1.subset_colouredUniv hp₂)).2
        exact congrArg Prod.fst (htr.1.injOn_snd hp₁ hp₂ (hc₁.symm.trans (hceq.trans hc₂)))
      · intro i₁ i₂ hne
        exact Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
          dsimp only [F] at he₁ he₂
          rw [edgeSet_restrict] at he₁ he₂
          obtain ⟨p₁, hp₁, hpe₁⟩ := he₁.2
          obtain ⟨p₂, hp₂, hpe₂⟩ := he₂.2
          have hc₁ : c p₁.1 = p₁.2 :=
            (mem_edgeSet_colorClass_iff.mp ((htb (eι i₁)).1.subset_colouredUniv hp₁)).2
          have hc₂ : c p₂.1 = p₂.2 :=
            (mem_edgeSet_colorClass_iff.mp ((htb (eι i₂)).1.subset_colouredUniv hp₂)).2
          have hp_eq : p₁ = p₂ :=
            Prod.ext (hpe₁.trans hpe₂.symm) (hc₁.symm.trans (by rw [hpe₁, ← hpe₂, hc₂]))
          exact Set.disjoint_left.mp (hdisj (fun h ↦ hne (eι.injective h))) hp₁ (hp_eq ▸ hp₂)
    exact (treesToTrees_def G c).mpr
      ⟨Set.range F, hF.isRainbowSpanningTreeDecomp_range_of_card hcard⟩

/-- The general matroid Rota Basis Conjecture implies Rota's Basis Conjecture for graphic
matroids. -/
theorem rotaBasisConjecture_graphic (h : Matroid.RotaBasisConjecture.{v}) :
    RotaBasisConjectureGraphic.{u, v} := by
  intro α β G _ c hG hmono
  let n : ℕ := V(G).ncard - 1
  have hcard : Fintype.card (Fin n) = V(G).ncard - 1 := Fintype.card_fin n
  rw [treesToTrees_iff_cycleMatroid_hasDisjointTransversalBases hG hcard hmono]
  have hrank : G.cycleMatroid.eRank = (n : ℕ∞) := by
    rw [G.cycleMatroid_eRank_eq, Graph.componentCount_eq_one_iff.mpr hG]
  have hbase : ∀ k : Fin n, G.cycleMatroid.IsBase E(colorClass G c k) := by
    intro k
    rw [hG.cycleMatroid_isBase_iff]
    refine ⟨(colorClass_le G c k).edgeSet_mono, ?_⟩
    rw [restrict_edgeSet_eq_of_isSpanningSubgraph (colorClass_isSpanningSubgraph G c k)]
    exact hmono.isSpanningTree k
  have hR := (Matroid.rotaBasisConjectureFor_iff G.cycleMatroid n).mp (h β G.cycleMatroid n)
  simpa only [Fintype.card_fin] using hR hrank (fun k ↦ E(colorClass G c k)) hbase

/-- An `n × n` matrix arrangement `A : Fin n → Fin n → α` of `B : Fin n → Set α` in a matroid `M`:
each row `i` bijectively enumerates `B i`, and each column `j` injects into a base of `M`. -/
def IsMatrixBasisArrangement {n : ℕ} (M : Matroid α) (B : Fin n → Set α)
    (A : Fin n → Fin n → α) : Prop :=
  (∀ i, Set.range (A i) = B i ∧ Injective (A i)) ∧
    (∀ j, Injective (fun i ↦ A i j) ∧ M.IsBase (Set.range fun i ↦ A i j))

/-- Unfolding characterization of `IsMatrixBasisArrangement`. -/
@[grind =] theorem isMatrixBasisArrangement_def {n : ℕ} (M : Matroid α) (B : Fin n → Set α)
    (A : Fin n → Fin n → α) :
    IsMatrixBasisArrangement M B A ↔
      (∀ i, Set.range (A i) = B i ∧ Injective (A i)) ∧
        (∀ j, Injective (fun i ↦ A i j) ∧ M.IsBase (Set.range fun i ↦ A i j)) := Iff.rfl

/-- For any rank-`n` matroid `M` and `n` bases `B : Fin n → Set α`, admitting `n` pairwise
disjoint transversal bases is equivalent to the `n × n` matrix arrangement formulation of Rota's
Basis Conjecture. -/
theorem hasDisjointTransversalBases_iff_exists_isMatrixBasisArrangement
    {n : ℕ} {M : Matroid α} (hrank : M.eRank = (n : ℕ∞)) {B : Fin n → Set α}
    (hB : ∀ i, M.IsBase (B i)) :
    M.HasDisjointTransversalBases B n ↔ ∃ A, IsMatrixBasisArrangement M B A := by
  classical
  have _ : M.RankFinite := M.eRank_ne_top_iff.mp (by rw [hrank]; exact ENat.natCast_ne_top n)
  constructor
  · rintro ⟨T, hdisj, htb⟩
    have hrank_nat : M.rank = n := by
      have : (M.rank : ℕ∞) = (n : ℕ∞) := by
        rw [M.cast_rank_eq]; exact hrank
      exact_mod_cast this
    have hcard : Fintype.card (Fin n) = M.rank := by rw [Fintype.card_fin, hrank_nat]
    have hex : ∀ i j : Fin n, ∃! x : α, (x, i) ∈ T j := by
      intro i j
      obtain ⟨⟨x, i'⟩, hxT, hi'⟩ :=
        (htb j).snd_image_eq_univ hcard ▸ (Set.mem_univ i : i ∈ Set.univ)
      dsimp only at hi'
      subst hi'
      refine ⟨x, hxT, fun y hyT ↦ ?_⟩
      exact congrArg Prod.fst ((htb j).1.injOn_snd hyT hxT rfl)
    let A : Fin n → Fin n → α := fun i j ↦ (hex i j).choose
    have hA_mem : ∀ i j, (A i j, i) ∈ T j := fun i j ↦ (hex i j).choose_spec.1
    refine ⟨A, ⟨fun i ↦ ⟨?_, fun j₁ j₂ hEq ↦ ?_⟩, fun j ↦ ⟨fun i₁ i₂ hEq ↦ ?_, ?_⟩⟩⟩
    · have hsub : Set.range (A i) ⊆ B i := by
        rintro _ ⟨j, rfl⟩
        exact (htb j).1.subset_colouredUniv (hA_mem i j)
      have hinj : Injective (A i) := fun j₁ j₂ hEq ↦ by
        by_contra hne
        have hmem₂ : (A i j₁, i) ∈ T j₂ := hEq ▸ hA_mem i j₂
        exact Set.disjoint_left.mp (hdisj hne) (hA_mem i j₁) hmem₂
      have hfinB : (B i).Finite := (hB i).finite
      have hncB : (B i).ncard = n := by rw [(hB i).ncard_eq_rank, hrank_nat]
      exact Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_range_of_injective hinj, Nat.card_fin, hncB]) hfinB
    · by_contra hne
      have hmem₂ : (A i j₁, i) ∈ T j₂ := hEq ▸ hA_mem i j₂
      exact Set.disjoint_left.mp (hdisj hne) (hA_mem i j₁) hmem₂
    · have hfst := (htb j).1.injOn_fst (hA_mem i₁ j) (hA_mem i₂ j) hEq
      exact (Prod.mk.inj hfst).2
    · have hEq : Set.range (fun i ↦ A i j) = Prod.fst '' T j := by
        ext x
        refine ⟨?_, ?_⟩
        · rintro ⟨i, rfl⟩
          exact ⟨(A i j, i), hA_mem i j, rfl⟩
        · rintro ⟨⟨x', i⟩, hxT, rfl⟩
          exact ⟨i, (hex i j).unique (hA_mem i j) hxT⟩
      rw [hEq]
      exact (htb j).2
  · rintro ⟨A, hrow, hcol⟩
    refine ⟨fun j ↦ Set.range (fun i ↦ (A i j, i)), ?_, fun j ↦ ?_⟩
    · intro j₁ j₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨i₁, rfl⟩ ⟨i₂, hEq⟩
      have hi : i₂ = i₁ := (Prod.mk.inj hEq).2
      subst hi
      exact hne ((hrow i₂).2 (Prod.mk.inj hEq).1.symm)
    · have hfst : Prod.fst '' Set.range (fun i ↦ (A i j, i)) = Set.range (fun i ↦ A i j) := by
        ext x; simp
      rw [Matroid.isTransversalBase_iff, Matroid.isRainbowIndep_iff, hfst]
      refine ⟨⟨?_, ?_, ?_, (hcol j).2.indep⟩, (hcol j).2⟩
      · rintro _ ⟨i, rfl⟩
        rw [Matroid.mem_colouredUniv_iff, ← (hrow i).1]
        exact Set.mem_range_self j
      · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hEq
        have hi : i₁ = i₂ := (hcol j).1 hEq
        subst hi; rfl
      · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hEq
        dsimp only at hEq; subst hEq; rfl

/-- Full matrix-arrangement equivalence for `Matroid.RotaBasisConjectureFor`. -/
theorem rotaBasisConjectureFor_iff_exists_isMatrixBasisArrangement {M : Matroid α} {n : ℕ} :
    M.RotaBasisConjectureFor n ↔
      (M.eRank = (n : ℕ∞) → ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
        ∃ A, IsMatrixBasisArrangement M B A) := by
  rw [Matroid.rotaBasisConjectureFor_iff]
  refine forall_congr' fun hrank ↦ forall_congr' fun B ↦ forall_congr' fun hB ↦ ?_
  exact hasDisjointTransversalBases_iff_exists_isMatrixBasisArrangement hrank hB

end GraphicRotaConjecture

/-! ### 2. Section 2 Motivating Example on Four Vertices -/

section IntroExample

/-- Endpoint pairs `(u, v)` for the 4-vertex, 9-edge Section 2 motivating example: red Z-path
`0 - 2 - 1 - 3`, blue star at `2`, and green star at `3`. -/
def introExampleEnds (e : Fin 3 × Fin 3) : Fin 4 × Fin 4 :=
  ![ ![(2, 1), (0, 2), (1, 3)],
     ![(2, 3), (2, 0), (2, 1)],
     ![(1, 3), (0, 3), (2, 3)] ] e.1 e.2

/-- Every edge of `introExampleEnds` has distinct endpoints. -/
@[simp] theorem introExampleEnds_fst_ne_snd (e : Fin 3 × Fin 3) :
    (introExampleEnds e).1 ≠ (introExampleEnds e).2 := by
  rcases e with ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> decide

/-- The 4-vertex, 9-edge multigraph from Section 2 (`main.tex` L161–214), colored by `Prod.fst`. -/
def introExampleGraph : Graph (Fin 4) (Fin 3 × Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s((introExampleEnds e).1, (introExampleEnds e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hEq := h₁.trans h₂.symm
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨_, _, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp, grind =] theorem vertexSet_introExampleGraph : V(introExampleGraph) = Set.univ := by
  rw [introExampleGraph]

@[simp, grind =] theorem edgeSet_introExampleGraph : E(introExampleGraph) = Set.univ := by
  rw [introExampleGraph]

@[simp, grind =] theorem introExampleGraph_isLink_iff {e : Fin 3 × Fin 3} {x y : Fin 4} :
    introExampleGraph.IsLink e x y ↔
      s(x, y) = s((introExampleEnds e).1, (introExampleEnds e).2) := by
  rw [introExampleGraph]

private lemma isSpanningTree_introExample_triple {e₀ e₁ e₂ : Fin 3 × Fin 3}
    (hne₀₁ : e₀ ≠ e₁) (hne₀₂ : e₀ ≠ e₂) (hne₁₂ : e₁ ≠ e₂)
    (hreach : ∀ z : Fin 4, (introExampleGraph.restrict {e₀, e₁, e₂}).Reachable 0 z) :
    (introExampleGraph.restrict {e₀, e₁, e₂}).IsSpanningTree introExampleGraph := by
  classical
  let H := introExampleGraph.restrict {e₀, e₁, e₂}
  have hE : E(H) = {e₀, e₁, e₂} := by
    rw [edgeSet_restrict, edgeSet_introExampleGraph, Set.univ_inter]
  have hconn : H.Connected :=
    connected_iff_forall_reachable.mpr ⟨⟨0, by simp [H]⟩, fun x y _ _ ↦
      (hreach x).symm.trans (hreach y)⟩
  have hVfin : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
  have hEfin : Finite E(H) := Set.Finite.to_subtype (by
    rw [hE]; exact ((Set.finite_singleton e₂).insert e₁).insert e₀)
  have hEcard : E(H).ncard = 3 := by
    rw [hE, ncard_insert_of_notMem (by simp [hne₀₁, hne₀₂]) ((Set.finite_singleton e₂).insert e₁),
      ncard_pair hne₁₂]
  have hVcard : V(H).ncard = 4 := by
    rw [vertexSet_restrict, vertexSet_introExampleGraph, ncard_univ, Nat.card_fin]
  exact (isSpanningTree_def H introExampleGraph).mpr
    ⟨introExampleGraph.restrict_isSpanningSubgraph _,
      (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ H hVfin hEfin).mpr ⟨hconn, by omega⟩⟩

private lemma introExample_colorClass_eq (k : Fin 3) :
    colorClass introExampleGraph Prod.fst k =
      introExampleGraph.restrict {(k, 0), (k, 1), (k, 2)} := by
  rw [colorClass_def]; congr 1; ext ⟨k', i'⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; fin_cases i' <;> simp
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

/-- Every color class of `(introExampleGraph, Prod.fst)` is a spanning tree of
`introExampleGraph`. -/
theorem isMonoSpanningTreeColoring_introExampleGraph :
    IsMonoSpanningTreeColoring introExampleGraph Prod.fst := by
  rw [isMonoSpanningTreeColoring_def]
  intro k
  rw [introExample_colorClass_eq k]
  fin_cases k
  · refine isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_
    have l01 : (introExampleGraph.restrict {(0, 0), (0, 1), (0, 2)}).IsLink (0, 1) 0 2 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    have l00 : (introExampleGraph.restrict {(0, 0), (0, 1), (0, 2)}).IsLink (0, 0) 2 1 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    have l02 : (introExampleGraph.restrict {(0, 0), (0, 1), (0, 2)}).IsLink (0, 2) 1 3 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    fin_cases z
    · exact Reachable.refl (by simp)
    · exact l01.reachable.trans l00.reachable
    · exact l01.reachable
    · exact (l01.reachable.trans l00.reachable).trans l02.reachable
  · refine isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_
    have l11 : (introExampleGraph.restrict {(1, 0), (1, 1), (1, 2)}).IsLink (1, 1) 0 2 :=
      ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
    have l12 : (introExampleGraph.restrict {(1, 0), (1, 1), (1, 2)}).IsLink (1, 2) 2 1 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    have l10 : (introExampleGraph.restrict {(1, 0), (1, 1), (1, 2)}).IsLink (1, 0) 2 3 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    fin_cases z
    · exact Reachable.refl (by simp)
    · exact l11.reachable.trans l12.reachable
    · exact l11.reachable
    · exact l11.reachable.trans l10.reachable
  · refine isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_
    have l21 : (introExampleGraph.restrict {(2, 0), (2, 1), (2, 2)}).IsLink (2, 1) 0 3 :=
      ⟨by simp, by simp [introExampleEnds]⟩
    have l20 : (introExampleGraph.restrict {(2, 0), (2, 1), (2, 2)}).IsLink (2, 0) 3 1 :=
      ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
    have l22 : (introExampleGraph.restrict {(2, 0), (2, 1), (2, 2)}).IsLink (2, 2) 3 2 :=
      ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
    fin_cases z
    · exact Reachable.refl (by simp)
    · exact l21.reachable.trans l20.reachable
    · exact l21.reachable.trans l22.reachable
    · exact l21.reachable

/-- The Section 2 4-vertex motivating example admits a decomposition into 3 pairwise edge-disjoint
rainbow spanning trees (`TreesToTrees`). -/
theorem treesToTrees_introExampleGraph : TreesToTrees introExampleGraph Prod.fst := by
  let F : Fin 3 → Graph (Fin 4) (Fin 3 × Fin 3)
    | 0 => introExampleGraph.restrict {(0, 1), (1, 2), (2, 0)}
    | 1 => introExampleGraph.restrict {(0, 0), (1, 1), (2, 2)}
    | 2 => introExampleGraph.restrict {(0, 2), (1, 0), (2, 1)}
  have htree : ∀ i : Fin 3, (F i).IsRainbowSpanningTree introExampleGraph Prod.fst := by
    intro i
    fin_cases i
    · refine ⟨isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_,
        (isRainbow_restrict_of_subset (by simp)).mpr ?_⟩
      · have l0 : (F 0).IsLink (0, 1) 0 2 := ⟨by simp, by simp [introExampleEnds]⟩
        have l1 : (F 0).IsLink (1, 2) 2 1 := ⟨by simp, by simp [introExampleEnds]⟩
        have l2 : (F 0).IsLink (2, 0) 1 3 := ⟨by simp, by simp [introExampleEnds]⟩
        fin_cases z
        · exact Reachable.refl (by simp)
        · exact l0.reachable.trans l1.reachable
        · exact l0.reachable
        · exact (l0.reachable.trans l1.reachable).trans l2.reachable
      · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢
    · refine ⟨isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_,
        (isRainbow_restrict_of_subset (by simp)).mpr ?_⟩
      · have l1 : (F 1).IsLink (1, 1) 0 2 := ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
        have l0 : (F 1).IsLink (0, 0) 2 1 := ⟨by simp, by simp [introExampleEnds]⟩
        have l2 : (F 1).IsLink (2, 2) 2 3 := ⟨by simp, by simp [introExampleEnds]⟩
        fin_cases z
        · exact Reachable.refl (by simp)
        · exact l1.reachable.trans l0.reachable
        · exact l1.reachable
        · exact l1.reachable.trans l2.reachable
      · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢
    · refine ⟨isSpanningTree_introExample_triple (by decide) (by decide) (by decide) fun z ↦ ?_,
        (isRainbow_restrict_of_subset (by simp)).mpr ?_⟩
      · have l2 : (F 2).IsLink (2, 1) 0 3 := ⟨by simp, by simp [introExampleEnds]⟩
        have l0 : (F 2).IsLink (0, 2) 3 1 := ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
        have l1 : (F 2).IsLink (1, 0) 3 2 := ⟨by simp, by simp [introExampleEnds, Sym2.eq_swap]⟩
        fin_cases z
        · exact Reachable.refl (by simp)
        · exact l2.reachable.trans l0.reachable
        · exact l2.reachable.trans l1.reachable
        · exact l2.reachable
      · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢
  have hdisj : Pairwise (Disjoint on fun i : Fin 3 ↦ E(F i)) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro e hei hej
    fin_cases i <;> fin_cases j <;> simp only [F, edgeSet_restrict, mem_inter_iff] at hei hej
    all_goals first
      | exact hij rfl
      | (rcases hei.2 with rfl | rfl | rfl <;> rcases hej.2 with h | h | h <;> simp at h)
  have hfam := isRainbowSpanningTreeFamily_of_pairwise_disjoint
    isMonoSpanningTreeColoring_introExampleGraph htree hdisj
  exact (treesToTrees_def _ _).mpr
    ⟨Set.range F, hfam.isRainbowSpanningTreeDecomp_range_of_card (by simp)⟩

end IntroExample

end Papers.arxiv_2310_19242
