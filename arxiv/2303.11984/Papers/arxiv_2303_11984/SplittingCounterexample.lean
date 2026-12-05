module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11984.Splitting

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Remark 4.6: Splitting Counterexample Without `dl_K(v) = st_K(w)`

Formalization of Remark 4.6 (`\label{splitting counter example}`, `L692-765`, Fig. 3) of Okura,
*On the Homotopy Type of the Polyhedral Join over the Independence Complex of a Forest*
(`arXiv:2303.11984v1`). Vertices: `0 = u, 1 = v, 2 = a, 3 = b, 4 = c, 5 = d`; at `v = 1`, no
maximal face of `lk_K(1)` is maximal in `dl_K(1)`, yet `dl_K(1) ≠ st_K(w)` (`∀ w`) and `dl_K(1)`
is not vertex-decomposable (while `K`, `lk_K(1)` are).

## Main declarations

- `splittingCounterexampleComplex`, `splittingCounterexample_isVertexDecomposable`,
  `splittingCounterexample_lk_isVertexDecomposable`,
  `splittingCounterexample_dl_not_isVertexDecomposable`,
  `splittingCounterexample_no_maximal_lk_in_dl`, `splittingCounterexample_dl_ne_closedStar`,
  `splittingCounterexample_link_zero_isStronglyCollapsible`,
  `splittingCounterexample_link_zero_contractible`, `rem46TotalFamily`, `rem46TotalPt`,
  `rem_4_6_lk_homotopyEquiv`, `rem_4_6_dl_homotopyEquiv`, `rem_4_6_total_homotopyEquiv`,
  `rem_4_6_rhs_homotopyEquiv`, `rem_4_6_rhs_homotopyEquiv_ulift`, `rem_4_6_decomposition`,
  `rem46CounterexampleX`, `rem46Counterexample_contractible`, `rem_4_6_counterexample`,
  `rem_4_6_non_vacuity`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Remark 4.6, `L692-765`).

## Formalization notes

None.
-/

public section

noncomputable section

open PreAbstractSimplicialComplex IndexedTopJoin Set Topology Topology.RelCWComplex
open scoped ContinuousMap

namespace Papers.arxiv_2303_11984

universe u

/-! ### 1. Combinatorial Structure of Remark 4.6 (Figure 3) -/

section Combinatorics

/-- The 6-vertex Remark 4.6 complex (`0=u, 1=v, 2=a, 3=b, 4=c, 5=d`) with facets `{u,a,b}`,
`{u,b,v}`, `{u,v,c}`, `{u,c,d}`. -/
@[expose] def splittingCounterexampleComplex : PreAbstractSimplicialComplex (Fin 6) :=
  simplex ({0, 2, 3} : Finset (Fin 6)) ⊔ simplex {0, 3, 1} ⊔
    simplex {0, 1, 4} ⊔ simplex {0, 4, 5}

/-- Definitional formula for `splittingCounterexampleComplex`. -/
theorem splittingCounterexampleComplex_def :
    splittingCounterexampleComplex =
      simplex ({0, 2, 3} : Finset (Fin 6)) ⊔ simplex {0, 3, 1} ⊔
        simplex {0, 1, 4} ⊔ simplex {0, 4, 5} := rfl

/-- Membership characterization for `splittingCounterexampleComplex`. -/
@[simp, grind =] theorem mem_splittingCounterexampleComplex {σ : Finset (Fin 6)} :
    σ ∈ splittingCounterexampleComplex ↔
      σ.Nonempty ∧ (σ ⊆ {0, 2, 3} ∨ σ ⊆ {0, 3, 1} ∨ σ ⊆ {0, 1, 4} ∨ σ ⊆ {0, 4, 5}) := by
  simp only [splittingCounterexampleComplex_def, mem_sup, mem_simplex]; tauto

/-- All six vertices of `Fin 6` are active in `splittingCounterexampleComplex`. -/
@[simp] theorem vertices_splittingCounterexampleComplex :
    splittingCounterexampleComplex.vertices = Set.univ := by
  refine Set.eq_univ_of_forall fun i ↦ mem_vertices.2 ?_
  fin_cases i <;> simp

private lemma splittingCounterexample_link_one :
    splittingCounterexampleComplex.link {1} =
      simplex ({0, 3} : Finset (Fin 6)) ⊔ simplex {0, 4} := SetLike.ext fun σ ↦ by
  simp only [mem_link_nonempty, mem_splittingCounterexampleComplex, mem_sup, mem_simplex,
    Finset.disjoint_singleton_right]; revert σ; decide

private lemma splittingCounterexample_deletion_one :
    splittingCounterexampleComplex.deletion {1} =
      simplex ({0, 2, 3} : Finset (Fin 6)) ⊔ simplex {0, 4, 5} := SetLike.ext fun σ ↦ by
  simp only [mem_deletion, mem_splittingCounterexampleComplex, mem_sup, mem_simplex,
    Finset.singleton_subset_iff]; revert σ; decide

private lemma splittingCounterexample_link_zero :
    splittingCounterexampleComplex.link {0} = simplex ({2, 3} : Finset (Fin 6)) ⊔
      simplex {3, 1} ⊔ simplex {1, 4} ⊔ simplex {4, 5} := SetLike.ext fun σ ↦ by
  simp only [mem_link_nonempty, mem_splittingCounterexampleComplex, mem_sup, mem_simplex,
    Finset.disjoint_singleton_right]; revert σ; decide

private lemma splittingCounterexample_del2 :
    splittingCounterexampleComplex.deletion {2} = simplex ({0, 3, 1} : Finset (Fin 6)) ⊔
      simplex {0, 1, 4} ⊔ simplex {0, 4, 5} := SetLike.ext fun σ ↦ by
  simp only [mem_deletion, mem_splittingCounterexampleComplex, mem_sup, mem_simplex,
    Finset.singleton_subset_iff]; revert σ; decide

private lemma splittingCounterexample_del2_del5 :
    (splittingCounterexampleComplex.deletion {2}).deletion {5} =
      simplex ({0, 3, 1} : Finset (Fin 6)) ⊔ simplex {0, 1, 4} := SetLike.ext fun σ ↦ by
  simp only [mem_deletion, splittingCounterexample_del2, mem_sup, mem_simplex,
    Finset.singleton_subset_iff]; revert σ; decide

/-- `splittingCounterexampleComplex` is Björner--Wachs vertex-decomposable. -/
theorem splittingCounterexample_isVertexDecomposable :
    IsVertexDecomposable splittingCounterexampleComplex := by
  let K0 := splittingCounterexampleComplex.deletion {2}; let K00 := K0.deletion {5}
  have hK00_lk3 : K00.link {3} = simplex {0, 1} := SetLike.ext fun σ ↦ by
    simp only [K00, K0, mem_link_nonempty, splittingCounterexample_del2_del5, mem_sup,
      mem_simplex, Finset.disjoint_singleton_right]; revert σ; decide
  have hK00_dl3 : K00.deletion {3} = simplex {0, 1, 4} := SetLike.ext fun σ ↦ by
    simp only [K00, K0, mem_deletion, splittingCounterexample_del2_del5, mem_sup, mem_simplex,
      Finset.singleton_subset_iff]; revert σ; decide
  have hK00_vd : IsVertexDecomposable K00 := .shed 3
    (by dsimp only [K00, K0]; rw [mem_vertices, splittingCounterexample_del2_del5]; simp)
    (by rw [hK00_dl3]; exact .simplex _) (by rw [hK00_lk3]; exact .simplex _) fun σ hσ hdl ↦ by
      rw [isMaximalSimplex_iff, hK00_lk3] at hσ; rw [isMaximalSimplex_iff, hK00_dl3] at hdl
      revert σ hσ hdl; simp only [mem_simplex]; decide
  have hK0_lk5 : K0.link {5} = simplex {0, 4} := SetLike.ext fun σ ↦ by
    simp only [K0, mem_link_nonempty, splittingCounterexample_del2, mem_sup, mem_simplex,
      Finset.disjoint_singleton_right]; revert σ; decide
  have hK0_vd : IsVertexDecomposable K0 := .shed 5
    (by dsimp only [K0]; rw [mem_vertices, splittingCounterexample_del2]; simp) hK00_vd
    (by rw [hK0_lk5]; exact .simplex _) fun σ hσ hdl ↦ by
      dsimp only [K0] at hdl
      rw [isMaximalSimplex_iff, hK0_lk5] at hσ
      rw [isMaximalSimplex_iff, splittingCounterexample_del2_del5] at hdl
      revert σ hσ hdl; simp only [mem_sup, mem_simplex]; decide
  have hK_lk2 : splittingCounterexampleComplex.link {2} = simplex {0, 3} := SetLike.ext fun σ ↦ by
    simp only [mem_link_nonempty, mem_splittingCounterexampleComplex, mem_simplex,
      Finset.disjoint_singleton_right]; revert σ; decide
  refine .shed 2 (by simp) hK0_vd (by rw [hK_lk2]; exact .simplex _) fun σ hσ hdl ↦ by
    rw [isMaximalSimplex_iff, hK_lk2] at hσ
    rw [isMaximalSimplex_iff, splittingCounterexample_del2] at hdl
    revert σ hσ hdl; simp only [mem_sup, mem_simplex]; decide

/-- `K.link {1} = simplex {0, 3} ⊔ simplex {0, 4}` is Björner--Wachs vertex-decomposable. -/
theorem splittingCounterexample_lk_isVertexDecomposable :
    IsVertexDecomposable (splittingCounterexampleComplex.link {1}) := by
  rw [splittingCounterexample_link_one]
  have hdl : (simplex ({0, 3} : Finset (Fin 6)) ⊔ simplex {0, 4}).deletion {3} =
      simplex {0, 4} := SetLike.ext fun σ ↦ by
    simp only [mem_deletion, mem_sup, mem_simplex, Finset.singleton_subset_iff]; revert σ; decide
  have hlk : (simplex ({0, 3} : Finset (Fin 6)) ⊔ simplex {0, 4}).link {3} =
      simplex {0} := SetLike.ext fun σ ↦ by
    simp only [mem_link_nonempty, mem_sup, mem_simplex, Finset.disjoint_singleton_right]
    revert σ; decide
  refine .shed 3 (by simp only [mem_vertices, mem_sup, mem_simplex]; decide)
    (by rw [hdl]; exact .simplex _) (by rw [hlk]; exact .simplex _) fun σ hσ hdl_max ↦ by
    rw [isMaximalSimplex_iff, hlk] at hσ; rw [isMaximalSimplex_iff, hdl] at hdl_max
    revert σ hσ hdl_max; simp only [mem_simplex]; decide

/-- `K.deletion {1} = simplex {0, 2, 3} ⊔ simplex {0, 4, 5}` is NOT vertex-decomposable:
every active vertex admits a face maximal in both `link` and `deletion`. -/
theorem splittingCounterexample_dl_not_isVertexDecomposable :
    ¬ IsVertexDecomposable (splittingCounterexampleComplex.deletion {1}) := by
  intro hvd
  rcases isVertexDecomposable_iff.1 hvd with hbot | ⟨V, hV⟩ | ⟨v, hv, _, _, hmax⟩
  · have hm : ({0, 2, 3} : Finset (Fin 6)) ∈ splittingCounterexampleComplex.deletion {1} :=
      splittingCounterexample_deletion_one ▸ mem_sup.2 (Or.inl (by simp))
    rw [hbot] at hm; exact hm
  · have h2 : ({2} : Finset (Fin 6)) ∈ splittingCounterexampleComplex.deletion {1} :=
      splittingCounterexample_deletion_one ▸ mem_sup.2 (Or.inl (by simp))
    have h4 : ({4} : Finset (Fin 6)) ∈ splittingCounterexampleComplex.deletion {1} :=
      splittingCounterexample_deletion_one ▸ mem_sup.2 (Or.inr (by simp))
    rw [hV, mem_simplex] at h2 h4
    have h24 : ({2, 4} : Finset (Fin 6)) ∈ splittingCounterexampleComplex.deletion {1} := by
      rw [hV, mem_simplex]; exact ⟨Finset.insert_nonempty 2 {4},
        Finset.insert_subset (h2.2 (by simp)) (Finset.singleton_subset_iff.2 (h4.2 (by simp)))⟩
    rw [splittingCounterexample_deletion_one] at h24; revert h24
    simp only [mem_sup, mem_simplex]; decide
  · have hpair (w : Fin 6) (σ : Finset (Fin 6))
        (h1 : σ.Nonempty ∧ w ∉ σ ∧ (σ ∪ {w} ⊆ {0, 2, 3} ∨ σ ∪ {w} ⊆ {0, 4, 5}) ∧
          ∀ τ : Finset (Fin 6), τ.Nonempty ∧ w ∉ τ ∧
            (τ ∪ {w} ⊆ {0, 2, 3} ∨ τ ∪ {w} ⊆ {0, 4, 5}) → σ ⊆ τ → τ = σ)
        (h2 : σ.Nonempty ∧ w ∉ σ ∧ (σ ⊆ {0, 2, 3} ∨ σ ⊆ {0, 4, 5}) ∧
          ∀ τ : Finset (Fin 6), τ.Nonempty ∧ w ∉ τ ∧
            (τ ⊆ {0, 2, 3} ∨ τ ⊆ {0, 4, 5}) → σ ⊆ τ → τ = σ) :
        ((splittingCounterexampleComplex.deletion {1}).link {w}).IsMaximalSimplex σ ∧
          ((splittingCounterexampleComplex.deletion {1}).deletion {w}).IsMaximalSimplex σ := by
      refine ⟨?_, ?_⟩
      · rw [isMaximalSimplex_iff]; simp only [mem_link_nonempty, Finset.disjoint_singleton_right,
          splittingCounterexample_deletion_one, mem_sup, mem_simplex]
        refine ⟨⟨h1.1, h1.2.1, ?_⟩, fun τ ⟨hτ1, hτ2, hτ3⟩ ↦ h1.2.2.2 τ ⟨hτ1, hτ2, ?_⟩⟩
        · rcases h1.2.2.1 with h | h <;> [exact Or.inl ⟨h1.1.mono Finset.subset_union_left, h⟩;
            exact Or.inr ⟨h1.1.mono Finset.subset_union_left, h⟩]
        · rcases hτ3 with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
      · rw [isMaximalSimplex_iff]; simp only [mem_deletion, splittingCounterexample_deletion_one,
          mem_sup, mem_simplex, Finset.singleton_subset_iff]
        refine ⟨⟨?_, h2.2.1⟩, fun τ ⟨hτ3, hτ2⟩ hs ↦ h2.2.2.2 τ ⟨?_, hτ2, ?_⟩ hs⟩
        · rcases h2.2.2.1 with h | h <;> [exact Or.inl ⟨h2.1, h⟩; exact Or.inr ⟨h2.1, h⟩]
        · rcases hτ3 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        · rcases hτ3 with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    fin_cases v
    · exact (fun p ↦ hmax _ p.1 p.2) (hpair 0 {2, 3} (by decide) (by decide))
    · exfalso; revert hv; rw [mem_vertices, splittingCounterexample_deletion_one]
      simp only [mem_sup, mem_simplex]; decide
    · exact (fun p ↦ hmax _ p.1 p.2) (hpair 2 {0, 3} (by decide) (by decide))
    · exact (fun p ↦ hmax _ p.1 p.2) (hpair 3 {0, 2} (by decide) (by decide))
    · exact (fun p ↦ hmax _ p.1 p.2) (hpair 4 {0, 5} (by decide) (by decide))
    · exact (fun p ↦ hmax _ p.1 p.2) (hpair 5 {0, 4} (by decide) (by decide))

/-- No maximal simplex of `K.link {1}` (`{0, 3}`, `{0, 4}`) is maximal in `K.deletion {1}`. -/
theorem splittingCounterexample_no_maximal_lk_in_dl :
    ∀ σ, (splittingCounterexampleComplex.link {1}).IsMaximalSimplex σ →
      ¬ (splittingCounterexampleComplex.deletion {1}).IsMaximalSimplex σ := by
  intro σ hσ hdl
  rw [isMaximalSimplex_iff, splittingCounterexample_link_one] at hσ
  rw [isMaximalSimplex_iff, splittingCounterexample_deletion_one] at hdl
  revert σ hσ hdl; simp only [mem_sup, mem_simplex]; decide

/-- `K.deletion {1} ≠ K.closedStar {w}` for every `w : Fin 6`. -/
theorem splittingCounterexample_dl_ne_closedStar :
    ∀ w : Fin 6,
      splittingCounterexampleComplex.deletion {1} ≠
        splittingCounterexampleComplex.closedStar {w} := by
  let τ : Fin 6 → Finset (Fin 6)
    | 0 => {1} | 1 => {2} | 2 => {4} | 3 => {4} | 4 => {2} | 5 => {2}
  intro w h
  have hτ : τ w ∈ splittingCounterexampleComplex.deletion {1} ↔
      τ w ∈ splittingCounterexampleComplex.closedStar {w} := by rw [h]
  fin_cases w <;> (simp only [τ, mem_deletion, mem_closedStar_nonempty,
    mem_splittingCounterexampleComplex, Finset.singleton_subset_iff] at hτ; revert hτ; decide)

private lemma mem_link_zero_iff {σ : Finset (Fin 6)} :
    σ ∈ splittingCounterexampleComplex.link {0} ↔
      σ.Nonempty ∧ (σ ⊆ {2, 3} ∨ σ ⊆ {3, 1} ∨ σ ⊆ {1, 4} ∨ σ ⊆ {4, 5}) := by
  rw [splittingCounterexample_link_zero]; simp only [mem_sup, mem_simplex]; tauto

private def linkZeroStep (g : Fin 6 → Fin 6)
    (hg : ∀ σ : Finset (Fin 6), σ.Nonempty →
      (σ ⊆ {2, 3} ∨ σ ⊆ {3, 1} ∨ σ ⊆ {1, 4} ∨ σ ⊆ {4, 5}) →
      σ.image g ⊆ {2, 3} ∨ σ.image g ⊆ {3, 1} ∨ σ.image g ⊆ {1, 4} ∨ σ.image g ⊆ {4, 5}) :
    SimplicialMap (splittingCounterexampleComplex.link {0})
      (splittingCounterexampleComplex.link {0}) :=
  ⟨g, fun σ hσ ↦ by rw [mem_link_zero_iff] at hσ ⊢; exact ⟨hσ.1.image g, hg σ hσ.1 hσ.2⟩⟩

private lemma linkZeroStep_contiguous {g₁ g₂ : Fin 6 → Fin 6} {hg₁ hg₂}
    (hc : ∀ σ : Finset (Fin 6), σ.Nonempty →
      (σ ⊆ {2, 3} ∨ σ ⊆ {3, 1} ∨ σ ⊆ {1, 4} ∨ σ ⊆ {4, 5}) →
      σ.image g₁ ∪ σ.image g₂ ⊆ {2, 3} ∨ σ.image g₁ ∪ σ.image g₂ ⊆ {3, 1} ∨
        σ.image g₁ ∪ σ.image g₂ ⊆ {1, 4} ∨ σ.image g₁ ∪ σ.image g₂ ⊆ {4, 5}) :
    AreContiguous (linkZeroStep g₁ hg₁) (linkZeroStep g₂ hg₂) := fun σ hσ ↦ by
  rw [mem_link_zero_iff] at hσ ⊢
  exact ⟨(hσ.1.image g₁).mono Finset.subset_union_left, hc σ hσ.1 hσ.2⟩

/-- `K.link {0}` (the 4-edge path `a - b - v - c - d`) is strongly collapsible onto `1`. -/
theorem splittingCounterexample_link_zero_isStronglyCollapsible :
    (splittingCounterexampleComplex.link {0}).IsStronglyCollapsible := by
  let L := splittingCounterexampleComplex.link {0}
  have hv1 : ({1} : Finset (Fin 6)) ∈ L := by
    rw [mem_link_zero_iff]; exact ⟨by simp, Or.inr (Or.inl (by decide))⟩
  let g1 : Fin 6 → Fin 6 := fun | 2 => 3 | x => x
  let g2 : Fin 6 → Fin 6 := fun | 2 => 3 | 5 => 4 | x => x
  let g3 : Fin 6 → Fin 6 := fun | 2 => 1 | 3 => 1 | 5 => 4 | x => x
  let valid (g : Fin 6 → Fin 6) : Prop := ∀ σ : Finset (Fin 6), σ.Nonempty →
    (σ ⊆ {2, 3} ∨ σ ⊆ {3, 1} ∨ σ ⊆ {1, 4} ∨ σ ⊆ {4, 5}) →
    σ.image g ⊆ {2, 3} ∨ σ.image g ⊆ {3, 1} ∨ σ.image g ⊆ {1, 4} ∨ σ.image g ⊆ {4, 5}
  have hg0 : valid id := (by decide); have hg1 : valid g1 := (by decide)
  have hg2 : valid g2 := (by decide); have hg3 : valid g3 := (by decide)
  have hg4 : valid (fun _ ↦ 1) := by decide
  have hf0 : linkZeroStep id hg0 = SimplicialMap.id L :=
    DFunLike.ext _ _ fun _ ↦ by simp [linkZeroStep]
  have hf4 : linkZeroStep (fun _ ↦ 1) hg4 = SimplicialMap.const L L 1 hv1 :=
    DFunLike.ext _ _ fun _ ↦ by simp [linkZeroStep]
  refine ⟨1, hv1, ?_⟩
  rw [← hf0, ← hf4]
  exact .tail (.tail (.tail (.single
    (linkZeroStep_contiguous (hg₁ := hg0) (hg₂ := hg1) (by decide)))
    (linkZeroStep_contiguous (hg₁ := hg1) (hg₂ := hg2) (by decide)))
    (linkZeroStep_contiguous (hg₁ := hg2) (hg₂ := hg3) (by decide)))
    (linkZeroStep_contiguous (hg₁ := hg3) (hg₂ := hg4) (by decide))

/-- The geometric realization of `K.link {0}` is contractible. -/
theorem splittingCounterexample_link_zero_contractible :
    ContractibleSpace (AbstractSimplicialComplex.Realization
      (splittingCounterexampleComplex.link {0}).vertexComplex) :=
  splittingCounterexample_link_zero_isStronglyCollapsible
    |>.contractibleSpace_realization_vertexComplex

end Combinatorics

/-! ### 2. Simplex Join Homeomorphisms, Wedge Flattening, and Cone Null-Homotopies -/

section Helpers

private lemma ne_bot_of_mem {L : PreAbstractSimplicialComplex (Fin 6)} {σ : Finset (Fin 6)}
    (hσ : σ ∈ L) : L ≠ ⊥ := fun h ↦ by rw [h] at hσ; exact hσ

private def pjCongr {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    {L₁ L₂ : PreAbstractSimplicialComplex (Fin 6)} (h : L₁ = L₂) :
    ↥(polyhedralJoinEmptySubcomplex L₁ X) ≃ₜ ↥(polyhedralJoinEmptySubcomplex L₂ X) :=
  Homeomorph.setCongr
    (congrArg (fun K' ↦ (polyhedralJoinEmptySubcomplex K' X : Set (IndexedTopJoin X))) h)

private lemma isEmpty_pj_bot (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    IsEmpty ↥(polyhedralJoinEmptySubcomplex (⊥ : PreAbstractSimplicialComplex (Fin 6)) X) :=
  ⟨fun z ↦ by
    have hz := z.2
    rw [← SetLike.mem_coe, coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff] at hz
    exact hz⟩

private lemma simplex_closedStar_self {V : Finset (Fin 6)} {k : Fin 6} (hk : k ∈ V) :
    (simplex V).closedStar {k} = simplex V := SetLike.ext fun σ ↦
  ⟨fun h ↦ closedStar_le h, fun h ↦ mem_closedStar_nonempty.2
    ⟨(mem_simplex.1 h).1, mem_simplex.2 ⟨(Finset.singleton_nonempty k).mono
      Finset.subset_union_right, Finset.union_subset (mem_simplex.1 h).2 (by simp [hk])⟩⟩⟩

private lemma simplex_link_singleton_erase {V : Finset (Fin 6)} {k : Fin 6} (hk : k ∈ V) :
    (simplex V).link {k} = simplex (V.erase k) := SetLike.ext fun σ ↦ by
  simp only [mem_link_nonempty, mem_simplex, Finset.disjoint_singleton_right,
    Finset.subset_erase, Finset.union_subset_iff, Finset.singleton_subset_iff, hk, and_true,
    Finset.union_nonempty, Finset.singleton_nonempty, or_true, true_and]; tauto

private def simplexOneHomeomorph {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] (i : Fin 6) :
    ↥(polyhedralJoinEmptySubcomplex (simplex {i}) X) ≃ₜ X i :=
  have hcs : (simplex {i}).closedStar {i} = simplex {i} := simplex_closedStar_self (by simp)
  have hlk : (simplex {i}).link {i} = ⊥ :=
    (simplex_link_singleton_erase (by simp)).trans (by simp)
  have _ : IsEmpty ↥(polyhedralJoinEmptySubcomplex ((simplex {i}).link {i}) X) := by
    rw [hlk]; exact isEmpty_pj_bot X
  ((pjCongr hcs.symm).trans
    (polyhedralJoinEmptySubcomplex_closedStar_homeomorph (simplex {i})
      (by simp : i ∈ (simplex {i}).vertices) X).symm).trans
    (TopJoin.homeomorphEmptyLeft.trans Homeomorph.ulift)

private def simplexTwoHomeomorph {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] (i j : Fin 6) (hij : i ≠ j) :
    ↥(polyhedralJoinEmptySubcomplex (simplex {i, j}) X) ≃ₜ TopJoin (X i) (X j) :=
  have hcs : (simplex {i, j}).closedStar {j} = simplex {i, j} :=
    simplex_closedStar_self (by simp)
  have hlk : (simplex {i, j}).link {j} = simplex {i} := by
    rw [Finset.pair_comm]; exact (simplex_link_singleton_erase (by simp)).trans
      (by rw [Finset.erase_insert (by simp [hij.symm])])
  ((pjCongr hcs.symm).trans
    (polyhedralJoinEmptySubcomplex_closedStar_homeomorph (simplex {i, j})
      (by simp : j ∈ (simplex {i, j}).vertices) X).symm).trans
    (TopJoin.congrHomeomorph ((pjCongr hlk).trans (simplexOneHomeomorph i)) Homeomorph.ulift)

private def simplexThreeHomeomorph {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] (i j k : Fin 6)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ↥(polyhedralJoinEmptySubcomplex (simplex {i, j, k}) X) ≃ₜ
      TopJoin (TopJoin (X i) (X j)) (X k) :=
  have hcs : (simplex {i, j, k}).closedStar {k} = simplex {i, j, k} :=
    simplex_closedStar_self (by simp)
  have hlk : (simplex {i, j, k}).link {k} = simplex {i, j} := by
    have hset : ({i, j, k} : Finset (Fin 6)) = insert k {i, j} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]; exact (simplex_link_singleton_erase (by simp)).trans
      (by rw [Finset.erase_insert (by simp [hik.symm, hjk.symm])])
  ((pjCongr hcs.symm).trans
    (polyhedralJoinEmptySubcomplex_closedStar_homeomorph (simplex {i, j, k})
      (by simp : k ∈ (simplex {i, j, k}).vertices) X).symm).trans
    (TopJoin.congrHomeomorph ((pjCongr hlk).trans (simplexTwoHomeomorph i j hij))
      Homeomorph.ulift)

private lemma support_inl_eq {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)] (v : Fin 6)
    (x_v : X v) : (inl v x_v : IndexedTopJoin X).support = {v} := by
  ext j; simp only [mem_support_iff, Finset.mem_singleton]
  exact ⟨fun hj ↦ by_contra fun hne ↦ by simp [weight_inl_of_ne hne] at hj,
    fun hj ↦ by subst hj; simp⟩

private lemma nullhomotopic_inclusion_of_le_link_closedStar
    {K M L I : PreAbstractSimplicialComplex (Fin 6)}
    {v : Fin 6} (hv : v ∈ M.vertices) (hIM : I ≤ M.link {v}) (hML : M.closedStar {v} ≤ L)
    {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] (x_v : X v)
    (X_sub I_sub : Subcomplex (polyhedralJoinEmptySubcomplex K X : Set (IndexedTopJoin X)))
    (hI_eq : (I_sub : Set (IndexedTopJoin X)) = polyhedralJoinEmptySubcomplex I X)
    (hX_eq : (X_sub : Set (IndexedTopJoin X)) = polyhedralJoinEmptySubcomplex L X)
    (hle : I_sub ≤ X_sub) :
    (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 hle)).Nullhomotopic := by
  let e := polyhedralJoinEmptySubcomplex_closedStar_homeomorph M hv X
  have hvL : v ∈ L.vertices := mem_vertices.2 <| hML <| mem_closedStar.2
    ⟨mem_vertices.1 hv, by simpa using mem_vertices.1 hv⟩
  have hinl_mem : (inl v x_v : IndexedTopJoin X) ∈ (X_sub : Set (IndexedTopJoin X)) := by
    rw [hX_eq, coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff, support_inl_eq]
    exact mem_vertices.1 hvL
  let mapLk : C(↥I_sub, ↥(polyhedralJoinEmptySubcomplex (M.link {v}) X)) :=
    ⟨fun z ↦ ⟨z.1, prop_4_2_subcomplex hIM (by
        change z.1 ∈ (polyhedralJoinEmptySubcomplex I X : Set (IndexedTopJoin X))
        rw [← hI_eq]; exact z.2)⟩, continuous_subtype_val.subtype_mk _⟩
  have hmem (p : unitInterval × ↥I_sub) :
      (e (TopJoin.seg p.1 (mapLk p.2) (ULift.up x_v))).1 ∈ (X_sub : Set (IndexedTopJoin X)) :=
    hX_eq ▸ prop_4_2_subcomplex hML (e (TopJoin.seg p.1 (mapLk p.2) (ULift.up x_v))).2
  refine ⟨⟨inl v x_v, hinl_mem⟩, ⟨{
    toFun := fun p ↦ ⟨(e (TopJoin.seg p.1 (mapLk p.2) (ULift.up x_v))).1, hmem p⟩
    continuous_toFun :=
      (continuous_subtype_val.comp (e.continuous.comp (TopJoin.continuous_seg.comp
        (continuous_fst.prodMk ((mapLk.continuous.comp continuous_snd).prodMk
          continuous_const))))).subtype_mk hmem
    map_zero_left := fun z ↦ Subtype.ext <| by
      change ((e (TopJoin.seg 0 (mapLk z) (ULift.up x_v))).1 : IndexedTopJoin X) = z.1
      rw [TopJoin.seg_zero]
      exact polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inl M hv X (mapLk z)
    map_one_left := fun z ↦ Subtype.ext <| by
      change ((e (TopJoin.seg 1 (mapLk z) (ULift.up x_v))).1 : IndexedTopJoin X) = inl v x_v
      rw [TopJoin.seg_one]
      exact polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inr M hv X (ULift.up x_v) }⟩⟩

private lemma pathConnectedSpace_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] (e : A ≃ₜ B) : PathConnectedSpace B :=
  pathConnectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using
      (pathConnectedSpace_iff_univ.1 inferInstance).image' e.continuous.continuousOn

private lemma nonempty_pj_of_ne_bot {L : PreAbstractSimplicialComplex (Fin 6)} (hL : L ≠ ⊥)
    (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] : Nonempty ↥(polyhedralJoinEmptySubcomplex L X) := by
  have hne : L.faces.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hL (SetLike.ext fun τ ↦ ⟨fun hτ ↦ False.elim (by
        change τ ∈ L.faces at hτ; rw [h] at hτ; exact hτ), False.elim⟩)
  obtain ⟨σ, hσ⟩ := hne; obtain ⟨k, hk⟩ := (L.isRelLowerSet_faces hσ).1
  refine ⟨⟨inl k (Classical.arbitrary _), ?_⟩⟩
  rw [← SetLike.mem_coe, coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff,
    support_inl_eq]
  exact (L.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hk) (by simp)

private lemma pathConnected_closedStar {L : PreAbstractSimplicialComplex (Fin 6)} {v : Fin 6}
    (hv : v ∈ L.vertices) (hcs : L.closedStar {v} = L) (hlk : L.link {v} ≠ ⊥)
    {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex L X) :=
  have _ := nonempty_pj_of_ne_bot hlk X
  pathConnectedSpace_of_homeomorph
    ((polyhedralJoinEmptySubcomplex_closedStar_homeomorph L hv X).trans (pjCongr hcs))

private lemma topJoin_inl_mem_skeletonLT_one {A B : Type u} [TopologicalSpace A] [T2Space A]
    [hCWA : CWComplex (univ : Set A)] [hFinA : RelCWComplex.Finite (univ : Set A)]
    [TopologicalSpace B] [T2Space B] [hCWB : CWComplex (univ : Set B)]
    [hFinB : RelCWComplex.Finite (univ : Set B)] {a : A}
    (ha : a ∈ skeletonLT (univ : Set A) 1) :
    (TopJoin.inl a : TopJoin A B) ∈ skeletonLT (univ : Set (TopJoin A B)) 1 := by
  obtain ⟨m, hm, c, hca⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 ha
  obtain rfl : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hm)
  exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨0, zero_lt_one,
    (TopJoin.cellJoinEquiv 0).symm (TopJoin.JoinCell.inl c),
    by rw [TopJoin.openCell_cellJoinEquiv_symm_inl]; exact ⟨a, hca, rfl⟩⟩

private lemma topJoin_inr_mem_skeletonLT_one {A B : Type u} [TopologicalSpace A] [T2Space A]
    [hCWA : CWComplex (univ : Set A)] [hFinA : RelCWComplex.Finite (univ : Set A)]
    [TopologicalSpace B] [T2Space B] [hCWB : CWComplex (univ : Set B)]
    [hFinB : RelCWComplex.Finite (univ : Set B)] {b : B}
    (hb : b ∈ skeletonLT (univ : Set B) 1) :
    (TopJoin.inr b : TopJoin A B) ∈ skeletonLT (univ : Set (TopJoin A B)) 1 := by
  obtain ⟨m, hm, c, hcb⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 hb
  obtain rfl : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hm)
  exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨0, zero_lt_one,
    (TopJoin.cellJoinEquiv 0).symm (TopJoin.JoinCell.inr c),
    by rw [TopJoin.openCell_cellJoinEquiv_symm_inr]; exact ⟨b, hcb, rfl⟩⟩

private lemma discrete_finite_cw {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] :
    let _ : CWComplex (univ : Set A) := CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
    RelCWComplex.Finite (univ : Set A) :=
  let _ : CWComplex (univ : Set A) := CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
      cases m with | zero => omega | succ _ => exact inferInstanceAs (IsEmpty PEmpty)⟩
    finite_cell := fun | 0 => inferInstanceAs (Finite ↥(univ : Set A))
                       | _ + 1 => inferInstanceAs (Finite PEmpty) }

private def topJoin_swapMidHomeomorph {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space A] [T2Space B] [T2Space C]
    [CompactSpace A] [CompactSpace B] [CompactSpace C] :
    TopJoin (TopJoin A B) C ≃ₜ TopJoin (TopJoin A C) B :=
  (TopJoin.assocHomeomorph (X := A) (Y := B) (Z := C)).trans
    ((TopJoin.congrHomeomorph (.refl A) (TopJoin.commHomeomorph (X := B) (Y := C))).trans
      (TopJoin.assocHomeomorph (X := A) (Y := C) (Z := B)).symm)

private def wedgeThree_ofFin3 {A₀ A₁ A₂ : Type u} [TopologicalSpace A₀] [TopologicalSpace A₁]
    [TopologicalSpace A₂] {a₀ : A₀} {a₁ : A₁} {a₂ : A₂}
    {Y : Fin 3 → Type u} [∀ j, TopologicalSpace (Y j)] {y : ∀ j, Y j}
    (e₀ : A₀ ≃ₜ Y 0) (e₁ : A₁ ≃ₜ Y 1) (e₂ : A₂ ≃ₜ Y 2)
    (he₀ : e₀ a₀ = y 0) (he₁ : e₁ a₁ = y 1) (he₂ : e₂ a₂ = y 2) :
    TauCeti.WedgeSum (wedgeThreePt a₀ a₁ a₂) ≃ₜ TauCeti.WedgeSum y :=
  TauCeti.WedgeSum.congrHomeomorph (fun | ⟨0, _⟩ => e₀ | ⟨1, _⟩ => e₁ | ⟨2, _⟩ => e₂)
    fun j ↦ by fin_cases j <;> assumption

private def wedgeThree_ofFin3_refl {Y : Fin 3 → Type u} [∀ j, TopologicalSpace (Y j)]
    (y : ∀ j, Y j) :
    TauCeti.WedgeSum (wedgeThreePt (y 0) (y 1) (y 2)) ≃ₜ TauCeti.WedgeSum y :=
  wedgeThree_ofFin3 (.refl _) (.refl _) (.refl _) rfl rfl rfl

private def twoPointGluingWedgeHomeo {X₀ X₁ A : Type u} [TopologicalSpace X₀]
    [TopologicalSpace X₁] [TopologicalSpace A] (u₀ : X₀) (v₀ : X₁) :
    TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := A) u₀ v₀) ≃ₜ
      TauCeti.WedgeSum (wedgeThreePt u₀ v₀
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)) :=
  TauCeti.WedgeSum.congrHomeomorph (fun _ ↦ .refl _) fun j ↦ by fin_cases j <;> rfl

private def wedgeThree_perm {A₀ A₁ A₂ : Type u} [TopologicalSpace A₀] [TopologicalSpace A₁]
    [TopologicalSpace A₂] (a₀ : A₀) (a₁ : A₁) (a₂ : A₂) :
    TauCeti.WedgeSum (wedgeThreePt a₀ a₁ a₂) ≃ₜ TauCeti.WedgeSum (wedgeThreePt a₁ a₂ a₀) :=
  let perm : Fin 3 ≃ Fin 3 :=
    { toFun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
      invFun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  (wedgeThree_ofFin3_refl (fun i ↦ wedgeThreePt a₁ a₂ a₀ (perm i))).trans
    (TauCeti.WedgeSum.equivHomeomorph (wedgeThreePt a₁ a₂ a₀) perm)

private lemma wedgeThree_homotopyEquivCongr {A₀ A₁ A₂ B₀ B₁ B₂ : Type u}
    [TopologicalSpace A₀] [TopologicalSpace A₁] [TopologicalSpace A₂]
    [TopologicalSpace B₀] [TopologicalSpace B₁] [TopologicalSpace B₂]
    [T2Space A₀] [T2Space A₁] [T2Space A₂] [T2Space B₀] [T2Space B₁] [T2Space B₂]
    [PathConnectedSpace B₀] [PathConnectedSpace B₁] [PathConnectedSpace B₂]
    {a₀ : A₀} {a₁ : A₁} {a₂ : A₂} {b₀ : B₀} {b₁ : B₁} {b₂ : B₂}
    (ha₀ : TauCeti.HasHomotopyExtensionProperty ({a₀} : Set A₀))
    (ha₁ : TauCeti.HasHomotopyExtensionProperty ({a₁} : Set A₁))
    (ha₂ : TauCeti.HasHomotopyExtensionProperty ({a₂} : Set A₂))
    (hb₀ : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set B₀))
    (hb₁ : TauCeti.HasHomotopyExtensionProperty ({b₁} : Set B₁))
    (hb₂ : TauCeti.HasHomotopyExtensionProperty ({b₂} : Set B₂))
    (e₀ : A₀ ≃ₕ B₀) (e₁ : A₁ ≃ₕ B₁) (e₂ : A₂ ≃ₕ B₂) :
    Nonempty (TauCeti.WedgeSum (wedgeThreePt a₀ a₁ a₂) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt b₀ b₁ b₂)) := by
  let FA := wedgeThreeFamily A₀ A₁ A₂; let FB := wedgeThreeFamily B₀ B₁ B₂
  have _ (j : Fin 3) : T2Space (FA j) := by fin_cases j <;> infer_instance
  have _ (j : Fin 3) : T2Space (FB j) := by fin_cases j <;> infer_instance
  have _ (j : Fin 3) : PathConnectedSpace (FB j) := by fin_cases j <;> infer_instance
  exact TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected (fun _ ↦ isClosed_singleton)
    (fun | ⟨0, _⟩ => ha₀ | ⟨1, _⟩ => ha₁ | ⟨2, _⟩ => ha₂) (fun _ ↦ isClosed_singleton)
    (fun | ⟨0, _⟩ => hb₀ | ⟨1, _⟩ => hb₁ | ⟨2, _⟩ => hb₂)
    (fun | ⟨0, _⟩ => e₀ | ⟨1, _⟩ => e₁ | ⟨2, _⟩ => e₂)

private lemma wedgeTwo_homotopyEquivCongr {A₀ A₁ B₀ B₁ : Type u}
    [TopologicalSpace A₀] [TopologicalSpace A₁] [TopologicalSpace B₀] [TopologicalSpace B₁]
    [T2Space A₀] [T2Space A₁] [T2Space B₀] [T2Space B₁]
    [PathConnectedSpace B₀] [PathConnectedSpace B₁]
    {a₀ : A₀} {a₁ : A₁} {b₀ : B₀} {b₁ : B₁}
    (ha₀ : TauCeti.HasHomotopyExtensionProperty ({a₀} : Set A₀))
    (ha₁ : TauCeti.HasHomotopyExtensionProperty ({a₁} : Set A₁))
    (hb₀ : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set B₀))
    (hb₁ : TauCeti.HasHomotopyExtensionProperty ({b₁} : Set B₁))
    (e₀ : A₀ ≃ₕ B₀) (e₁ : A₁ ≃ₕ B₁) :
    Nonempty (TopWedge a₀ a₁ ≃ₕ TopWedge b₀ b₁) := by
  let FA := TauCeti.WedgeSum.pairFamily A₀ A₁; let FB := TauCeti.WedgeSum.pairFamily B₀ B₁
  have _ (b : Bool) : T2Space (FA b) := by cases b <;> infer_instance
  have _ (b : Bool) : T2Space (FB b) := by cases b <;> infer_instance
  have _ (b : Bool) : PathConnectedSpace (FB b) := by cases b <;> infer_instance
  exact TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected (fun _ ↦ isClosed_singleton)
    (Bool.rec ha₀ ha₁) (fun _ ↦ isClosed_singleton) (Bool.rec hb₀ hb₁) (Bool.rec e₀ e₁)

private def wedgeSigmaHomeomorph {α : Type} {ι : α → Type} {X : (Σ a, ι a) → Type u}
    [∀ p, TopologicalSpace (X p)] (x : ∀ p, X p) :
    TauCeti.WedgeSum (fun a : α ↦ TauCeti.WedgeSum.base (fun i : ι a ↦ x ⟨a, i⟩)) ≃ₜ
      TauCeti.WedgeSum x :=
  let baseW (a : α) := TauCeti.WedgeSum.base (fun i : ι a ↦ x ⟨a, i⟩)
  let f : C(TauCeti.WedgeSum baseW, TauCeti.WedgeSum x) :=
    TauCeti.WedgeSum.lift
      (fun a ↦ TauCeti.WedgeSum.lift (fun i ↦ TauCeti.WedgeSum.incl x ⟨a, i⟩)
        (TauCeti.WedgeSum.base x) fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
      (TauCeti.WedgeSum.base x) fun _ ↦ TauCeti.WedgeSum.lift_base _ _ _
  let g : C(TauCeti.WedgeSum x, TauCeti.WedgeSum baseW) :=
    TauCeti.WedgeSum.lift
      (fun p ↦ (TauCeti.WedgeSum.incl baseW p.1).comp
        (TauCeti.WedgeSum.incl (fun i : ι p.1 ↦ x ⟨p.1, i⟩) p.2))
      (TauCeti.WedgeSum.base baseW) fun p ↦ by simp [baseW]
  { toFun := f, invFun := g
    left_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        change g (f (TauCeti.WedgeSum.base baseW)) = TauCeti.WedgeSum.base baseW
        simp only [f, g, TauCeti.WedgeSum.lift_base]
      | incl a u =>
        induction u using TauCeti.WedgeSum.ind with
        | base =>
          change g (f (TauCeti.WedgeSum.incl baseW a (TauCeti.WedgeSum.base _))) = _
          simp only [f, g, TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_base]
          exact (TauCeti.WedgeSum.incl_apply_self (x := baseW) a).symm
        | incl i y =>
          change g (f (TauCeti.WedgeSum.incl baseW a (TauCeti.WedgeSum.incl _ i y))) = _
          simp only [f, g, TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply]; rfl
    right_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base => simp only [f, g, TauCeti.WedgeSum.lift_base]
      | incl p y => simp only [f, g, TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply]
    continuous_toFun := f.continuous, continuous_invFun := g.continuous }

private def wedgeThreeToNested {X₀ X₁ X₂ : Type u} [TopologicalSpace X₀]
    [TopologicalSpace X₁] [TopologicalSpace X₂] (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) :
    TauCeti.WedgeSum (wedgeThreePt x₀ x₁ x₂) ≃ₜ
      TopWedge x₀ (TauCeti.WedgeSum.base (TauCeti.WedgeSum.pairPt x₁ x₂)) :=
  let pt3 := wedgeThreePt x₀ x₁ x₂; let pt12 := TauCeti.WedgeSum.pairPt x₁ x₂
  let ptNest := TauCeti.WedgeSum.pairPt x₀ (TauCeti.WedgeSum.base pt12)
  let f : C(TauCeti.WedgeSum pt3, TauCeti.WedgeSum ptNest) :=
    TauCeti.WedgeSum.lift (fun
      | ⟨0, _⟩ => TauCeti.WedgeSum.incl ptNest false
      | ⟨1, _⟩ => (TauCeti.WedgeSum.incl ptNest true).comp (TauCeti.WedgeSum.incl pt12 false)
      | ⟨2, _⟩ => (TauCeti.WedgeSum.incl ptNest true).comp (TauCeti.WedgeSum.incl pt12 true))
      (TauCeti.WedgeSum.base ptNest) fun j ↦ by
        fin_cases j
        · exact TauCeti.WedgeSum.incl_apply_self (x := ptNest) false
        · exact (congrArg (TauCeti.WedgeSum.incl ptNest true)
            (TauCeti.WedgeSum.incl_apply_self (x := pt12) false)).trans
            (TauCeti.WedgeSum.incl_apply_self (x := ptNest) true)
        · exact (congrArg (TauCeti.WedgeSum.incl ptNest true)
            (TauCeti.WedgeSum.incl_apply_self (x := pt12) true)).trans
            (TauCeti.WedgeSum.incl_apply_self (x := ptNest) true)
  let g12 : C(TauCeti.WedgeSum pt12, TauCeti.WedgeSum pt3) :=
    TauCeti.WedgeSum.lift (fun | false => TauCeti.WedgeSum.incl pt3 1
                                | true => TauCeti.WedgeSum.incl pt3 2)
      (TauCeti.WedgeSum.base pt3) fun b ↦ by
        cases b <;> [exact TauCeti.WedgeSum.incl_apply_self (x := pt3) 1;
          exact TauCeti.WedgeSum.incl_apply_self (x := pt3) 2]
  let g : C(TauCeti.WedgeSum ptNest, TauCeti.WedgeSum pt3) :=
    TauCeti.WedgeSum.lift (fun | false => TauCeti.WedgeSum.incl pt3 0 | true => g12)
      (TauCeti.WedgeSum.base pt3) fun b ↦ by
        cases b <;> [exact TauCeti.WedgeSum.incl_apply_self (x := pt3) 0;
          exact TauCeti.WedgeSum.lift_base _ _ _]
  { toFun := f, invFun := g
    left_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        change g (f (TauCeti.WedgeSum.base pt3)) = TauCeti.WedgeSum.base pt3
        simp only [f, g, TauCeti.WedgeSum.lift_base]
      | incl j y =>
        fin_cases j <;> simp only [f, g, g12, pt3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply]
    right_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        change f (g (TauCeti.WedgeSum.base ptNest)) = TauCeti.WedgeSum.base ptNest
        simp only [f, g, TauCeti.WedgeSum.lift_base]
      | incl b u =>
        cases b with
        | false =>
          change f (g (TauCeti.WedgeSum.incl ptNest false u)) = _
          simp only [f, g, TauCeti.WedgeSum.lift_incl]; rfl
        | true =>
          induction u using TauCeti.WedgeSum.ind with
          | base =>
            change f (g (TauCeti.WedgeSum.incl ptNest true (TauCeti.WedgeSum.base pt12))) = _
            simp only [f, g, g12, TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_base]
            exact (TauCeti.WedgeSum.incl_apply_self (x := ptNest) true).symm
          | incl c z =>
            cases c <;> simp only [f, g, g12, ptNest, pt12, TauCeti.WedgeSum.lift_incl,
              ContinuousMap.comp_apply]
    continuous_toFun := f.continuous, continuous_invFun := g.continuous }

private lemma hep_north (Z : Type u) [TopologicalSpace Z] :
    TauCeti.HasHomotopyExtensionProperty
      ({TauCeti.UnreducedSuspension.north} : Set (TauCeti.UnreducedSuspension Z)) :=
  TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north Z

private lemma hep_inl {U : Type u} (V : Type u) [TopologicalSpace U] [TopologicalSpace V]
    [T2Space U] {u₀ : U} (h : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set U)) :
    TauCeti.HasHomotopyExtensionProperty ({(TopJoin.inl u₀ : TopJoin U V)} : Set _) :=
  TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton h

private def wedgeUniqueSymm {Y : Fin 1 → Type u} [∀ i, TopologicalSpace (Y i)] (y : ∀ i, Y i) :
    Y 0 ≃ₕ TauCeti.WedgeSum y :=
  (TauCeti.WedgeSum.uniqueHomeomorph y).symm.toHomotopyEquiv

private lemma wedgeThree_pullback {A₀ A₁ A₂ : Type u} [TopologicalSpace A₀]
    [TopologicalSpace A₁] [TopologicalSpace A₂] [T2Space A₀] [T2Space A₁] [T2Space A₂]
    {a₀ : A₀} {a₁ : A₁} {a₂ : A₂}
    (ha₀ : TauCeti.HasHomotopyExtensionProperty ({a₀} : Set A₀))
    (ha₁ : TauCeti.HasHomotopyExtensionProperty ({a₁} : Set A₁))
    (ha₂ : TauCeti.HasHomotopyExtensionProperty ({a₂} : Set A₂))
    {ι : Type} {n : Fin 3 → ℕ} (he : (Σ a : Fin 3, Fin (n a)) ≃ ι)
    {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, PathConnectedSpace (Y i)] {y : ∀ i, Y i}
    (hy : ∀ i, TauCeti.HasHomotopyExtensionProperty ({y i} : Set (Y i)))
    (e₀ : A₀ ≃ₕ TauCeti.WedgeSum (fun i : Fin (n 0) ↦ y (he ⟨0, i⟩)))
    (e₁ : A₁ ≃ₕ TauCeti.WedgeSum (fun i : Fin (n 1) ↦ y (he ⟨1, i⟩)))
    (e₂ : A₂ ≃ₕ TauCeti.WedgeSum (fun i : Fin (n 2) ↦ y (he ⟨2, i⟩))) :
    Nonempty (TauCeti.WedgeSum (wedgeThreePt a₀ a₁ a₂) ≃ₕ TauCeti.WedgeSum y) := by
  let y' (a : Fin 3) (i : Fin (n a)) : Y (he ⟨a, i⟩) := y (he ⟨a, i⟩)
  let _ : ∀ a : Fin 3, T2Space (TauCeti.WedgeSum (y' a)) := fun _ ↦ TauCeti.WedgeSum.instT2Space
  let _ : ∀ a : Fin 3, PathConnectedSpace (TauCeti.WedgeSum (y' a)) :=
    fun _ ↦ TauCeti.WedgeSum.instPathConnectedSpace
  have hhep (a : Fin 3) : TauCeti.HasHomotopyExtensionProperty
      ({TauCeti.WedgeSum.base (y' a)} : Set (TauCeti.WedgeSum (y' a))) :=
    TauCeti.WedgeSum.hasHomotopyExtensionProperty_base (y' a)
      (fun _ ↦ isClosed_singleton) (fun i ↦ hy (he ⟨a, i⟩))
  obtain ⟨eW⟩ := wedgeThree_homotopyEquivCongr ha₀ ha₁ ha₂ (hhep 0) (hhep 1) (hhep 2) e₀ e₁ e₂
  exact ⟨((eW.trans (wedgeThree_ofFin3_refl fun a ↦
    TauCeti.WedgeSum.base (y' a)).toHomotopyEquiv).trans
    (wedgeSigmaHomeomorph fun p ↦ y (he p)).toHomotopyEquiv).trans
    (TauCeti.WedgeSum.equivHomeomorph y he).toHomotopyEquiv⟩

end Helpers

/-! ### 3. Homotopy Decompositions of Remark 4.6 (Okura L748-763) -/

section Decompositions

/-- The 7-summand family `(X_u * X_a * X_b) ∨ (X_u * X_b * X_v) ∨ (X_u * X_v * X_c) ∨
(X_u * X_c * X_d) ∨ Σ(X_u * X_b) ∨ Σ(X_u * X_v) ∨ Σ(X_u * X_c)` appearing in Okura's Remark 4.6
decomposition of `Z*(K; X)`. -/
abbrev rem46TotalFamily (X : Fin 6 → Type u) : Fin 7 → Type u
  | ⟨0, _⟩ => TopJoin (TopJoin (X 0) (X 2)) (X 3)
  | ⟨1, _⟩ => TopJoin (TopJoin (X 0) (X 3)) (X 1)
  | ⟨2, _⟩ => TopJoin (TopJoin (X 0) (X 1)) (X 4)
  | ⟨3, _⟩ => TopJoin (TopJoin (X 0) (X 4)) (X 5)
  | ⟨4, _⟩ => TauCeti.UnreducedSuspension (TopJoin (X 0) (X 3))
  | ⟨5, _⟩ => TauCeti.UnreducedSuspension (TopJoin (X 0) (X 1))
  | ⟨6, _⟩ => TauCeti.UnreducedSuspension (TopJoin (X 0) (X 4))

/-- Topological space instances on `rem46TotalFamily X`. -/
@[instance_reducible]
scoped instance instTopologicalSpaceRem46TotalFamily (X : Fin 6 → Type u)
    [∀ i, TopologicalSpace (X i)] : ∀ j, TopologicalSpace (rem46TotalFamily X j)
  | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace (TopJoin (TopJoin (X 0) (X 2)) (X 3)))
  | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace (TopJoin (TopJoin (X 0) (X 3)) (X 1)))
  | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace (TopJoin (TopJoin (X 0) (X 1)) (X 4)))
  | ⟨3, _⟩ => inferInstanceAs (TopologicalSpace (TopJoin (TopJoin (X 0) (X 4)) (X 5)))
  | ⟨4, _⟩ =>
    inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension (TopJoin (X 0) (X 3))))
  | ⟨5, _⟩ =>
    inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension (TopJoin (X 0) (X 1))))
  | ⟨6, _⟩ =>
    inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension (TopJoin (X 0) (X 4))))

/-- Distinguished `0`-cell basepoints for `rem46TotalFamily X` determined by `x : ∀ i, X i`. -/
@[expose] def rem46TotalPt {X : Fin 6 → Type u} (x : ∀ i, X i) : ∀ j, rem46TotalFamily X j
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => TopJoin.inl (TopJoin.inl (x 0))
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => TauCeti.UnreducedSuspension.north

private lemma rem46TotalFamily_pc {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, Nonempty (X i)] : ∀ j, PathConnectedSpace (rem46TotalFamily X j)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => TopJoin.instPathConnectedSpace
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace

private lemma rem46TotalFamily_t2 {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] : ∀ j, T2Space (rem46TotalFamily X j)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => TopJoin.instT2Space
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => TauCeti.UnreducedSuspension.instT2Space

private lemma rem46TotalPt_hep {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, CWComplex (univ : Set (X i))]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    ∀ j, TauCeti.HasHomotopyExtensionProperty ({rem46TotalPt x j} : Set (rem46TotalFamily X j))
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      hep_inl _ (hep_inl _ (hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)))
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => hep_north _

private lemma rem_4_6_step_gluing (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    (M L J : PreAbstractSimplicialComplex (Fin 6))
    (hJ_sup : M ⊔ L = J) {I : PreAbstractSimplicialComplex (Fin 6)} (hML_inf : M ⊓ L = I)
    {vM vL : Fin 6} (hvM : vM ∈ M.vertices) (hvL : vL ∈ L.vertices)
    (hIM : I ≤ M.link {vM}) (hM_cs : M.closedStar {vM} ≤ M)
    (hIL : I ≤ L.link {vL}) (hL_cs : L.closedStar {vL} ≤ L) (hI_ne : I ≠ ⊥)
    [PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex M X)]
    [PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex L X)] (x_vM : X vM) (x_vL : X vL) :
    ∃ (u₀ : ↥(polyhedralJoinEmptySubcomplex M X))
      (v₀ : ↥(polyhedralJoinEmptySubcomplex L X)),
      TauCeti.HasHomotopyExtensionProperty ({u₀} : Set _) ∧
      TauCeti.HasHomotopyExtensionProperty ({v₀} : Set _) ∧
      Nonempty (↥(polyhedralJoinEmptySubcomplex J X) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt u₀ v₀
          (TauCeti.UnreducedSuspension.north :
            TauCeti.UnreducedSuspension ↥(polyhedralJoinEmptySubcomplex I X)))) := by
  let PJ := polyhedralJoinEmptySubcomplex J X
  let X₁ : Subcomplex (PJ : Set (IndexedTopJoin X)) :=
    Subcomplex.ofLE (prop_4_2_subcomplex (hJ_sup ▸ le_sup_left : M ≤ J))
  let X₂ : Subcomplex (PJ : Set (IndexedTopJoin X)) :=
    Subcomplex.ofLE (prop_4_2_subcomplex (hJ_sup ▸ le_sup_right : L ≤ J))
  have hsup : X₁ ⊔ X₂ = ⊤ := SetLike.coe_injective <| by
    rw [Subcomplex.coe_sup, Subcomplex.coe_ofLE, Subcomplex.coe_ofLE, Subcomplex.coe_top]
    exact congrArg SetLike.coe (by rw [← prop_4_2_union, hJ_sup] :
      polyhedralJoinEmptySubcomplex M X ⊔ polyhedralJoinEmptySubcomplex L X = PJ)
  have hinf_coe :
      ((X₁ ⊓ X₂ : Subcomplex (PJ : Set (IndexedTopJoin X))) : Set (IndexedTopJoin X)) =
        polyhedralJoinEmptySubcomplex I X := by
    rw [Subcomplex.coe_inf, Subcomplex.coe_ofLE, Subcomplex.coe_ofLE]
    exact congrArg SetLike.coe (by rw [← prop_4_2_inter, hML_inf] :
      polyhedralJoinEmptySubcomplex M X ⊓ polyhedralJoinEmptySubcomplex L X =
        polyhedralJoinEmptySubcomplex I X)
  let eM : ↥X₁ ≃ₜ ↥(polyhedralJoinEmptySubcomplex M X) :=
    Homeomorph.setCongr (Subcomplex.coe_ofLE _)
  let eL : ↥X₂ ≃ₜ ↥(polyhedralJoinEmptySubcomplex L X) :=
    Homeomorph.setCongr (Subcomplex.coe_ofLE _)
  let eI : ↥(X₁ ⊓ X₂) ≃ₜ ↥(polyhedralJoinEmptySubcomplex I X) := Homeomorph.setCongr hinf_coe
  have _ : PathConnectedSpace ↥X₁ := pathConnectedSpace_of_homeomorph eM.symm
  have _ : PathConnectedSpace ↥X₂ := pathConnectedSpace_of_homeomorph eL.symm
  have _ := nonempty_pj_of_ne_bot hI_ne X
  have _ : Nonempty ↥(X₁ ⊓ X₂) := ⟨eI.symm (Classical.arbitrary _)⟩
  have hi₁ := nullhomotopic_inclusion_of_le_link_closedStar hvM hIM hM_cs
    x_vM X₁ (X₁ ⊓ X₂) hinf_coe (Subcomplex.coe_ofLE _) inf_le_left
  have hi₂ := nullhomotopic_inclusion_of_le_link_closedStar hvL hIL hL_cs
    x_vL X₂ (X₁ ⊓ X₂) hinf_coe (Subcomplex.coe_ofLE _) inf_le_right
  obtain ⟨u₀p, hu₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    ⟨(eM.symm (Classical.arbitrary _)).1, (eM.symm (Classical.arbitrary _)).2⟩
  obtain ⟨v₀p, hv₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    ⟨(eL.symm (Classical.arbitrary _)).1, (eL.symm (Classical.arbitrary _)).2⟩
  let u₀ : ↥X₁ := ⟨u₀p, (skeletonLT _ 1).subset_complex hu₀_skel⟩
  let v₀ : ↥X₂ := ⟨v₀p, (skeletonLT _ 1).subset_complex hv₀_skel⟩
  let eGlue := (lemma_2_2_part2_at (C := (PJ : Set (IndexedTopJoin X))) hsup hi₁ hi₂
    (u₀ := u₀) (v₀ := v₀) hu₀_skel hv₀_skel).trans
    (twoPointGluingWedgeHomeo u₀ v₀).toHomotopyEquiv
  have hu₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
    (C := (X₁ : Set (IndexedTopJoin X))) (x := u₀) hu₀_skel
  have hv₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
    (C := (X₂ : Set (IndexedTopJoin X))) (x := v₀) hv₀_skel
  have hu₀'_hep : TauCeti.HasHomotopyExtensionProperty ({eM u₀} : Set _) := by
    simpa using hu₀_hep.of_homeomorph_singleton isClosed_singleton eM
  have hv₀'_hep : TauCeti.HasHomotopyExtensionProperty ({eL v₀} : Set _) := by
    simpa using hv₀_hep.of_homeomorph_singleton isClosed_singleton eL
  obtain ⟨eW⟩ := wedgeThree_homotopyEquivCongr hu₀_hep hv₀_hep (hep_north _) hu₀'_hep hv₀'_hep
    (hep_north _) eM.toHomotopyEquiv eL.toHomotopyEquiv
    eI.unreducedSuspensionCongr.toHomotopyEquiv
  exact ⟨eM u₀, eL v₀, hu₀'_hep, hv₀'_hep, ⟨eGlue.trans eW⟩⟩

/-- Okura L751: `Z*(lk_K(1); X) ≃ₕ (X 0 * X 3) ∨ (X 0 * X 4) ∨ Σ(X 0)`. -/
theorem rem_4_6_lk_homotopyEquiv (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    Nonempty (↥(polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.link {1}) X) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt (TopJoin.inl (x 0) : TopJoin (X 0) (X 3))
        (TopJoin.inl (x 0) : TopJoin (X 0) (X 4))
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0)))) := by
  let L := splittingCounterexampleComplex.link {1}
  have hL : L = simplex {0, 3} ⊔ simplex {0, 4} := splittingCounterexample_link_one
  have hlk3 : L.link {3} = simplex {0} := SetLike.ext fun σ ↦ by
    simp only [L, hL, mem_link_nonempty, mem_sup, mem_simplex, Finset.disjoint_singleton_right]
    revert σ; decide
  have hdl3 : L.deletion {3} = simplex {0, 4} := SetLike.ext fun σ ↦ by
    simp only [L, hL, mem_deletion, mem_sup, mem_simplex, Finset.singleton_subset_iff]
    revert σ; decide
  have hcs4 : L.closedStar {4} = simplex {0, 4} := SetLike.ext fun σ ↦ by
    simp only [L, hL, mem_closedStar_nonempty, mem_sup, mem_simplex]; revert σ; decide
  obtain ⟨x₃, y_dl, hx₃, hy_dl, ⟨eSpl⟩⟩ := theorem_4_5_splitting L (v := 3) (w := 4)
    (by rw [mem_vertices, hL]; simp) (by rw [mem_vertices, hL]; simp)
    (ne_bot_of_mem (by rw [hlk3]; simp : ({0} : Finset (Fin 6)) ∈ L.link {3}))
    (hdl3.trans hcs4.symm) X
  let e0 := (pjCongr (X := X) hlk3).trans (simplexOneHomeomorph 0)
  let e03 := TopJoin.congrHomeomorph e0 (Homeomorph.ulift : ULift.{0} (X 3) ≃ₜ X 3)
  let e04 := (pjCongr (X := X) hdl3).trans (simplexTwoHomeomorph 0 4 (by decide))
  have hep0 := hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)
  obtain ⟨eW⟩ := wedgeThree_homotopyEquivCongr (hep_north _)
    (TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton
      ((hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₃).of_homeomorph_singleton
        isClosed_singleton Homeomorph.ulift.symm))
    (Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (polyhedralJoinEmptySubcomplex (L.deletion {3}) X : Set (IndexedTopJoin X)))
      (x := y_dl) hy_dl)
    (hep_north _) (hep_inl _ hep0) (hep_inl _ hep0)
    e0.unreducedSuspensionCongr.toHomotopyEquiv e03.toHomotopyEquiv e04.toHomotopyEquiv
  exact ⟨(eSpl.trans eW).trans (wedgeThree_perm _ _ _).toHomotopyEquiv⟩

/-- Okura L750: `Z*(dl_K(1); X) ≃ₕ (X 0 * X 2 * X 3) ∨ (X 0 * X 4 * X 5) ∨ Σ(X 0)`. -/
theorem rem_4_6_dl_homotopyEquiv (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    Nonempty (↥(polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt
        (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 2)) (X 3))
        (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 4)) (X 5))
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0)))) := by
  let S023 := simplex ({0, 2, 3} : Finset (Fin 6))
  let S045 := simplex ({0, 4, 5} : Finset (Fin 6)); let S0 := simplex ({0} : Finset (Fin 6))
  let e1 := simplexThreeHomeomorph (X := X) 0 2 3 (by decide) (by decide) (by decide)
  let e2 := simplexThreeHomeomorph (X := X) 0 4 5 (by decide) (by decide) (by decide)
  let e0 := simplexOneHomeomorph (X := X) 0
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex S023 X) :=
    pathConnectedSpace_of_homeomorph e1.symm
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex S045 X) :=
    pathConnectedSpace_of_homeomorph e2.symm
  have hinf : S023 ⊓ S045 = S0 := SetLike.ext fun σ ↦ by
    simp only [S023, S045, S0, mem_inf, mem_simplex]; revert σ; decide
  obtain ⟨u₀, v₀, hu₀_hep, hv₀_hep, ⟨eGlue⟩⟩ := rem_4_6_step_gluing X S023 S045
    (splittingCounterexampleComplex.deletion {1}) splittingCounterexample_deletion_one.symm
    hinf (vM := 2) (vL := 4) (by simp [S023]) (by simp [S045])
    (by rw [show S023.link {2} = simplex {0, 3} from
          (simplex_link_singleton_erase (by simp)).trans (congrArg simplex (by decide))]
        exact simplex_mono (by decide)) closedStar_le
    (by rw [show S045.link {4} = simplex {0, 5} from
          (simplex_link_singleton_erase (by simp)).trans (congrArg simplex (by decide))]
        exact simplex_mono (by decide)) closedStar_le
    (ne_bot_of_mem (by simp [S0] : ({0} : Finset (Fin 6)) ∈ S0)) (x 2) (x 4)
  have hep0 := hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)
  obtain ⟨eW⟩ := wedgeThree_homotopyEquivCongr hu₀_hep hv₀_hep (hep_north _)
    (hep_inl _ (hep_inl _ hep0)) (hep_inl _ (hep_inl _ hep0)) (hep_north _)
    e1.toHomotopyEquiv e2.toHomotopyEquiv e0.unreducedSuspensionCongr.toHomotopyEquiv
  exact ⟨eGlue.trans eW⟩

private lemma rem_4_6_k00_homotopyEquiv (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    let K00 := (splittingCounterexampleComplex.deletion {2}).deletion {5}
    Nonempty (↥(polyhedralJoinEmptySubcomplex K00 X) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt
        (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 3)) (X 1))
        (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 1)) (X 4))
        (TauCeti.UnreducedSuspension.north :
          TauCeti.UnreducedSuspension (TopJoin (X 0) (X 1))))) := by
  intro K00
  have hK00 : K00 = simplex {0, 3, 1} ⊔ simplex {0, 1, 4} := splittingCounterexample_del2_del5
  have hlk3 : K00.link {3} = simplex {0, 1} := SetLike.ext fun σ ↦ by
    simp only [K00, hK00, mem_link_nonempty, Finset.disjoint_singleton_right, mem_sup,
      mem_simplex]; revert σ; decide
  have hdl3 : K00.deletion {3} = simplex {0, 1, 4} := SetLike.ext fun σ ↦ by
    simp only [K00, hK00, mem_deletion, mem_sup, mem_simplex, Finset.singleton_subset_iff]
    revert σ; decide
  have hcs4 : K00.closedStar {4} = simplex {0, 1, 4} := SetLike.ext fun σ ↦ by
    simp only [K00, hK00, mem_closedStar_nonempty, mem_sup, mem_simplex]; revert σ; decide
  obtain ⟨x₃, y_dl, hx₃, hy_dl, ⟨eSpl⟩⟩ := theorem_4_5_splitting K00 (v := 3) (w := 4)
    (by rw [mem_vertices, hK00]; simp) (by rw [mem_vertices, hK00]; simp)
    (ne_bot_of_mem (by rw [hlk3]; simp : ({0} : Finset (Fin 6)) ∈ K00.link {3}))
    (hdl3.trans hcs4.symm) X
  let e01 := (pjCongr (X := X) hlk3).trans (simplexTwoHomeomorph 0 1 (by decide))
  let _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  let e031 := (TopJoin.congrHomeomorph e01 (Homeomorph.ulift : ULift.{0} (X 3) ≃ₜ X 3)).trans
    topJoin_swapMidHomeomorph
  let e014 := (pjCongr (X := X) hdl3).trans
    (simplexThreeHomeomorph 0 1 4 (by decide) (by decide) (by decide))
  have hep0 := hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)
  obtain ⟨eW⟩ := wedgeThree_homotopyEquivCongr (hep_north _)
    (TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton
      ((hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₃).of_homeomorph_singleton
        isClosed_singleton Homeomorph.ulift.symm))
    (Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (polyhedralJoinEmptySubcomplex (K00.deletion {3}) X : Set (IndexedTopJoin X)))
      (x := y_dl) hy_dl)
    (hep_north _) (hep_inl _ (hep_inl _ hep0)) (hep_inl _ (hep_inl _ hep0))
    e01.unreducedSuspensionCongr.toHomotopyEquiv e031.toHomotopyEquiv e014.toHomotopyEquiv
  exact ⟨(eSpl.trans eW).trans (wedgeThree_perm _ _ _).toHomotopyEquiv⟩

/-- Okura L748-749: `Z*(K; X)` splits as the 7-summand wedge `rem46TotalFamily X`. -/
theorem rem_4_6_total_homotopyEquiv (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    Nonempty (↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X) ≃ₕ
      TauCeti.WedgeSum (rem46TotalPt x)) := by
  let K := splittingCounterexampleComplex; let K0 := K.deletion {2}; let K00 := K0.deletion {5}
  let S045 := simplex ({0, 4, 5} : Finset (Fin 6))
  let S023 := simplex ({0, 2, 3} : Finset (Fin 6))
  let S04 := simplex ({0, 4} : Finset (Fin 6)); let S03 := simplex ({0, 3} : Finset (Fin 6))
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex K00 X) := pathConnected_closedStar
    (v := 0)
    (by dsimp only [K00, K0, K]; rw [mem_vertices, splittingCounterexample_del2_del5]; simp)
    (SetLike.ext fun σ ↦ by simp only [K00, K0, K, mem_closedStar_nonempty,
      splittingCounterexample_del2_del5, mem_sup, mem_simplex]; revert σ; decide)
    (ne_bot_of_mem (show ({1} : Finset (Fin 6)) ∈ K00.link {0} by
      rw [mem_link_nonempty]; simp only [K00, K0, K, Finset.disjoint_singleton_right,
        splittingCounterexample_del2_del5, mem_sup, mem_simplex]; decide))
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex K0 X) := pathConnected_closedStar
    (v := 0) (by dsimp only [K0, K]; rw [mem_vertices, splittingCounterexample_del2]; simp)
    (SetLike.ext fun σ ↦ by simp only [K0, K, mem_closedStar_nonempty,
      splittingCounterexample_del2, mem_sup, mem_simplex]; revert σ; decide)
    (ne_bot_of_mem (show ({1} : Finset (Fin 6)) ∈ K0.link {0} by
      rw [mem_link_nonempty]; simp only [K0, K, splittingCounterexample_del2, mem_sup,
        mem_simplex, Finset.disjoint_singleton_right]; decide))
  let e045 := simplexThreeHomeomorph (X := X) 0 4 5 (by decide) (by decide) (by decide)
  let e023 := simplexThreeHomeomorph (X := X) 0 2 3 (by decide) (by decide) (by decide)
  let e04 := simplexTwoHomeomorph (X := X) 0 4 (by decide)
  let e03 := simplexTwoHomeomorph (X := X) 0 3 (by decide)
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex S045 X) :=
    pathConnectedSpace_of_homeomorph e045.symm
  have _ : PathConnectedSpace ↥(polyhedralJoinEmptySubcomplex S023 X) :=
    pathConnectedSpace_of_homeomorph e023.symm
  obtain ⟨u₅, v₅, hu₅_hep, hv₅_hep, ⟨eK0⟩⟩ := rem_4_6_step_gluing X S045 K00 K0 (I := S04)
    (SetLike.ext fun σ ↦ by simp only [S045, K00, K0, K, mem_sup, splittingCounterexample_del2,
      splittingCounterexample_del2_del5, mem_simplex]; tauto)
    (SetLike.ext fun σ ↦ by simp only [S045, K00, K0, K, S04, mem_inf,
      splittingCounterexample_del2_del5, mem_sup, mem_simplex]; revert σ; decide)
    (vM := 5) (vL := 1) (by simp [S045])
    (by dsimp only [K00, K0, K]; rw [mem_vertices, splittingCounterexample_del2_del5]; simp)
    (by rw [show S045.link {5} = simplex {0, 4} from (simplex_link_singleton_erase
      (by simp)).trans (congrArg simplex (by decide))]) closedStar_le
    (fun σ hσ ↦ by change σ ∈ S04 at hσ; change σ ∈ K00.link {1}; simp only [S04, K00, K0, K,
      mem_link_nonempty, splittingCounterexample_del2_del5, mem_sup, mem_simplex,
      Finset.disjoint_singleton_right] at hσ ⊢; revert σ hσ; decide) closedStar_le
    (ne_bot_of_mem (by simp [S04] : ({0} : Finset (Fin 6)) ∈ S04)) (x 5) (x 1)
  obtain ⟨u₂, v₂, hu₂_hep, hv₂_hep, ⟨eK⟩⟩ := rem_4_6_step_gluing X S023 K0 K (I := S03)
    (SetLike.ext fun σ ↦ by simp only [S023, K0, K, mem_sup, splittingCounterexample_del2,
      mem_splittingCounterexampleComplex, mem_simplex]; tauto)
    (SetLike.ext fun σ ↦ by simp only [S023, K0, K, S03, mem_inf, splittingCounterexample_del2,
      mem_sup, mem_simplex]; revert σ; decide)
    (vM := 2) (vL := 1) (by simp [S023])
    (by dsimp only [K0, K]; rw [mem_vertices, splittingCounterexample_del2]; simp)
    (by rw [show S023.link {2} = simplex {0, 3} from (simplex_link_singleton_erase
      (by simp)).trans (congrArg simplex (by decide))]) closedStar_le
    (fun σ hσ ↦ by change σ ∈ S03 at hσ; change σ ∈ K0.link {1}; simp only [S03, K0, K,
      mem_link_nonempty, splittingCounterexample_del2, mem_sup, mem_simplex,
      Finset.disjoint_singleton_right] at hσ ⊢; revert σ hσ; decide) closedStar_le
    (ne_bot_of_mem (by simp [S03] : ({0} : Finset (Fin 6)) ∈ S03)) (x 2) (x 1)
  obtain ⟨eK00⟩ := rem_4_6_k00_homotopyEquiv X hx
  let idx5 : Fin 5 → Fin 7 | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6
  let n0 : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1
  let he5 : (Σ a : Fin 3, Fin (n0 a)) ≃ Fin 5 :=
    { toFun | ⟨⟨0, _⟩, _⟩ => 0 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1 | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
            | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => 3 | ⟨⟨2, _⟩, _⟩ => 4
      invFun | ⟨0, _⟩ => ⟨0, 0⟩ | ⟨1, _⟩ => ⟨1, 0⟩ | ⟨2, _⟩ => ⟨1, 1⟩
             | ⟨3, _⟩ => ⟨1, 2⟩ | ⟨4, _⟩ => ⟨2, 0⟩
      left_inv := fun ⟨a, i⟩ ↦ by rcases a with ⟨_ | _ | _ | _, _⟩ <;> [fin_cases i;
        fin_cases i; fin_cases i; omega] <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let _ : ∀ i : Fin 5, T2Space (rem46TotalFamily X (idx5 i)) := fun i ↦ rem46TotalFamily_t2 _
  let _ : ∀ i : Fin 5, PathConnectedSpace (rem46TotalFamily X (idx5 i)) :=
    fun i ↦ rem46TotalFamily_pc _
  obtain ⟨eK0_sig⟩ := wedgeThree_pullback hu₅_hep hv₅_hep (hep_north _) he5
    (fun i ↦ rem46TotalPt_hep hx (idx5 i))
    (e045.toHomotopyEquiv.trans
      (wedgeUniqueSymm fun i : Fin 1 ↦ rem46TotalPt x (idx5 (he5 ⟨0, i⟩))))
    (eK00.trans (wedgeThree_ofFin3_refl fun i : Fin 3 ↦
      rem46TotalPt x (idx5 (he5 ⟨1, i⟩))).toHomotopyEquiv)
    (e04.unreducedSuspensionCongr.toHomotopyEquiv.trans
      (wedgeUniqueSymm fun i : Fin 1 ↦ rem46TotalPt x (idx5 (he5 ⟨2, i⟩))))
  let nK : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 1
  let he7 : (Σ a : Fin 3, Fin (nK a)) ≃ Fin 7 :=
    { toFun | ⟨⟨0, _⟩, _⟩ => 0 | ⟨⟨1, _⟩, i⟩ => idx5 i | ⟨⟨2, _⟩, _⟩ => 4
      invFun | ⟨0, _⟩ => ⟨0, 0⟩ | ⟨1, _⟩ => ⟨1, 1⟩ | ⟨2, _⟩ => ⟨1, 2⟩ | ⟨3, _⟩ => ⟨1, 0⟩
             | ⟨4, _⟩ => ⟨2, 0⟩ | ⟨5, _⟩ => ⟨1, 3⟩ | ⟨6, _⟩ => ⟨1, 4⟩
      left_inv := fun ⟨a, i⟩ ↦ by rcases a with ⟨_ | _ | _ | _, _⟩ <;> [fin_cases i;
        fin_cases i; fin_cases i; omega] <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let _ : ∀ j : Fin 7, T2Space (rem46TotalFamily X j) := rem46TotalFamily_t2
  let _ : ∀ j : Fin 7, PathConnectedSpace (rem46TotalFamily X j) := rem46TotalFamily_pc
  obtain ⟨eK_sig⟩ := wedgeThree_pullback hu₂_hep hv₂_hep (hep_north _) he7
    (fun j ↦ rem46TotalPt_hep hx j)
    (e023.toHomotopyEquiv.trans
      (wedgeUniqueSymm fun i : Fin 1 ↦ rem46TotalPt x (he7 ⟨0, i⟩)))
    (eK0.trans eK0_sig) (e03.unreducedSuspensionCongr.toHomotopyEquiv.trans
      (wedgeUniqueSymm fun i : Fin 1 ↦ rem46TotalPt x (he7 ⟨2, i⟩)))
  exact ⟨eK.trans eK_sig⟩

private abbrev rem46NineFamily (X : Fin 6 → Type u) : Fin 7 ⊕ Fin 2 → Type u
  | Sum.inl j => rem46TotalFamily X j
  | Sum.inr ⟨0, _⟩ => TauCeti.UnreducedSuspension (X 0)
  | Sum.inr ⟨1, _⟩ => TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))

@[instance_reducible]
private instance instTopologicalSpaceRem46NineFamily (X : Fin 6 → Type u)
    [∀ i, TopologicalSpace (X i)] : ∀ p, TopologicalSpace (rem46NineFamily X p)
  | Sum.inl j => instTopologicalSpaceRem46TotalFamily X j
  | Sum.inr ⟨0, _⟩ => inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension (X 0)))
  | Sum.inr ⟨1, _⟩ => inferInstanceAs
      (TopologicalSpace (TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))))

private def rem46NinePt {X : Fin 6 → Type u} (x : ∀ i, X i) : ∀ p, rem46NineFamily X p
  | Sum.inl j => rem46TotalPt x j
  | Sum.inr ⟨0, _⟩ | Sum.inr ⟨1, _⟩ => TauCeti.UnreducedSuspension.north

private lemma rem46Nine_t2 {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] : ∀ p, T2Space (rem46NineFamily X p)
  | Sum.inl j => rem46TotalFamily_t2 j
  | Sum.inr ⟨0, _⟩ | Sum.inr ⟨1, _⟩ => TauCeti.UnreducedSuspension.instT2Space

private lemma rem46Nine_pc {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, Nonempty (X i)] : ∀ p, PathConnectedSpace (rem46NineFamily X p)
  | Sum.inl j => rem46TotalFamily_pc j
  | Sum.inr ⟨0, _⟩ | Sum.inr ⟨1, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace

private lemma rem46Nine_hep {X : Fin 6 → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, CWComplex (univ : Set (X i))]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1) :
    ∀ p, TauCeti.HasHomotopyExtensionProperty ({rem46NinePt x p} : Set (rem46NineFamily X p))
  | Sum.inl j => rem46TotalPt_hep hx j
  | Sum.inr ⟨0, _⟩ | Sum.inr ⟨1, _⟩ => hep_north _

/-- Okura L755-763: Theorem 4.5 RHS splits as `Z*(K; X) ∨ Σ(X 0) ∨ Σ²(X 0)`. -/
theorem rem_4_6_rhs_homotopyEquiv (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1)
    {y_dl : ↥(polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X)}
    (hy_dl : (y_dl : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X :
        Set (IndexedTopJoin X)) 1)
    {k₀ : ↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X)}
    (hk₀ : (k₀ : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X :
        Set (IndexedTopJoin X)) 1) :
    let K := splittingCounterexampleComplex
    let Klk := polyhedralJoinEmptySubcomplex (K.link {1}) X
    Nonempty (TauCeti.WedgeSum (wedgeThreePt
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension ↥Klk)
      (TopJoin.inr (x 1) : TopJoin ↥Klk (X 1)) y_dl) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt k₀
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0))
        (TauCeti.UnreducedSuspension.north :
          TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))))) := by
  intro K Klk
  let Kdl := polyhedralJoinEmptySubcomplex (K.deletion {1}) X
  let Kall := polyhedralJoinEmptySubcomplex K X
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  let _ : CWComplex (univ : Set (ULift.{u} Bool)) :=
    CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  have _ : RelCWComplex.Finite (univ : Set (ULift.{u} Bool)) := discrete_finite_cw
  obtain ⟨ub, hub⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (univ : Set (ULift.{u} Bool))) ⟨ULift.up true, mem_univ _⟩
  let A := TopJoin (X 0) (X 3); let a₀ : A := TopJoin.inl (x 0)
  let B := TopJoin (X 0) (X 4); let b₀ : B := TopJoin.inl (x 0)
  let C := TopJoin (X 0) (ULift.{u} Bool); let c₀ : C := TopJoin.inr ub
  have ha₀ : a₀ ∈ skeletonLT (univ : Set A) 1 := topJoin_inl_mem_skeletonLT_one (hx 0)
  have hb₀ : b₀ ∈ skeletonLT (univ : Set B) 1 := topJoin_inl_mem_skeletonLT_one (hx 0)
  have hc₀ : c₀ ∈ skeletonLT (univ : Set C) 1 := topJoin_inr_mem_skeletonLT_one hub
  have hep0 := hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)
  have hhepA := hasHomotopyExtensionProperty_of_mem_skeletonLT_one ha₀
  have hhepB := hasHomotopyExtensionProperty_of_mem_skeletonLT_one hb₀
  have hhepC := hasHomotopyExtensionProperty_of_mem_skeletonLT_one hc₀
  let Fbc := TauCeti.WedgeSum.pairFamily B C
  let _ : ∀ b, T2Space (Fbc b) := Bool.rec inferInstance inferInstance
  let _ : ∀ b, CWComplex (univ : Set (Fbc b)) := Bool.rec inferInstance inferInstance
  have _ : ∀ b, RelCWComplex.Finite (univ : Set (Fbc b)) := Bool.rec inferInstance inferInstance
  let ptbc := TauCeti.WedgeSum.pairPt b₀ c₀; let bc₀ := TauCeti.WedgeSum.base ptbc
  let Wbc := TopWedge b₀ c₀
  let hptbc : ∀ b, ptbc b ∈ skeletonLT (univ : Set (Fbc b)) 1 := Bool.rec hb₀ hc₀
  let _ : CWComplex (univ : Set Wbc) := TauCeti.WedgeSum.cwComplexUniv ptbc hptbc
  have _ : RelCWComplex.Finite (univ : Set Wbc) :=
    TauCeti.WedgeSum.finite_cwComplexUniv ptbc hptbc
  have hbc₀ : bc₀ ∈ skeletonLT (univ : Set Wbc) 1 :=
    TauCeti.WedgeSum.base_mem_skeletonLT_one ptbc hptbc
  let hepW {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] [T2Space U] [T2Space V]
      {u₀ : U} {v₀ : V} (hu : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set U))
      (hv : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set V)) :=
    topWedge_hasHomotopyExtensionProperty_base isClosed_singleton isClosed_singleton hu hv
  have hhepWbc : TauCeti.HasHomotopyExtensionProperty ({bc₀} : Set Wbc) := hepW hhepB hhepC
  let Faw := TauCeti.WedgeSum.pairFamily A Wbc
  let _ : ∀ b, T2Space (Faw b) := Bool.rec inferInstance TauCeti.WedgeSum.instT2Space
  let _ : ∀ b, CWComplex (univ : Set (Faw b)) := Bool.rec inferInstance inferInstance
  have _ : ∀ b, RelCWComplex.Finite (univ : Set (Faw b)) := Bool.rec inferInstance inferInstance
  let Fsus := TauCeti.WedgeSum.pairFamily
    (TauCeti.UnreducedSuspension B) (TauCeti.UnreducedSuspension C)
  let _ : ∀ b, T2Space (Fsus b) := Bool.rec inferInstance inferInstance
  let _ : ∀ b, PathConnectedSpace (Fsus b) := Bool.rec inferInstance inferInstance
  let Fjn := TauCeti.WedgeSum.pairFamily (TopJoin B (X 1)) (TopJoin C (X 1))
  let _ : ∀ b, T2Space (Fjn b) := Bool.rec inferInstance inferInstance
  let _ : ∀ b, PathConnectedSpace (Fjn b) := Bool.rec inferInstance inferInstance
  let ptlk := TauCeti.WedgeSum.pairPt a₀ bc₀; let Wlk := TopWedge a₀ bc₀
  let hptlk : ∀ b, ptlk b ∈ skeletonLT (univ : Set (Faw b)) 1 := Bool.rec ha₀ hbc₀
  let _ : CWComplex (univ : Set Wlk) := TauCeti.WedgeSum.cwComplexUniv ptlk hptlk
  have _ : RelCWComplex.Finite (univ : Set Wlk) :=
    TauCeti.WedgeSum.finite_cwComplexUniv ptlk hptlk
  let _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  obtain ⟨eLk⟩ := rem_4_6_lk_homotopyEquiv X hx
  obtain ⟨eLk3⟩ := wedgeThree_homotopyEquivCongr hhepA hhepB (hep_north (X 0)) hhepA hhepB hhepC
    (.refl A) (.refl B) TopJoin.homeomorphUnreducedSuspension.symm.toHomotopyEquiv
  let eKlkWlk : ↥Klk ≃ₕ Wlk :=
    (eLk.trans eLk3).trans (wedgeThreeToNested a₀ b₀ c₀).toHomotopyEquiv
  obtain ⟨eSusp1⟩ := prop_2_4_wedge_suspension ha₀ hbc₀
  obtain ⟨eSusp2⟩ := prop_2_4_wedge_suspension hb₀ hc₀
  obtain ⟨eSuspNest⟩ := wedgeTwo_homotopyEquivCongr (hep_north A) (hep_north Wbc) (hep_north A)
    (hepW (hep_north B) (hep_north C)) (.refl _) eSusp2
  obtain ⟨eSusp3⟩ := wedgeThree_homotopyEquivCongr (hep_north A) (hep_north B) (hep_north C)
    (hep_north A) (hep_north B) (hep_north (TauCeti.UnreducedSuspension (X 0)))
    (.refl _) (.refl _)
    TopJoin.homeomorphUnreducedSuspension.unreducedSuspensionCongr.toHomotopyEquiv
  let ePiece0 := (((eKlkWlk.unreducedSuspensionCongr.trans eSusp1).trans eSuspNest).trans
    (wedgeThreeToNested _ _ _).symm.toHomotopyEquiv).trans eSusp3
  obtain ⟨eJoin1⟩ := prop_2_4_wedge_join (Z := X 1) ha₀ hbc₀
  obtain ⟨eJoin2⟩ := prop_2_4_wedge_join (Z := X 1) hb₀ hc₀
  obtain ⟨eJoinNest⟩ := wedgeTwo_homotopyEquivCongr (hep_inl (X 1) hhepA) (hep_inl (X 1) hhepWbc)
    (hep_inl (X 1) hhepA) (hepW (hep_inl (X 1) hhepB) (hep_inl (X 1) hhepC)) (.refl _) eJoin2
  let eC1 : TopJoin C (X 1) ≃ₜ TauCeti.UnreducedSuspension (TopJoin (X 0) (X 1)) :=
    (TopJoin.congrHomeomorph TopJoin.homeomorphUnreducedSuspension (.refl (X 1))).trans
      (TopJoin.iterSuspensionJoinLeftHomeomorph (X := X 0) (Y := X 1) 1).symm
  obtain ⟨eJoin3⟩ := wedgeThree_homotopyEquivCongr (hep_inl (X 1) hhepA) (hep_inl (X 1) hhepB)
    (hep_inl (X 1) hhepC) (hep_inl (X 1) hhepA) (hep_inl (X 4) (hep_inl (X 1) hep0))
    (hep_north _) (.refl _) topJoin_swapMidHomeomorph.toHomotopyEquiv eC1.toHomotopyEquiv
  let ePiece1 := (((TopJoin.homotopyEquivCongr eKlkWlk (.refl (X 1))).trans eJoin1).trans
    eJoinNest).trans ((wedgeThreeToNested _ _ _).symm.toHomotopyEquiv.trans eJoin3)
  obtain ⟨ePiece2⟩ := rem_4_6_dl_homotopyEquiv X hx
  obtain ⟨eTotal⟩ := rem_4_6_total_homotopyEquiv X hx
  let _ : ∀ p, T2Space (rem46NineFamily X p) := rem46Nine_t2
  let _ : ∀ p, PathConnectedSpace (rem46NineFamily X p) := rem46Nine_pc
  let heL : (Σ a : Fin 3, Fin ((fun _ ↦ 3) a)) ≃ Fin 7 ⊕ Fin 2 :=
    { toFun | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Sum.inl 4 | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => Sum.inl 6
            | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => Sum.inr 1 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Sum.inl 1
            | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Sum.inl 2 | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => Sum.inl 5
            | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => Sum.inl 0 | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => Sum.inl 3
            | ⟨⟨2, _⟩, ⟨2, _⟩⟩ => Sum.inr 0
      invFun | Sum.inl ⟨0, _⟩ => ⟨2, 0⟩ | Sum.inl ⟨1, _⟩ => ⟨1, 0⟩ | Sum.inl ⟨2, _⟩ => ⟨1, 1⟩
             | Sum.inl ⟨3, _⟩ => ⟨2, 1⟩ | Sum.inl ⟨4, _⟩ => ⟨0, 0⟩ | Sum.inl ⟨5, _⟩ => ⟨1, 2⟩
             | Sum.inl ⟨6, _⟩ => ⟨0, 1⟩ | Sum.inr ⟨0, _⟩ => ⟨2, 2⟩ | Sum.inr ⟨1, _⟩ => ⟨0, 2⟩
      left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun p ↦ by rcases p with j | k <;> [fin_cases j; fin_cases k] <;> rfl }
  let fL (a : Fin 3) :=
    (wedgeThree_ofFin3_refl fun i : Fin 3 ↦ rem46NinePt x (heL ⟨a, i⟩)).toHomotopyEquiv
  obtain ⟨eLHS⟩ := wedgeThree_pullback (hep_north ↥Klk)
    (TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton
      (hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 1)))
    (Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (Kdl : Set (IndexedTopJoin X))) (x := y_dl) hy_dl) heL (rem46Nine_hep hx)
    (ePiece0.trans (fL 0)) (ePiece1.trans (fL 1)) (ePiece2.trans (fL 2))
  let nR : Fin 3 → ℕ | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  let heR : (Σ a : Fin 3, Fin (nR a)) ≃ Fin 7 ⊕ Fin 2 :=
    { toFun | ⟨⟨0, _⟩, j⟩ => Sum.inl j | ⟨⟨1, _⟩, _⟩ => Sum.inr 0 | ⟨⟨2, _⟩, _⟩ => Sum.inr 1
      invFun | Sum.inl j => ⟨0, j⟩ | Sum.inr ⟨0, _⟩ => ⟨1, 0⟩ | Sum.inr ⟨1, _⟩ => ⟨2, 0⟩
      left_inv := fun ⟨a, i⟩ ↦ by rcases a with ⟨_ | _ | _ | _, _⟩ <;> [fin_cases i;
        fin_cases i; fin_cases i; omega] <;> rfl
      right_inv := fun p ↦ by rcases p with j | k <;> [rfl; (fin_cases k <;> rfl)] }
  obtain ⟨eRHS⟩ := wedgeThree_pullback
    (Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (Kall : Set (IndexedTopJoin X))) (x := k₀) hk₀)
    (hep_north (X 0)) (hep_north (TauCeti.UnreducedSuspension (X 0)))
    heR (rem46Nine_hep hx) eTotal
    (wedgeUniqueSymm (fun i : Fin 1 ↦ rem46NinePt x (heR ⟨1, i⟩)))
    (wedgeUniqueSymm (fun i : Fin 1 ↦ rem46NinePt x (heR ⟨2, i⟩)))
  exact ⟨eLHS.trans eRHS.symm⟩

/-- Theorem 4.5-signature (`ULift.{0} (X 1)`) form of `rem_4_6_rhs_homotopyEquiv`. -/
theorem rem_4_6_rhs_homotopyEquiv_ulift (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1)
    {y_dl : ↥(polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X)}
    (hy_dl : (y_dl : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X :
        Set (IndexedTopJoin X)) 1)
    {k₀ : ↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X)}
    (hk₀ : (k₀ : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X :
        Set (IndexedTopJoin X)) 1) :
    let K := splittingCounterexampleComplex
    let Klk := polyhedralJoinEmptySubcomplex (K.link {1}) X
    Nonempty (TauCeti.WedgeSum (wedgeThreePt
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension ↥Klk)
      (TopJoin.inr (ULift.up.{0} (x 1)) : TopJoin ↥Klk (ULift.{0} (X 1))) y_dl) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt k₀
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0))
        (TauCeti.UnreducedSuspension.north :
          TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))))) := by
  intro K Klk
  obtain ⟨e⟩ := rem_4_6_rhs_homotopyEquiv X hx hy_dl hk₀
  let eUL : TopJoin ↥Klk (ULift.{0} (X 1)) ≃ₜ TopJoin ↥Klk (X 1) :=
    TopJoin.congrHomeomorph (.refl _) Homeomorph.ulift
  exact ⟨(wedgeThree_ofFin3 (.refl _) eUL (.refl _) rfl
    (by dsimp only [eUL]; rw [TopJoin.congrHomeomorph_inr]; rfl) rfl :
    TauCeti.WedgeSum (wedgeThreePt _ (TopJoin.inr (ULift.up.{0} (x 1))) y_dl) ≃ₜ
      TauCeti.WedgeSum (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension ↥Klk)
        (TopJoin.inr (x 1) : TopJoin ↥Klk (X 1)) y_dl)).toHomotopyEquiv.trans e⟩

/-- Remark 4.6 decomposition bundle (`main.tex` L748-763). -/
theorem rem_4_6_decomposition (X : Fin 6 → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    {x : ∀ i, X i} (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1)
    {y_dl : ↥(polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X)}
    (hy_dl : (y_dl : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1}) X :
        Set (IndexedTopJoin X)) 1)
    {k₀ : ↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X)}
    (hk₀ : (k₀ : IndexedTopJoin X) ∈
      skeletonLT (polyhedralJoinEmptySubcomplex splittingCounterexampleComplex X :
        Set (IndexedTopJoin X)) 1) :
    let K := splittingCounterexampleComplex
    let Klk := polyhedralJoinEmptySubcomplex (K.link {1}) X
    Nonempty (↥Klk ≃ₕ TauCeti.WedgeSum (wedgeThreePt
        (TopJoin.inl (x 0) : TopJoin (X 0) (X 3))
        (TopJoin.inl (x 0) : TopJoin (X 0) (X 4))
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0)))) ∧
      Nonempty (↥(polyhedralJoinEmptySubcomplex (K.deletion {1}) X) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt
          (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 2)) (X 3))
          (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 4)) (X 5))
          (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0)))) ∧
      Nonempty (↥(polyhedralJoinEmptySubcomplex K X) ≃ₕ TauCeti.WedgeSum (rem46TotalPt x)) ∧
      Nonempty (TauCeti.WedgeSum (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension ↥Klk)
        (TopJoin.inr (x 1) : TopJoin ↥Klk (X 1)) y_dl) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt k₀
          (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0))
          (TauCeti.UnreducedSuspension.north :
            TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))))) :=
  ⟨rem_4_6_lk_homotopyEquiv X hx, rem_4_6_dl_homotopyEquiv X hx,
    rem_4_6_total_homotopyEquiv X hx, rem_4_6_rhs_homotopyEquiv X hx hy_dl hk₀⟩

end Decompositions

/-! ### 4. Remark 4.6 Counterexample (`X_0 = Bool`, `X_i = PUnit`) and Non-Vacuity -/

section Counterexample

/-- The finite CW family `X_0 = Bool`, `X_i = PUnit` (`i ≠ 0`) instantiating Remark 4.6. -/
@[expose] def rem46CounterexampleX : Fin 6 → Type
  | ⟨0, _⟩ => Bool | ⟨_ + 1, _⟩ => PUnit

/-- Topological space instances on `rem46CounterexampleX`. -/
@[instance_reducible]
scoped instance instTopologicalSpaceRem46CounterexampleX :
    ∀ i, TopologicalSpace (rem46CounterexampleX i)
  | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace Bool)
  | ⟨_ + 1, _⟩ => inferInstanceAs (TopologicalSpace PUnit)

scoped instance instDiscreteRem46CounterexampleX : ∀ i, DiscreteTopology (rem46CounterexampleX i)
  | ⟨0, _⟩ => inferInstanceAs (DiscreteTopology Bool)
  | ⟨_ + 1, _⟩ => inferInstanceAs (DiscreteTopology PUnit)

scoped instance instT2Rem46CounterexampleX : ∀ i, T2Space (rem46CounterexampleX i)
  | ⟨0, _⟩ => inferInstanceAs (T2Space Bool) | ⟨_ + 1, _⟩ => inferInstanceAs (T2Space PUnit)

scoped instance instFiniteRem46CounterexampleX : ∀ i, Finite (rem46CounterexampleX i)
  | ⟨0, _⟩ => inferInstanceAs (Finite Bool) | ⟨_ + 1, _⟩ => inferInstanceAs (Finite PUnit)

scoped instance instNonemptyRem46CounterexampleX : ∀ i, Nonempty (rem46CounterexampleX i)
  | ⟨0, _⟩ => ⟨true⟩ | ⟨_ + 1, _⟩ => ⟨PUnit.unit⟩

/-- Discrete CW complex structure on `rem46CounterexampleX i`. -/
@[instance_reducible] scoped instance instCWRem46CounterexampleX (i : Fin 6) :
    CWComplex (univ : Set (rem46CounterexampleX i)) :=
  CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ

scoped instance instFiniteCWRem46CounterexampleX (i : Fin 6) :
    RelCWComplex.Finite (univ : Set (rem46CounterexampleX i)) := discrete_finite_cw

private lemma exists_zeroCell_rem46 : ∃ x : ∀ i, rem46CounterexampleX i,
    ∀ i, x i ∈ skeletonLT (univ : Set (rem46CounterexampleX i)) 1 := by
  have hx (i : Fin 6) : ∃ xi : rem46CounterexampleX i,
      xi ∈ skeletonLT (univ : Set (rem46CounterexampleX i)) 1 :=
    Topology.RelCWComplex.exists_mem_skeletonLT_one
      (C := (univ : Set (rem46CounterexampleX i))) ⟨Classical.arbitrary _, mem_univ _⟩
  exact ⟨fun i ↦ (hx i).choose, fun i ↦ (hx i).choose_spec⟩

/-- `Z*(K; rem46CounterexampleX)` is contractible (and hence simply connected). -/
theorem rem46Counterexample_contractible :
    ContractibleSpace
      ↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex rem46CounterexampleX) := by
  obtain ⟨x, hx⟩ := exists_zeroCell_rem46
  obtain ⟨eTotal⟩ := rem_4_6_total_homotopyEquiv rem46CounterexampleX hx
  have hcontr : ∀ j : Fin 7, ContractibleSpace (rem46TotalFamily rem46CounterexampleX j) := by
    intro j
    have h0 : ContractibleSpace (TopJoin Bool PUnit) := TopJoin.contractibleSpace_punit_right Bool
    fin_cases j <;> dsimp only [rem46TotalFamily, rem46CounterexampleX] <;>
      first | exact TopJoin.contractibleSpace_punit_right _
            | exact @TauCeti.UnreducedSuspension.contractibleSpace_of_contractible _ _ h0
  obtain ⟨eEmpty⟩ := TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible (rem46TotalPt x) ∅
    fun j _ ↦ ⟨hcontr j, rem46TotalPt_hep hx j⟩
  let _ : IsEmpty ({j : Fin 7 // j ∈ (∅ : Set (Fin 7))}) := ⟨fun ⟨_, h⟩ ↦ h⟩
  exact ((eTotal.trans eEmpty).trans
    (TauCeti.WedgeSum.isEmptyHomeomorphPUnit _).toHomotopyEquiv).contractibleSpace

private lemma not_homotopyEquiv_of_simplyConnected_retract {A W D : Type*}
    [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace D]
    [SimplyConnectedSpace A] (i : C(D, W)) (r : C(W, D))
    (hri : r.comp i = ContinuousMap.id D) (e : D ≃ₕ TauCeti.UnreducedSuspension Bool) :
    IsEmpty (A ≃ₕ W) := ⟨fun hAW ↦ by
  have _ : SimplyConnectedSpace W := hAW.simplyConnectedSpace_iff.1 inferInstance
  let d₀ : D := e.invFun TauCeti.UnreducedSuspension.north
  have hrid : r (i d₀) = d₀ := congrArg (fun f ↦ f d₀) hri
  have hsubD : Subsingleton (FundamentalGroup D d₀) := ⟨fun p q ↦ by
    have hmap (z : FundamentalGroup D d₀) :
        FundamentalGroup.mapOfEq r hrid (FundamentalGroup.mapOfEq i rfl z) = z :=
      FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i rfl hrid hri z
    rw [← hmap p, ← hmap q, Subsingleton.elim (α := FundamentalGroup W (i d₀))
      (FundamentalGroup.mapOfEq i rfl p) (FundamentalGroup.mapOfEq i rfl q)]⟩
  let eC : D ≃ₕ Circle := e.trans TauCeti.UnreducedSuspension.homeomorphCircleBool.toHomotopyEquiv
  exact not_subsingleton_iff_nontrivial.2 (Circle.nontrivial_fundamentalGroup _)
    (eC.fundamentalGroupMulEquiv d₀).symm.toEquiv.subsingleton⟩

/-- **Remark 4.6 Counterexample:** for `X_0 = Bool`, `X_i = PUnit` (`i ≠ 0`), `Z*(K; X)` is
contractible, whereas the Theorem 4.5 splitting target (arbitrary basepoints, with/without
`ULift`) and `Z*(K; X) ∨ Σ(X_0) ∨ Σ²(X_0)` retract onto `Σ Bool ≃ₜ Circle` with nontrivial
fundamental group, so no homotopy equivalence exists. -/
theorem rem_4_6_counterexample :
    let K := splittingCounterexampleComplex
    let X := rem46CounterexampleX
    let Klk := polyhedralJoinEmptySubcomplex (K.link {1}) X
    let Kdl := polyhedralJoinEmptySubcomplex (K.deletion {1}) X
    let Kall := polyhedralJoinEmptySubcomplex K X
    ContractibleSpace ↥Kall ∧ SimplyConnectedSpace ↥Kall ∧
      (∀ (s₀ : TauCeti.UnreducedSuspension ↥Klk) (a₁ : TopJoin ↥Klk (X 1)) (y_dl : ↥Kdl),
        IsEmpty (↥Kall ≃ₕ TauCeti.WedgeSum (wedgeThreePt s₀ a₁ y_dl))) ∧
      (∀ (s₀ : TauCeti.UnreducedSuspension ↥Klk)
          (a₁ : TopJoin ↥Klk (ULift.{0} (X 1))) (y_dl : ↥Kdl),
        IsEmpty (↥Kall ≃ₕ TauCeti.WedgeSum (wedgeThreePt s₀ a₁ y_dl))) ∧
      (∀ (k₀ : ↥Kall) (s₁ : TauCeti.UnreducedSuspension (X 0))
          (s₂ : TauCeti.UnreducedSuspension (TauCeti.UnreducedSuspension (X 0))),
        IsEmpty (↥Kall ≃ₕ TauCeti.WedgeSum (wedgeThreePt k₀ s₁ s₂))) := by
  intro K X Klk Kdl Kall
  have _ : ContractibleSpace ↥Kall := rem46Counterexample_contractible
  obtain ⟨x, hx⟩ := exists_zeroCell_rem46; obtain ⟨eDl⟩ := rem_4_6_dl_homotopyEquiv X hx
  have hep0 := hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx 0)
  let ptDl := wedgeThreePt
    (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 2)) (X 3))
    (TopJoin.inl (TopJoin.inl (x 0)) : TopJoin (TopJoin (X 0) (X 4)) (X 5))
    (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (X 0))
  have hptHep : ∀ j : Fin 3, TauCeti.HasHomotopyExtensionProperty ({ptDl j} : Set _)
    | ⟨0, _⟩ | ⟨1, _⟩ => hep_inl _ (hep_inl _ hep0) | ⟨2, _⟩ => hep_north _
  obtain ⟨eSub⟩ := TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible ptDl {2} fun j hj ↦ by
    fin_cases j <;>
      [exact ⟨TopJoin.contractibleSpace_punit_right _, hptHep 0⟩;
       exact ⟨TopJoin.contractibleSpace_punit_right _, hptHep 1⟩; exact False.elim (hj rfl)]
  let eFin1 : Fin 1 ≃ ({j : Fin 3 // j ∈ ({2} : Set (Fin 3))}) :=
    { toFun := fun _ ↦ ⟨2, rfl⟩, invFun := fun _ ↦ 0, left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj ⊢ }
  let eCast : TauCeti.WedgeSum (fun i : Fin 1 ↦ ptDl (eFin1 i).1) ≃ₜ
      nCopyWedge 1 (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Bool) :=
    TauCeti.WedgeSum.congrHomeomorph (fun _ ↦ .refl _) (fun _ ↦ rfl)
  let eKdlBool : ↥Kdl ≃ₕ TauCeti.UnreducedSuspension Bool :=
    (eDl.trans eSub).trans (((TauCeti.WedgeSum.equivHomeomorph _ eFin1).symm.trans eCast).trans
      (nCopyWedge_one _)).toHomotopyEquiv
  refine ⟨inferInstance, inferInstance, ?_, ?_, fun k₀ s₁ s₂ ↦
    not_homotopyEquiv_of_simplyConnected_retract (TauCeti.WedgeSum.incl (wedgeThreePt k₀ s₁ s₂) 1)
      (TauCeti.WedgeSum.proj (wedgeThreePt k₀ s₁ s₂) 1)
      (TauCeti.WedgeSum.proj_comp_incl 1) (.refl _)⟩ <;>
  · intro s₀ a₁ y_dl
    exact not_homotopyEquiv_of_simplyConnected_retract
      (TauCeti.WedgeSum.incl (wedgeThreePt s₀ a₁ y_dl) 2)
      (TauCeti.WedgeSum.proj (wedgeThreePt s₀ a₁ y_dl) 2)
      (TauCeti.WedgeSum.proj_comp_incl 2) eKdlBool

/-- Joint non-vacuity witness for `rem_4_6_decomposition` and `rem_4_6_counterexample`. -/
theorem rem_4_6_non_vacuity :
    ∃ (x : ∀ i, rem46CounterexampleX i)
      (y_dl : ↥(polyhedralJoinEmptySubcomplex
        (splittingCounterexampleComplex.deletion {1}) rem46CounterexampleX))
      (k₀ : ↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex rem46CounterexampleX)),
      (∀ i, x i ∈ skeletonLT (univ : Set (rem46CounterexampleX i)) 1) ∧
      (y_dl : IndexedTopJoin rem46CounterexampleX) ∈
        skeletonLT (polyhedralJoinEmptySubcomplex (splittingCounterexampleComplex.deletion {1})
          rem46CounterexampleX : Set (IndexedTopJoin rem46CounterexampleX)) 1 ∧
      (k₀ : IndexedTopJoin rem46CounterexampleX) ∈
        skeletonLT (polyhedralJoinEmptySubcomplex splittingCounterexampleComplex
          rem46CounterexampleX : Set (IndexedTopJoin rem46CounterexampleX)) 1 ∧
      Nonempty (TauCeti.WedgeSum (wedgeThreePt
        (TauCeti.UnreducedSuspension.north :
          TauCeti.UnreducedSuspension ↥(polyhedralJoinEmptySubcomplex
            (splittingCounterexampleComplex.link {1}) rem46CounterexampleX))
        (TopJoin.inr (x 1) : TopJoin ↥(polyhedralJoinEmptySubcomplex
          (splittingCounterexampleComplex.link {1}) rem46CounterexampleX)
          (rem46CounterexampleX 1)) y_dl) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt k₀
          (TauCeti.UnreducedSuspension.north :
            TauCeti.UnreducedSuspension (rem46CounterexampleX 0))
          (TauCeti.UnreducedSuspension.north :
            TauCeti.UnreducedSuspension
              (TauCeti.UnreducedSuspension (rem46CounterexampleX 0))))) ∧
      IsEmpty
        (↥(polyhedralJoinEmptySubcomplex splittingCounterexampleComplex rem46CounterexampleX) ≃ₕ
          TauCeti.WedgeSum (wedgeThreePt
            (TauCeti.UnreducedSuspension.north :
              TauCeti.UnreducedSuspension ↥(polyhedralJoinEmptySubcomplex
                (splittingCounterexampleComplex.link {1}) rem46CounterexampleX))
            (TopJoin.inr (x 1) : TopJoin ↥(polyhedralJoinEmptySubcomplex
              (splittingCounterexampleComplex.link {1}) rem46CounterexampleX)
              (rem46CounterexampleX 1)) y_dl)) := by
  let X := rem46CounterexampleX; obtain ⟨x, hx⟩ := exists_zeroCell_rem46
  have inl0 (L : PreAbstractSimplicialComplex (Fin 6)) (h0 : ({0} : Finset (Fin 6)) ∈ L) :
      (polyhedralJoinEmptySubcomplex L X : Set (IndexedTopJoin X)).Nonempty :=
    ⟨inl 0 (x 0), by simpa [coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff,
      support_inl_eq] using h0⟩
  obtain ⟨y_dlp, hy_dl⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (inl0 (splittingCounterexampleComplex.deletion {1})
      (by rw [splittingCounterexample_deletion_one, mem_sup]; exact Or.inl (by simp)))
  obtain ⟨k₀p, hk₀⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (inl0 splittingCounterexampleComplex
      (by rw [mem_splittingCounterexampleComplex]; exact ⟨by simp, Or.inl (by decide)⟩))
  obtain ⟨_, _, _, hR⟩ := rem_4_6_decomposition X hx
    (y_dl := ⟨y_dlp, (skeletonLT _ 1).subset_complex hy_dl⟩) hy_dl
    (k₀ := ⟨k₀p, (skeletonLT _ 1).subset_complex hk₀⟩) hk₀
  obtain ⟨_, _, hno, _, _⟩ := rem_4_6_counterexample
  exact ⟨x, _, _, hx, hy_dl, hk₀, hR, hno _ _ _⟩

end Counterexample

end Papers.arxiv_2303_11984

end
