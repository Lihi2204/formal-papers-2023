module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos
public import Papers.arxiv_2307_11983.BalancedForestRemark
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Forest Preliminaries and Tree Extremal Construction

This module establishes the extremal graph construction and structural shifting lemmas for
balanced trees and balanced forests under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_11983.treeExtremalGraph`, `Papers.arxiv_2307_11983.treeExtremalGraph_def`
- `Papers.arxiv_2307_11983.exists_common_neighborhood_twin_set`
- `Papers.arxiv_2307_11983.exists_iterated_shifted_graph`
- `Papers.arxiv_2307_11983.no_edge_between_U_and_highDeg`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Section 4):
- Tree extremal graph $G(n - t(2p - 1), p - 1, H) \cup t K_{2p - 1}$ (`main.tex:265, 272–275`):
  `treeExtremalGraph`.
- Common-neighborhood twin-set extraction (`main.tex:278–285`):
  `exists_common_neighborhood_twin_set`.
- Iterated neighborhood shifting (`main.tex:287–291`): `exists_iterated_shifted_graph`.
- No-cross-edge support-vertex lemma (`main.tex:293–294`): `no_edge_between_U_and_highDeg`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_11983

open Finset SimpleGraph

/-! ### 1. Extremal Graph Construction for Balanced Trees -/

section TreeExtremalGraph

/-- Exact edge count of a disjoint union of two finite simple graphs. -/
theorem card_edgeFinset_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] : #(G₁ ⊕g G₂).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset := by
  classical
  let embL : Sym2 V₁ ↪ Sym2 (V₁ ⊕ V₂) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embR : Sym2 V₂ ↪ Sym2 (V₁ ⊕ V₂) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  rw [show (G₁ ⊕g G₂).edgeFinset = G₁.edgeFinset.map embL ∪ G₂.edgeFinset.map embR by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, Finset.mem_union, Finset.mem_map, embL, embR,
      Function.Embedding.coeFn_mk]
    cases x with
    | inl x => cases y with
      | inl y =>
        refine ⟨fun h ↦ Or.inl ⟨s(x, y), h, rfl⟩, ?_⟩
        rintro (⟨e', he', heq⟩ | ⟨e', _, heq⟩) <;> induction e' using Sym2.ind <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases Sum.inl_injective h1; cases Sum.inl_injective h2; exact he'
        · cases Sum.inl_injective h1; cases Sum.inl_injective h2; exact he'.symm
        · cases h1
        · cases h1
      | inr y =>
        refine ⟨by simp, ?_⟩
        rintro (⟨e', _, heq⟩ | ⟨e', _, heq⟩) <;> induction e' using Sym2.ind <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2
    | inr x => cases y with
      | inl y =>
        refine ⟨by simp, ?_⟩
        rintro (⟨e', _, heq⟩ | ⟨e', _, heq⟩) <;> induction e' using Sym2.ind <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2
      | inr y =>
        refine ⟨fun h ↦ Or.inr ⟨s(x, y), h, rfl⟩, ?_⟩
        rintro (⟨e', _, heq⟩ | ⟨e', he', heq⟩) <;> induction e' using Sym2.ind <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases h1
        · cases h1
        · cases Sum.inr_injective h1; cases Sum.inr_injective h2; exact he'
        · cases Sum.inr_injective h1; cases Sum.inr_injective h2; exact he'.symm,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hL hR ↦ by
      rcases Finset.mem_map.mp hL with ⟨e₁, -, rfl⟩
      rcases Finset.mem_map.mp hR with ⟨e₂, -, h⟩
      induction e₁ using Sym2.ind; induction e₂ using Sym2.ind
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h),
    Finset.card_map, Finset.card_map]

/-- The extremal graph $G(n - t(2p - 1), p - 1, H) \cup t K_{2p - 1}$ for a balanced tree on `2 * p`
vertices, built from `joinEmptyGraph` and `SimpleGraph.uniformDisjointCliques`. -/
def treeExtremalGraph {p : ℕ} (H : SimpleGraph (Fin (p - 1))) (n t : ℕ) :
    SimpleGraph ((Fin (p - 1) ⊕ Fin (n - t * (2 * p - 1) - (p - 1))) ⊕
      (Fin t × Fin (2 * p - 1))) :=
  (joinEmptyGraph H (n - t * (2 * p - 1))) ⊕g (SimpleGraph.uniformDisjointCliques t (2 * p - 1))

theorem treeExtremalGraph_def {p : ℕ} (H : SimpleGraph (Fin (p - 1))) (n t : ℕ) :
    treeExtremalGraph H n t = (joinEmptyGraph H (n - t * (2 * p - 1))) ⊕g
      (SimpleGraph.uniformDisjointCliques t (2 * p - 1)) := by
  rfl

/-- Vertex count of `treeExtremalGraph H n t` when `(p - 1) + t * (2 * p - 1) ≤ n`. -/
theorem card_vert_treeExtremalGraph {p n t : ℕ} (hn : (p - 1) + t * (2 * p - 1) ≤ n) :
    Fintype.card ((Fin (p - 1) ⊕ Fin (n - t * (2 * p - 1) - (p - 1))) ⊕
      (Fin t × Fin (2 * p - 1))) = n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Edge count of `treeExtremalGraph H n t` when `2 ≤ p` and `(p - 1) + t * (2 * p - 1) ≤ n`. -/
theorem card_edgeFinset_treeExtremalGraph {p n t : ℕ} (hp : 2 ≤ p)
    (hn : (p - 1) + t * (2 * p - 1) ≤ n) (H : SimpleGraph (Fin (p - 1))) [DecidableRel H.Adj]
    [DecidableRel (treeExtremalGraph H n t).Adj] :
    #(treeExtremalGraph H n t).edgeFinset = #H.edgeFinset + (p - 1) * (n - (p - 1)) := by
  classical
  have heq : #(treeExtremalGraph H n t).edgeFinset =
      #((joinEmptyGraph H (n - t * (2 * p - 1))) ⊕g
        (SimpleGraph.uniformDisjointCliques t (2 * p - 1))).edgeFinset := by
    congr 1
    ext e
    simp [mem_edgeFinset, treeExtremalGraph_def]
  rw [heq, card_edgeFinset_sum, card_edgeFinset_joinEmptyGraph]
  have h2 := SimpleGraph.two_mul_card_edgeFinset_uniformDisjointCliques t (2 * p - 1)
  rw [show (2 * p - 1) - 1 = 2 * (p - 1) by omega] at h2
  have h1 : #(SimpleGraph.uniformDisjointCliques t (2 * p - 1)).edgeFinset =
      t * (2 * p - 1) * (p - 1) :=
    Nat.mul_left_cancel Nat.zero_lt_two (h2.trans (by ring))
  rw [h1, show n - (p - 1) = (n - t * (2 * p - 1) - (p - 1)) + t * (2 * p - 1) by omega]
  ring

/-- For a connected tree `F` on `2 * p` vertices (`p ≥ 2`) and a `coveringFamily F (p - 1)`-free
graph `H`, `treeExtremalGraph H n t` is `F`-free. -/
theorem free_treeExtremalGraph {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hconn : F.Connected) {p : ℕ} (hp : 2 ≤ p) (hcard : Fintype.card W = 2 * p)
    {H : SimpleGraph (Fin (p - 1))} (hH : IsFamilyFree (coveringFamily F (p - 1)) H) (n t : ℕ) :
    F.Free (treeExtremalGraph H n t) := by
  rintro ⟨f⟩
  obtain ⟨w₀⟩ := hconn.nonempty
  cases hw₀ : f w₀ with
  | inl x₀ =>
    have hwalk : ∀ {u v : W} (q : F.Walk u v), (∃ x, f u = Sum.inl x) → ∃ y, f v = Sum.inl y := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        rintro ⟨xa, hfa⟩
        have hadj : (treeExtremalGraph H n t).Adj (f a) (f b) := f.toHom.map_adj hab
        cases hfb : f b with
        | inl xb => exact ih ⟨xb, hfb⟩
        | inr yb => rw [hfa, hfb, treeExtremalGraph_def] at hadj; simp at hadj
    choose g hg using fun w : W ↦ hwalk (hconn w₀ w).some ⟨x₀, hw₀⟩
    refine isFamilyFree_coveringFamily_imp_free_joinEmptyGraph hH (n - t * (2 * p - 1))
      ⟨{ toHom := { toFun := g, map_rel' := fun {u v} huv ↦ ?_ },
         injective' := fun u v huv ↦
           f.injective ((hg u).trans ((congrArg Sum.inl huv).trans (hg v).symm)) }⟩
    have hadj : (treeExtremalGraph H n t).Adj (f u) (f v) := f.toHom.map_adj huv
    rw [hg u, hg v, treeExtremalGraph_def] at hadj
    exact hadj
  | inr y₀ =>
    have hallR : ∀ w : W, ∃ y, f w = Sum.inr y ∧ y.1 = y₀.1 := fun w ↦ by
      obtain ⟨walk⟩ := hconn w₀ w
      have hwalk : ∀ {u v : W} (q : F.Walk u v),
          (∃ y, f u = Sum.inr y ∧ y.1 = y₀.1) → ∃ y', f v = Sum.inr y' ∧ y'.1 = y₀.1 := by
        intro u v q
        induction q with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          rintro ⟨ya, hfa, hya⟩
          have hadj : (treeExtremalGraph H n t).Adj (f a) (f b) := f.toHom.map_adj hab
          cases hfb : f b with
          | inl xb => rw [hfa, hfb, treeExtremalGraph_def] at hadj; simp at hadj
          | inr yb =>
            rw [hfa, hfb, treeExtremalGraph_def] at hadj
            exact ih ⟨yb, hfb, ((SimpleGraph.uniformDisjointCliques_adj ya yb).mp
              hadj).1.symm.trans hya⟩
      exact hwalk walk ⟨y₀, hw₀, rfl⟩
    choose g hg hg1 using hallR
    have hle := Fintype.card_le_of_injective (fun w : W ↦ (g w).2) fun u v huv ↦
      f.injective (by change f u = f v; rw [hg u, hg v, Prod.ext ((hg1 u).trans (hg1 v).symm) huv])
    rw [Fintype.card_fin] at hle
    omega

/-- `treeExtremalGraph H n t` has no matching of size `s + 1` whenever `2 ≤ p`, `p ≤ s`, and
`t * (p - 1) ≤ s - p + 1`. -/
theorem not_hasMatchingOfSize_treeExtremalGraph {p s n t : ℕ} (hp : 2 ≤ p) (hps : p ≤ s)
    (ht : t * (p - 1) ≤ s - p + 1) (H : SimpleGraph (Fin (p - 1))) :
    ¬ (treeExtremalGraph H n t).HasMatchingOfSize (s + 1) := by
  classical
  rintro ⟨M, hM, hMcard⟩
  let V_L := Fin (p - 1) ⊕ Fin (n - t * (2 * p - 1) - (p - 1))
  let V_R := Fin t × Fin (2 * p - 1)
  let inlL : Sym2 V_L ↪ Sym2 (V_L ⊕ V_R) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let inrR : Sym2 V_R ↪ Sym2 (V_L ⊕ V_R) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hpre_match : ∀ {V' : Type} (G' : SimpleGraph V') (emb : V' ↪ V_L ⊕ V_R),
      (∀ a b : V', (treeExtremalGraph H n t).Adj (emb a) (emb b) → G'.Adj a b) →
      G'.IsMatchingSet (M.preimage (Sym2.map emb)
        (Set.injOn_of_injective (Sym2.map.injective emb.injective)) : Set _) := fun G' emb hback ↦
    ⟨fun e he ↦ by
      have hm := Finset.mem_preimage.mp he
      induction e using Sym2.ind with | _ a b => exact hback a b (hM.1 hm),
     fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
       Set.disjoint_left.mp (hM.2 (Finset.mem_preimage.mp he₁) (Finset.mem_preimage.mp he₂)
         ((Sym2.map.injective emb.injective).ne hne))
         (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)⟩
  let M_L := M.preimage inlL (Set.injOn_of_injective inlL.injective)
  let M_R := M.preimage inrR (Set.injOn_of_injective inrR.injective)
  have hML_card : M_L.card ≤ p - 1 := by
    by_contra hgt
    push Not at hgt
    exact not_hasMatchingOfSize_joinEmptyGraph H (n - t * (2 * p - 1))
      (HasMatchingOfSize.mono_size
        ⟨M_L, hpre_match _ ⟨Sum.inl, Sum.inl_injective⟩ fun _ _ h ↦ by
          rwa [treeExtremalGraph_def] at h, rfl⟩ (by omega))
  have hMR_match := hpre_match (SimpleGraph.uniformDisjointCliques t (2 * p - 1))
    ⟨Sum.inr, Sum.inr_injective⟩ fun _ _ h ↦ by rwa [treeExtremalGraph_def] at h
  have hMR_card : M_R.card ≤ t * (p - 1) := by
    rw [show M_R.card = ∑ i : Fin t, (M_R.filter fun e ↦ ∀ x ∈ e, x.1 = i).card by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        refine ⟨fun he ↦ ?_, fun ⟨_, he, _⟩ ↦ he⟩
        induction e using Sym2.ind with | _ a b =>
        refine ⟨a.1, he, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · rfl
        · exact ((SimpleGraph.uniformDisjointCliques_adj a x).mp (hMR_match.1 he)).1.symm
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        induction e using Sym2.ind with | _ a b =>
        exact hij ((Finset.mem_filter.mp he₁).2 a (Sym2.mem_mk_left a b) |>.symm.trans
          ((Finset.mem_filter.mp he₂).2 a (Sym2.mem_mk_left a b)))]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (show ∑ _i : Fin t, (p - 1) = t * (p - 1) by simp)
    let Mi := M_R.filter fun e ↦ ∀ x ∈ e, x.1 = i
    have hMi_match : (SimpleGraph.uniformDisjointCliques t (2 * p - 1)).IsMatchingSet (Mi : Set _)
      :=
      ⟨fun e he ↦ hMR_match.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_filter e he)),
       fun e₁ he₁ e₂ he₂ hne ↦ hMR_match.2 (Finset.mem_coe.mpr (Finset.mem_of_mem_filter e₁ he₁))
         (Finset.mem_coe.mpr (Finset.mem_of_mem_filter e₂ he₂)) hne⟩
    have h1 : (edgeMatchingVerts Mi).card = 2 * Mi.card := hMi_match.card_edgeMatchingVerts
    have hsub_i : edgeMatchingVerts Mi ⊆
        Finset.univ.map ⟨fun b ↦ (i, b), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
      intro x hx
      rcases mem_edgeMatchingVerts_iff.mp hx with ⟨e, heMi, hxe⟩
      exact Finset.mem_map.mpr ⟨x.2, Finset.mem_univ _,
        Prod.ext ((Finset.mem_filter.mp heMi).2 x hxe).symm rfl⟩
    have h2 : (edgeMatchingVerts Mi).card ≤ 2 * p - 1 :=
      (Finset.card_le_card hsub_i).trans (by simp)
    change Mi.card ≤ p - 1
    omega
  have hM_sub : M ⊆ M_L.map inlL ∪ M_R.map inrR := by
    intro e he
    have hadj := hM.1 he
    induction e using Sym2.ind with | _ x y =>
    cases x <;> cases y <;> simp [treeExtremalGraph_def] at hadj
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨s(_, _), Finset.mem_preimage.mpr he, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨s(_, _), Finset.mem_preimage.mpr he, rfl⟩)
  have hM_split : M.card ≤ M_L.card + M_R.card :=
    ((Finset.card_le_card hM_sub).trans (Finset.card_union_le _ _)).trans_eq (by simp)
  omega

/-- Consequently, `treeExtremalGraph H n t` is `M_{s+1}`-free when `2 ≤ p`, `p ≤ s`, and
`t * (p - 1) ≤ s - p + 1`. -/
theorem free_matchingGraph_treeExtremalGraph {p s n t : ℕ} (hp : 2 ≤ p) (hps : p ≤ s)
    (ht : t * (p - 1) ≤ s - p + 1) (H : SimpleGraph (Fin (p - 1))) :
    (matchingGraph (s + 1)).2.Free (treeExtremalGraph H n t) :=
  (matchingGraph_free_iff (treeExtremalGraph H n t) (s + 1)).mpr
    (not_hasMatchingOfSize_treeExtremalGraph hp hps ht H)

end TreeExtremalGraph

/-! ### 3. Structural Lemmas for Theorem 8 -/

section Theorem8Helpers

/-- Canonical embedding between finite sets of weakly increasing cardinality. -/
noncomputable def subsetEmb {α β : Type*} {A : Finset α} {B : Finset β} (hle : A.card ≤ B.card) :
    A ↪ B :=
  (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb (by simpa using hle)).trans (Fintype.equivFin B).symm.toEmbedding)

private lemma exists_lt_card_fiber_of_mul_lt_card_aux {α β : Type*} [DecidableEq β]
    {A : Finset α} {B : Finset β} {f : α → β} {k : ℕ}
    (hmaps : ∀ a ∈ A, f a ∈ B) (hlt : B.card * k < A.card) :
    ∃ b ∈ B, k < (A.filter fun a ↦ f a = b).card := by
  by_contra hno
  push Not at hno
  have hle : ∑ b ∈ B, (A.filter fun a ↦ f a = b).card ≤ ∑ _b ∈ B, k := Finset.sum_le_sum hno
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Characterization of non-zero elements of `Fin 2`. -/
theorem fin_two_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by
  have hx := x.isLt
  exact ⟨fun h0 ↦ by ext; have : x.val ≠ 0 := fun h ↦ h0 (Fin.ext h); omega,
    fun h1 h0 ↦ by have := congrArg Fin.val (h0.symm.trans h1); omega⟩

/-- Both color classes of any proper `2`-coloring of a balanced forest on `2 * p` vertices have
size `p`. -/
theorem isBalancedForest_coloring_card_eq {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) {p : ℕ} (hcard : Fintype.card W = 2 * p) (c : F.Coloring (Fin 2)) :
    (Finset.univ.filter fun w ↦ c w = 0).card = p ∧
      (Finset.univ.filter fun w ↦ c w = 1).card = p := by
  classical
  let C0 := Finset.univ.filter fun w ↦ c w = 0
  have hC0 : C0.card = p := by
    have hcov : IsIndepCovering F C0 := by
      refine ⟨fun u v huv ↦ ?_, fun u hu v hv _ huv ↦ ?_⟩
      · by_cases hu0 : c u = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
          by_contra hv0
          exact c.valid huv (((fin_two_ne_zero_iff (c u)).mp hu0).trans
            ((fin_two_ne_zero_iff (c v)).mp hv0).symm)
      · exact c.valid huv ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
    have := hF.card_eq_half_of_isIndepCovering hcov
    omega
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C0)
  have hC1 : (Finset.univ.filter fun w ↦ c w = 1) = Finset.univ \ C0 := by
    ext w
    simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact (fin_two_ne_zero_iff (c w)).symm
  rw [← hC1, Finset.card_univ, hcard, hC0] at hsum
  exact ⟨hC0, by omega⟩

private lemma isContained_of_isBalancedForest_of_bipartite_sets {W V : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : IsBalancedForest F) {p : ℕ}
    (hcard : Fintype.card W = 2 * p) {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hA : p ≤ A.card) (hB : p ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : F ⊑ G := by
  classical
  obtain ⟨c⟩ := hF.even_card_and_isBipartite.2
  obtain ⟨hC0, hC1⟩ := isBalancedForest_coloring_card_eq hF hcard c
  let C0 := Finset.univ.filter fun w ↦ c w = 0
  let emb0 := subsetEmb (hC0 ▸ hA)
  let emb1 := subsetEmb (hC1 ▸ hB)
  have hne0 {z : W} (hz : z ∉ C0) : c z = 1 :=
    (fin_two_ne_zero_iff (c z)).mp fun h0 ↦ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h0⟩)
  let f : W → V := fun w ↦ if hw : w ∈ C0 then (emb0 ⟨w, hw⟩).1
    else (emb1 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne0 hw⟩⟩).1
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, fun u v huv ↦ by
    change f u = f v at huv
    by_cases hu : u ∈ C0 <;> by_cases hv : v ∈ C0 <;> simp only [f, hu, hv, ↓reduceDIte] at huv
    exacts [congrArg Subtype.val (emb0.injective (Subtype.ext huv)),
      (Finset.disjoint_left.mp hdisj (emb0 _).2 (huv ▸ (emb1 _).2)).elim,
      (Finset.disjoint_left.mp hdisj (emb0 _).2 (huv.symm ▸ (emb1 _).2)).elim,
      congrArg Subtype.val (emb1.injective (Subtype.ext huv))]⟩⟩
  by_cases hu : u ∈ C0
  · have hv : v ∉ C0 := fun hv0 ↦
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv0).2.symm)
    simp only [f, hu, hv, ↓reduceDIte]
    exact hadj _ (emb0 _).2 _ (emb1 _).2
  · have hv : v ∈ C0 := by by_contra hv0; exact c.valid huv ((hne0 hu).trans (hne0 hv0).symm)
    simp only [f, hu, hv, ↓reduceDIte]
    exact (hadj _ (emb0 _).2 _ (emb1 _).2).symm

private lemma card_highDegree_sdiff_le {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {F : SimpleGraph W} (hF : IsBalancedForest F) {p : ℕ}
    (hcard : Fintype.card W = 2 * p) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : F.Free G) (VM : Finset V) (hind : G.IsIndepSet (VM : Set V)ᶜ) :
    (Finset.univ.filter fun v ↦ v ∉ VM ∧ p ≤ G.degree v).card ≤ p * VM.card.choose p := by
  classical
  let W' := Finset.univ.filter fun v ↦ v ∉ VM ∧ p ≤ G.degree v
  by_contra hgt
  push Not at hgt
  have hex_sub (v : W') : ∃ A ∈ VM.powersetCard p, A ⊆ G.neighborFinset v.1 := by
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq
      ((card_neighborFinset_eq_degree G v.1).symm ▸ (Finset.mem_filter.mp v.2).2.2)
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hAcard⟩, hAsub⟩
    by_contra huVM
    have hadj : G.Adj v.1 u := (mem_neighborFinset G v.1 u).mp (hAsub hu)
    exact hind (Finset.mem_filter.mp v.2).2.1 huVM hadj.ne hadj
  choose S hS_mem hS_sub using hex_sub
  obtain ⟨A, hA_mem, hfiber_gt⟩ := exists_lt_card_fiber_of_mul_lt_card_aux (fun v _ ↦ hS_mem v)
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, mul_comm]; exact hgt)
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt (by
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] :
    p < (((Finset.univ : Finset W').filter fun v ↦ S v = A).image Subtype.val).card))
  refine hfree (isContained_of_isBalancedForest_of_bipartite_sets hF hcard (A := A) (B := B)
    (Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      rcases Finset.mem_image.mp (hBsub hxB) with ⟨v, _, rfl⟩
      exact (Finset.mem_filter.mp v.2).2.1 ((Finset.mem_powersetCard.mp hA_mem).1 hxA))
    (by rw [(Finset.mem_powersetCard.mp hA_mem).2]) (by rw [hBcard]) fun a ha b hb ↦ ?_)
  rcases Finset.mem_image.mp (hBsub hb) with ⟨v, hv_fib, rfl⟩
  exact ((mem_neighborFinset G v.1 a).mp (hS_sub v ((Finset.mem_filter.mp hv_fib).2 ▸ ha))).symm

/-- Every sufficiently large `{F, M_{s+1}}`-free graph with at least `(p - 1)(n - p + 1)` edges
contains `2 * s` vertices outside a `(p - 1)`-element set `U` sharing the exact neighborhood `U`. -/
theorem exists_common_neighborhood_twin_set {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) {p s n : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card W = 2 * p) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G)
    (hn : (2 * s) * (2 * s) + 2 * s * (p * (2 * s).choose p) +
      2 * s * (2 * s).choose (p - 1) + (p - 1) * (p - 1) + 1 ≤ n)
    (hedges : (p - 1) * (n - p + 1) ≤ #G.edgeFinset) : ∃ (U X : Finset (Fin n)),
      U.card = p - 1 ∧ X.card = 2 * s ∧ Disjoint U X ∧ ∀ x ∈ X, G.neighborFinset x = U := by
  classical
  have hfreeF : F.Free G := (free_congr (toFinGraphIso F) .refl).mpr (hfree _ (by simp))
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have ht_le : M.card ≤ s := by
    by_contra hgt
    exact (matchingGraph_free_iff G (s + 1)).mp (hfree _ (by simp))
      (HasMatchingOfSize.mono_size ⟨M, hM, rfl⟩ (by omega))
  let VM := edgeMatchingVerts M
  have hVM_card : VM.card ≤ 2 * s := by rw [hM.card_edgeMatchingVerts]; omega
  have hind := isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hMcard
  let W' := Finset.univ.filter fun v ↦ v ∉ VM ∧ p ≤ G.degree v
  let W₀ := Finset.univ.filter fun v ↦ v ∉ VM ∧ G.degree v ≤ p - 1
  let W₀_exact := W₀.filter fun v ↦ G.degree v = p - 1
  have hexact_gt : 2 * s * (2 * s).choose (p - 1) < W₀_exact.card := by
    by_contra hle_exact
    push Not at hle_exact
    let P := (VM ×ˢ VM) ∪ (VM ×ˢ W')
    have hE_sub : G.edgeFinset ⊆
        P.image (fun q ↦ s(q.1, q.2)) ∪ W₀.biUnion fun v ↦ G.incidenceFinset v := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      have hadj := G.mem_edgeFinset.mp he
      have hVM (v : Fin n) (hv0 : v ∉ W₀) (hv' : v ∉ W') : v ∈ VM := by
        by_contra h
        by_cases hd : p ≤ G.degree v
        exacts [hv' (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h, hd⟩),
          hv0 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h, by omega⟩)]
      by_cases ha0 : a ∈ W₀
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, ha0, G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left a b⟩⟩)
      · by_cases hb0 : b ∈ W₀
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨b, hb0, G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right a b⟩⟩)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
          by_cases ha' : a ∈ W'
          · exact ⟨(b, a), Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by
              by_contra hb; exact hind (Finset.mem_filter.mp ha').2.1 hb hadj.ne hadj, ha'⟩),
              Sym2.eq_swap⟩
          · by_cases hb' : b ∈ W'
            · exact ⟨(a, b), Finset.mem_union_right _ (Finset.mem_product.mpr ⟨by
                by_contra ha; exact hind ha (Finset.mem_filter.mp hb').2.1 hadj.ne hadj, hb'⟩), rfl⟩
            · exact ⟨(a, b), Finset.mem_union_left _
                (Finset.mem_product.mpr ⟨hVM a ha0 ha', hVM b hb0 hb'⟩), rfl⟩
    have hP_le : P.card ≤ (2 * s) * (2 * s) + 2 * s * (p * (2 * s).choose p) :=
      (Finset.card_union_le _ _).trans (by
        rw [Finset.card_product, Finset.card_product]
        have := (card_highDegree_sdiff_le hF hcard hfreeF VM hind).trans
          (Nat.mul_le_mul_left p (Nat.choose_le_choose p hVM_card))
        exact Nat.add_le_add (Nat.mul_le_mul hVM_card hVM_card) (Nat.mul_le_mul hVM_card this))
    have hW₀_sub : W₀_exact ⊆ W₀ := Finset.filter_subset _ W₀
    have hsum_deg : ∑ v ∈ W₀, G.degree v ≤ (p - 2) * W₀.card + W₀_exact.card := by
      have h1 : ∑ v ∈ W₀ \ W₀_exact, G.degree v ≤ (W₀ \ W₀_exact).card * (p - 2) :=
        (Finset.sum_le_sum fun v hv ↦ by
          rcases Finset.mem_sdiff.mp hv with ⟨hvW₀, hv_not⟩
          have := (Finset.mem_filter.mp hvW₀).2.2
          have : G.degree v ≠ p - 1 := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hvW₀, h⟩)
          omega).trans_eq (Finset.sum_const_nat fun _ _ ↦ rfl)
      have h2 : ∑ v ∈ W₀_exact, G.degree v ≤ W₀_exact.card * (p - 1) :=
        (Finset.sum_le_sum fun v hv ↦ le_of_eq (Finset.mem_filter.mp hv).2).trans_eq
          (Finset.sum_const_nat fun _ _ ↦ rfl)
      have hsplit : ∑ v ∈ W₀, G.degree v =
          ∑ v ∈ W₀ \ W₀_exact, G.degree v + ∑ v ∈ W₀_exact, G.degree v := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hW₀_sub]
      have hcard_split : (W₀ \ W₀_exact).card + W₀_exact.card = W₀.card :=
        Finset.card_sdiff_add_card_eq_card hW₀_sub
      have halg : (W₀ \ W₀_exact).card * (p - 2) + W₀_exact.card * (p - 1) =
          (p - 2) * ((W₀ \ W₀_exact).card + W₀_exact.card) + W₀_exact.card := by
        rw [show p - 1 = (p - 2) + 1 by omega]; ring
      rw [hsplit, ← hcard_split]
      omega
    have hbi_le : (W₀.biUnion fun v ↦ G.incidenceFinset v).card ≤ (p - 2) * n + W₀_exact.card :=
      (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v)).trans
        (hsum_deg.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (p - 2)
          (by simpa [Fintype.card_fin] using Finset.card_le_univ W₀)) _))
    have htotal := (Finset.card_le_card hE_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le hbi_le))
    have hp_le_n : p ≤ n := by have := Nat.le_mul_self (p - 1); omega
    have hprod_lb : (p - 1) * (n - p + 1) + (p - 1) * (p - 1) = (p - 1) * n := by
      rw [← Nat.mul_add, show n - p + 1 + (p - 1) = n by omega]
    have hsplit_n : (p - 1) * n = (p - 2) * n + n := by
      rw [show p - 1 = (p - 2) + 1 by omega]; ring
    linarith
  obtain ⟨U, hU_mem, hfib_gt⟩ := exists_lt_card_fiber_of_mul_lt_card_aux (k := 2 * s)
    (fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hvW₀, hdeg⟩
      refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_,
        by rw [card_neighborFinset_eq_degree, hdeg]⟩
      by_contra huVM
      have hadj := (mem_neighborFinset G v u).mp hu
      exact hind (Finset.mem_filter.mp hvW₀).2.1 huVM hadj.ne hadj :
      ∀ v ∈ W₀_exact, G.neighborFinset v ∈ VM.powersetCard (p - 1))
    (by rw [Finset.card_powersetCard, mul_comm]
        have := Nat.mul_le_mul_left (2 * s) (Nat.choose_le_choose (p - 1) hVM_card)
        omega)
  obtain ⟨hUVM, hUcard⟩ := Finset.mem_powersetCard.mp hU_mem
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_succ_le hfib_gt)
  exact ⟨U, X, hUcard, hXcard, Finset.disjoint_left.mpr fun u huU huX ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (hXsub huX)).1).1).2.1 (hUVM huU),
    fun x hx ↦ (Finset.mem_filter.mp (hXsub hx)).2⟩

private def shiftVertGraph {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (w : Fin n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (if a = w then b ∈ U else if b = w then a ∈ U else G.Adj a b)
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by
    have h2 := h.2
    by_cases ha : a = w <;> by_cases hb : b = w
    · exact (h.1 (ha.trans hb.symm)).elim
    · simp only [ha, ↓reduceIte, hb] at h2 ⊢; exact h2
    · simp only [ha, ↓reduceIte, hb] at h2 ⊢; exact h2
    · simp only [ha, hb, ↓reduceIte] at h2 ⊢; exact G.symm.symm _ _ h2⟩⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

private lemma shiftVertGraph_adj_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {w u v : Fin n} (huw : u ≠ w) (hvw : v ≠ w) : (shiftVertGraph G U w).Adj u v ↔ G.Adj u v := by
  change (u ≠ v ∧ (if u = w then v ∈ U else if v = w then u ∈ U else G.Adj u v)) ↔ G.Adj u v
  simp only [huw, hvw, ↓reduceIte]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

private lemma shiftVertGraph_neighborFinset_self {n : ℕ} (G : SimpleGraph (Fin n))
    {U : Finset (Fin n)} {w : Fin n} (hwU : w ∉ U) [DecidableRel (shiftVertGraph G U w).Adj] :
    (shiftVertGraph G U w).neighborFinset w = U := by
  ext y
  rw [mem_neighborFinset]
  change (w ≠ y ∧ (if w = w then y ∈ U else if y = w then w ∈ U else G.Adj w y)) ↔ y ∈ U
  simp only [↓reduceIte, ne_eq, and_iff_right_iff_imp]
  rintro hy rfl
  exact hwU hy

private lemma shiftVertGraph_neighborFinset_of_ne {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {U : Finset (Fin n)} {w v : Fin n} (hvw : v ≠ w)
    [DecidableRel (shiftVertGraph G U w).Adj] : (shiftVertGraph G U w).neighborFinset v =
      if v ∈ U then insert w (G.neighborFinset v) else (G.neighborFinset v).erase w := by
  ext y
  rw [mem_neighborFinset]
  by_cases hvU : v ∈ U <;> by_cases hy : y = w
  · subst hy
    simp only [hvU, ↓reduceIte, Finset.mem_insert, true_or, iff_true]
    change (v ≠ y ∧ (if v = y then y ∈ U else if y = y then v ∈ U else G.Adj v y))
    simp [hvw, hvU]
  · simp only [hvU, hy, ↓reduceIte, Finset.mem_insert, false_or, mem_neighborFinset]
    exact shiftVertGraph_adj_of_ne hvw hy
  · subst hy
    simp only [hvU, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
    change ¬ (v ≠ y ∧ (if v = y then y ∈ U else if y = y then v ∈ U else G.Adj v y))
    simp [hvw, hvU]
  · simp only [hvU, hy, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, true_and,
      mem_neighborFinset]
    exact shiftVertGraph_adj_of_ne hvw hy

private lemma card_edgeFinset_shiftVertGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : Finset (Fin n)} {w : Fin n} (hwU : w ∉ U) (hdeg : G.degree w ≤ U.card)
    [DecidableRel (shiftVertGraph G U w).Adj] :
    #G.edgeFinset + (U.card - G.degree w) = #(shiftVertGraph G U w).edgeFinset := by
  classical
  let G' := shiftVertGraph G U w
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := G'.sum_degrees_eq_twice_card_edges
  have hsplit1 := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ w)
  have hsplit2 := Finset.add_sum_erase Finset.univ (fun v ↦ G'.degree v) (Finset.mem_univ w)
  have hdeg'_w : G'.degree w = U.card := by
    rw [← card_neighborFinset_eq_degree, shiftVertGraph_neighborFinset_self G hwU]
  have hsum_eq : ∑ v ∈ Finset.univ.erase w, (G'.degree v + (if G.Adj v w then 1 else 0)) =
      ∑ v ∈ Finset.univ.erase w, (G.degree v + (if v ∈ U then 1 else 0)) :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        shiftVertGraph_neighborFinset_of_ne G (Finset.mem_erase.mp hv).1]
      by_cases hvU : v ∈ U <;> by_cases hadj : G.Adj v w
      · simp [hvU, hadj]
      · simp [hvU, hadj, Finset.card_insert_of_notMem
          fun h ↦ hadj ((mem_neighborFinset G v w).mp h)]
      · have hm := (mem_neighborFinset G v w).mpr hadj
        have := Finset.card_pos.mpr ⟨w, hm⟩
        simp only [hvU, ↓reduceIte, hadj, Finset.card_erase_of_mem hm]
        omega
      · simp [hvU, hadj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    show ∑ v ∈ Finset.univ.erase w, (if G.Adj v w then 1 else 0) = G.degree w by
      rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h.ne', h.symm⟩⟩,
    show ∑ v ∈ Finset.univ.erase w, (if v ∈ U then 1 else 0) = U.card by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hvw ↦ hwU (hvw ▸ h), h⟩⟩] at hsum_eq
  change ∑ v, G.degree v = 2 * #G.edgeFinset at h1
  change ∑ v, G'.degree v = 2 * #G'.edgeFinset at h2
  rw [← hsplit1] at h1
  rw [← hsplit2] at h2
  have heq_edges : #G'.edgeFinset = #(shiftVertGraph G U w).edgeFinset := by
    congr 1
  omega

private lemma isFamilyFree_shiftVertGraph {W : Type*} [Fintype W] {F : SimpleGraph W}
    {p s n : ℕ} (hp : 2 ≤ p) (hps : p ≤ s) (hcard : Fintype.card W = 2 * p)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G)
    {U X : Finset (Fin n)} {w : Fin n} (hUcard : U.card = p - 1) (hXcard : X.card = 2 * s)
    (hdisj : Disjoint U X) (hwX : w ∉ X) (hXnbr : ∀ x ∈ X, G.neighborFinset x = U) :
    IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} (shiftVertGraph G U w) := by
  classical
  let G' := shiftVertGraph G U w
  have copy_to_G {Y : Type} [Fintype Y] (K : SimpleGraph Y) (f : K.Copy G')
      (hlt : w ∈ Finset.univ.image f → (X ∩ Finset.univ.image f).card < X.card) : K ⊑ G := by
    by_cases hw_im : w ∈ Finset.univ.image f
    · obtain ⟨y₀, _, hfy₀⟩ := Finset.mem_image.mp hw_im
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by
        have := hlt hw_im
        have := Finset.card_sdiff_add_card_inter X (Finset.univ.image f)
        omega : 0 < (X \ Finset.univ.image f).card)
      obtain ⟨hx₀X, hx₀_not_im⟩ := Finset.mem_sdiff.mp hx₀
      have hadj_w {u v : Fin n} (huw : u = w) (hadj' : G'.Adj u v) : G.Adj x₀ v := by
        rw [huw] at hadj'
        change w ≠ v ∧ (if w = w then v ∈ U else _) at hadj'
        exact (mem_neighborFinset G x₀ v).mp (hXnbr x₀ hx₀X ▸ (by simpa using hadj'.2))
      refine ⟨⟨⟨fun y ↦ if y = y₀ then x₀ else f y, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
      · have hadj' := f.toHom.map_adj hab
        by_cases ha : a = y₀
        · have hb : b ≠ y₀ := fun h ↦ hab.ne (ha.trans h.symm)
          simp only [ha, ↓reduceIte, hb]
          exact hadj_w ((congrArg f ha).trans hfy₀) hadj'
        · by_cases hb : b = y₀ <;> simp only [ha, ↓reduceIte, hb]
          · exact (hadj_w ((congrArg f hb).trans hfy₀) hadj'.symm).symm
          · exact (shiftVertGraph_adj_of_ne (fun h ↦ ha (f.injective (h.trans hfy₀.symm)))
              (fun h ↦ hb (f.injective (h.trans hfy₀.symm)))).mp hadj'
      · change (if a = y₀ then x₀ else f a) = (if b = y₀ then x₀ else f b) at hab
        by_cases ha : a = y₀ <;> by_cases hb : b = y₀ <;> simp only [ha, ↓reduceIte, hb] at hab
        exacts [ha.trans hb.symm,
          (hx₀_not_im (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ b))).elim,
          (hx₀_not_im (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))).elim,
          f.injective hab]
    · exact ⟨⟨⟨f, fun {a b} hab ↦ (shiftVertGraph_adj_of_ne
        (fun h ↦ hw_im (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩))
        (fun h ↦ hw_im (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩))).mp
        (f.toHom.map_adj hab)⟩, f.injective⟩⟩
  rw [isFamilyFree_pair]
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · refine (hfree _ (by simp) : (toFinGraph F).2.Free G) (copy_to_G _ f fun hw_im ↦ ?_)
    have hle1 := Finset.card_le_card (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hwX (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩ :
      X ∩ Finset.univ.image f ⊆ (Finset.univ.image f).erase w)
    have hle2 : (Finset.univ.image f).card ≤ 2 * p := Finset.card_image_le.trans
      (by rw [Finset.card_univ, Fintype.card_fin, toFinGraph_fst, hcard])
    rw [Finset.card_erase_of_mem hw_im] at hle1
    omega
  · refine (hfree _ (by simp) : (matchingGraph (s + 1)).2.Free G) (copy_to_G _ f fun _ ↦ ?_)
    let mate : Fin (2 * (s + 1)) → Fin (2 * (s + 1)) := fun i ↦
      ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have hi := i.isLt; split_ifs <;> omega⟩
    let hitX : Finset (Fin (matchingGraph (s + 1)).1) :=
      @Finset.filter _ (fun i ↦ f i ∈ X) (fun i ↦ Classical.propDecidable _) Finset.univ
    have hmem_hitX {i : Fin (matchingGraph (s + 1)).1} : i ∈ hitX ↔ f i ∈ X :=
      (@Finset.mem_filter _ (fun i ↦ f i ∈ X) (fun i ↦ Classical.propDecidable _)
        Finset.univ i).trans (and_iff_right (Finset.mem_univ i))
    have him_sub : hitX.image (fun i ↦ f (mate i)) ⊆ U := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      have hfiX : f i ∈ X := hmem_hitX.mp hi
      have hfiw : f i ≠ w := fun h ↦ hwX (h ▸ hfiX)
      have hadj' := f.toHom.map_adj (show (matchingGraph (s + 1)).2.Adj i (mate i) by
        rw [matchingGraph_adj]
        have hi := i.isLt
        refine ⟨by dsimp only [mate]; split_ifs <;> omega, fun h ↦ ?_⟩
        have := congrArg Fin.val h; dsimp only [mate] at this; split_ifs at this <;> omega)
      by_cases hmatew : f (mate i) = w
      · change (f i ≠ f (mate i) ∧ (if f i = w then f (mate i) ∈ U else
          if f (mate i) = w then f i ∈ U else G.Adj (f i) (f (mate i)))) at hadj'
        have h2 := hadj'.2
        simp only [hfiw, ↓reduceIte, hmatew] at h2
        exact (Finset.disjoint_left.mp hdisj h2 hfiX).elim
      · have hnbr : f (mate i) ∈ G.neighborFinset (f i) :=
          (mem_neighborFinset G (f i) (f (mate i))).mpr
            ((shiftVertGraph_adj_of_ne hfiw hmatew).mp hadj')
        rwa [hXnbr (f i) hfiX] at hnbr
    have hmate_inj : Function.Injective (fun i ↦ f (mate i)) := f.injective.comp fun i j hij ↦ by
      have hval : (mate i).val = (mate j).val := congrArg Fin.val hij
      dsimp only [mate] at hval
      have hi := i.isLt; have hj := j.isLt; ext; split_ifs at hval <;> omega
    have hhitX_le : hitX.card ≤ U.card := by
      rw [← Finset.card_image_of_injective hitX hmate_inj]
      exact Finset.card_le_card him_sub
    have hsubX : X ∩ Finset.univ.image f ⊆ hitX.image f := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxX, hxim⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxim
      exact Finset.mem_image.mpr ⟨i, hmem_hitX.mpr hxX, rfl⟩
    have hle1 : (X ∩ Finset.univ.image f).card ≤ hitX.card :=
      (Finset.card_le_card hsubX).trans Finset.card_image_le
    omega

/-- Iterated neighborhood shifting: repeatedly reconnecting vertices outside `U` of degree at most
`p - 1` to `U` preserves `{F, M_{s+1}}`-freeness and does not decrease the edge count, with exact
backward-equality tracking for extremal graphs. -/
theorem exists_iterated_shifted_graph {W : Type*} [Fintype W] {F : SimpleGraph W}
    {p s n : ℕ} (hp : 2 ≤ p) (hps : p ≤ s) (hcard : Fintype.card W = 2 * p)
    {U X : Finset (Fin n)} (hUcard : U.card = p - 1) (hXcard : X.card = 2 * s)
    (hdisj : Disjoint U X) : ∀ (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n - (Finset.univ.filter fun v ↦ v ∉ U ∧ G.neighborFinset v = U).card = k →
      IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G → (∀ x ∈ X, G.neighborFinset x = U) →
      ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj), #G.edgeFinset ≤ #G'.edgeFinset ∧
        IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G' ∧ (∀ x ∈ X, G'.neighborFinset x = U) ∧
        (∀ v : Fin n, v ∉ U → G'.degree v ≤ p - 1 → G'.neighborFinset v = U) ∧
        (∀ u₁ ∈ U, ∀ u₂ ∈ U, G'.Adj u₁ u₂ ↔ G.Adj u₁ u₂) ∧
        (∀ v : Fin n, v ∉ U → G'.neighborFinset v ≠ U → G'.neighborFinset v ⊆ G.neighborFinset v ∧
          ∀ z ∈ G.neighborFinset v \ G'.neighborFinset v, z ∉ U ∧ G'.neighborFinset z = U) ∧
        (#G.edgeFinset = #G'.edgeFinset → (∀ u ∈ U, ∀ z ∉ U, p ≤ G.degree z → ¬ G.Adj u z) →
          (∀ v ∉ U, G'.neighborFinset v ≠ U → ∀ y ∉ U, G'.neighborFinset y = U → ¬ G.Adj v y) →
          ∀ y ∉ U, G'.neighborFinset y = U → G.neighborFinset y = U) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G _ hk hfree hXnbr
    classical
    by_cases hdone : ∀ v : Fin n, v ∉ U → G.degree v ≤ p - 1 → G.neighborFinset v = U
    · exact ⟨G, inferInstance, le_rfl, hfree, hXnbr, hdone, fun _ _ _ _ ↦ Iff.rfl,
        fun _ _ _ ↦ ⟨Finset.Subset.rfl, fun z hz ↦ by simp at hz⟩, fun _ _ _ _ _ h ↦ h⟩
    push Not at hdone
    obtain ⟨w, hwU, hwdeg, hwnbr⟩ := hdone
    have hwX : w ∉ X := fun hw ↦ hwnbr (hXnbr w hw)
    let G₁ := shiftVertGraph G U w
    have hshift_eq : #G.edgeFinset + (U.card - G.degree w) = #G₁.edgeFinset :=
      card_edgeFinset_shiftVertGraph G hwU (by omega)
    have hedges₁ : #G.edgeFinset ≤ #G₁.edgeFinset := by omega
    have hpres_U {v : Fin n} (hvU : v ∉ U) (hvnbr : G.neighborFinset v = U) :
        G₁.neighborFinset v = U := by
      have hvw : v ≠ w := fun h ↦ hwnbr (h ▸ hvnbr)
      rw [shiftVertGraph_neighborFinset_of_ne G hvw,
        ite_eq_right_iff.mpr (fun h ↦ (hvU h).elim),
        Finset.erase_eq_of_notMem (by rw [hvnbr]; exact hwU), hvnbr]
    let S₀ := Finset.univ.filter fun v ↦ v ∉ U ∧ G.neighborFinset v = U
    let S₁ := Finset.univ.filter fun v ↦ v ∉ U ∧ G₁.neighborFinset v = U
    have hS_lt : S₀.card < S₁.card := Finset.card_lt_card ⟨fun v hv ↦ by
        rcases Finset.mem_filter.mp hv with ⟨_, hvU, hvnbr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, hpres_U hvU hvnbr⟩,
      fun h ↦ hwnbr (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hwU, shiftVertGraph_neighborFinset_self G hwU⟩))).2.2⟩
    have hS₁_le_n : S₁.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S₁
    obtain ⟨G', _, hedges', hfree', hXnbr', hdone', hU_eq', hpres', heq_case'⟩ :=
      ih (n - S₁.card) (by have hk' : n - S₀.card = k := hk; omega) G₁ rfl
        (isFamilyFree_shiftVertGraph hp hps hcard hfree hUcard hXcard hdisj hwX hXnbr)
        (fun x hx ↦ hpres_U (fun h ↦ Finset.disjoint_left.mp hdisj h hx) (hXnbr x hx))
    have hw_nbr' : G'.neighborFinset w = U := by
      by_contra hne
      exact hne (hdone' w hwU (by
        rw [← card_neighborFinset_eq_degree, ← hUcard]
        exact Finset.card_le_card ((hpres' w hwU hne).1.trans
          (by rw [shiftVertGraph_neighborFinset_self G hwU]))))
    refine ⟨G', inferInstance, hedges₁.trans hedges', hfree', hXnbr', hdone',
      fun u₁ hu₁ u₂ hu₂ ↦ (hU_eq' u₁ hu₁ u₂ hu₂).trans
        (shiftVertGraph_adj_of_ne (fun h ↦ hwU (h ▸ hu₁)) (fun h ↦ hwU (h ▸ hu₂))),
      fun v hvU hvnbr' ↦ ?_, fun hedge_eq hno_Uh hno_cross ↦ False.elim ?_⟩
    · obtain ⟨hsub1, hdiff1⟩ := hpres' v hvU hvnbr'
      have hvw : v ≠ w := fun h ↦ hvnbr' (h ▸ hw_nbr')
      have hG₁_v : G₁.neighborFinset v = (G.neighborFinset v).erase w := by
        rw [shiftVertGraph_neighborFinset_of_ne G hvw,
          ite_eq_right_iff.mpr (fun h ↦ (hvU h).elim)]
      refine ⟨hsub1.trans (hG₁_v ▸ Finset.erase_subset _ _), fun z hz ↦ ?_⟩
      rcases Finset.mem_sdiff.mp hz with ⟨hzG, hz_not_G'⟩
      by_cases hzw : z = w; · subst hzw; exact ⟨hwU, hw_nbr'⟩
      · exact hdiff1 z (Finset.mem_sdiff.mpr
          ⟨by rw [hG₁_v]; exact Finset.mem_erase.mpr ⟨hzw, hzG⟩, hz_not_G'⟩)
    · have hw_deg_eq : G.degree w = p - 1 := by omega
      obtain ⟨z, hz_mem⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦ hwnbr
        (Finset.eq_of_subset_of_card_le hsub
          (by rw [card_neighborFinset_eq_degree, hw_deg_eq, hUcard]))
      obtain ⟨hz_nbr, hzU⟩ := Finset.mem_sdiff.mp hz_mem
      have hadj_wz := (mem_neighborFinset G w z).mp hz_nbr
      by_cases hznbr' : G'.neighborFinset z = U
      · have hz_G₁ := heq_case' (by omega) (fun u huU z' hz'U hz'deg hadj₁ ↦ by
            have hz'w : z' ≠ w := fun h ↦ by
              subst h
              rw [← card_neighborFinset_eq_degree,
                shiftVertGraph_neighborFinset_self G hwU, hUcard] at hz'deg
              omega
            have hdeg_le : G₁.degree z' ≤ G.degree z' := by
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
                shiftVertGraph_neighborFinset_of_ne G hz'w,
                ite_eq_right_iff.mpr (fun h ↦ (hz'U h).elim)]
              exact Finset.card_erase_le
            have huw : u ≠ w := fun h ↦ hwU (h ▸ huU)
            exact hno_Uh u huU z' hz'U (hz'deg.trans hdeg_le)
              ((shiftVertGraph_adj_of_ne huw hz'w).mp hadj₁))
          (fun v hvU hvnbr' y hyU hynbr' hadj₁ ↦ by
            by_cases hyw : y = w
            · subst hyw
              exact hvU (shiftVertGraph_neighborFinset_self G hwU ▸
                (mem_neighborFinset G₁ y v).mpr hadj₁.symm)
            · have hvw : v ≠ w := fun h ↦ hvnbr' (h ▸ hw_nbr')
              exact hno_cross v hvU hvnbr' y hyU hynbr'
                ((shiftVertGraph_adj_of_ne hvw hyw).mp hadj₁))
          z hzU hznbr'
        rw [shiftVertGraph_neighborFinset_of_ne G hadj_wz.ne',
          ite_eq_right_iff.mpr (fun h ↦ (hzU h).elim)] at hz_G₁
        have hz_eq : G.neighborFinset z = insert w U := by
          rw [← hz_G₁, Finset.insert_erase ((mem_neighborFinset G z w).mpr hadj_wz.symm)]
        obtain ⟨u, huU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        exact hno_Uh u huU z hzU (by
          rw [← card_neighborFinset_eq_degree, hz_eq, Finset.card_insert_of_notMem hwU, hUcard]
          omega) ((mem_neighborFinset G z u).mp (hz_eq ▸ Finset.mem_insert_of_mem huU)).symm
      · exact hno_cross z hzU hznbr' w hwU hw_nbr' hadj_wz.symm

private lemma exists_isolated_edge_or_support_vertex :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {F : SimpleGraph W},
      Fintype.card W = n → F.IsAcyclic → F ≠ ⊥ →
        (∃ x y : W, F.Adj x y ∧ (∀ z : W, F.Adj x z → z = y) ∧ (∀ z : W, F.Adj y z → z = x)) ∨
        (∃ x y : W, F.Adj x y ∧ (∃ z₀ : W, F.Adj x z₀ ∧ z₀ ≠ y) ∧
          (∀ z : W, F.Adj x z → z ≠ y → ∀ w : W, F.Adj z w → w = x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ F hcard hF hbot
    classical
    obtain ⟨w, x, hwx, hw_uniq⟩ := exists_unique_adj_of_isAcyclic_ne_bot hF hbot
    by_cases hx_iso : ∀ z : W, F.Adj x z → z = w
    · exact Or.inl ⟨x, w, hwx.symm, hx_iso, hw_uniq⟩
    push Not at hx_iso
    obtain ⟨y₀, hxy₀, hy₀w⟩ := hx_iso
    by_cases hx_supp : ∀ z : W, F.Adj x z → z ≠ y₀ → ∀ u : W, F.Adj z u → u = x
    · exact Or.inr ⟨x, y₀, hxy₀, ⟨w, hwx.symm, hy₀w.symm⟩, hx_supp⟩
    push Not at hx_supp
    obtain ⟨y₁, hxy₁, hy₁y₀, u₁, hy₁u₁, hu₁x⟩ := hx_supp
    let W' : Set W := ({w} : Set W)ᶜ
    let F' : SimpleGraph W' := F.induce W'
    have hxw : x ∈ W' := hwx.ne'
    have hy₁w : y₁ ∈ W' := fun h ↦ hu₁x (hw_uniq u₁ (h ▸ hy₁u₁))
    have hy₀w' : y₀ ∈ W' := hy₀w
    have hx_two (c' : W') : ∃ d' : W', F'.Adj ⟨x, hxw⟩ d' ∧ d' ≠ c' := by
      by_cases hcy₁ : c'.1 = y₁
      · exact ⟨⟨y₀, hy₀w'⟩, hxy₀, fun h ↦ hy₁y₀ (hcy₁.symm.trans (congrArg Subtype.val h).symm)⟩
      · exact ⟨⟨y₁, hy₁w⟩, hxy₁, fun h ↦ hcy₁ (congrArg Subtype.val h).symm⟩
    have hcardW' : Fintype.card W' = n - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun z : W ↦ ¬ z = w) fun z ↦ by
        simp [W']), Fintype.card_subtype_compl (fun z : W ↦ z = w), hcard,
        show Fintype.card {z : W // z = w} = 1 from Fintype.card_unique]
    rcases ih (n - 1) (by have : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr ⟨w⟩; omega) hcardW'
      (hF.induce W') (fun hbot' ↦ by
        have hadj' : (F.induce W').Adj ⟨x, hxw⟩ ⟨y₁, hy₁w⟩ := hxy₁
        rw [hbot'] at hadj'
        exact hadj') with
      ⟨a', b', hab', ha'u, hb'u⟩ | ⟨a', b', hab', ⟨z₀', haz₀', hz₀'b'⟩, ha's⟩
    · have hax : a'.1 ≠ x := fun h ↦ by
        obtain ⟨d', hxd', hdb'⟩ := hx_two b'
        have ha'eq : a' = ⟨x, hxw⟩ := Subtype.ext h
        exact hdb' (ha'u d' (ha'eq ▸ hxd'))
      have hbx : b'.1 ≠ x := fun h ↦ by
        obtain ⟨d', hxd', hda'⟩ := hx_two a'
        have hb'eq : b' = ⟨x, hxw⟩ := Subtype.ext h
        exact hda' (hb'u d' (hb'eq ▸ hxd'))
      exact Or.inl ⟨a'.1, b'.1, hab',
        fun z haz ↦ congrArg Subtype.val (ha'u ⟨z, fun h ↦ hax (hw_uniq a'.1 (h ▸ haz.symm))⟩ haz),
        fun z hbz ↦ congrArg Subtype.val (hb'u ⟨z, fun h ↦ hbx (hw_uniq b'.1 (h ▸ hbz.symm))⟩ hbz)⟩
    · refine Or.inr ⟨a'.1, b'.1, hab', ⟨z₀'.1, haz₀', fun h ↦ hz₀'b' (Subtype.ext h)⟩,
        fun z haz hzb u hzu ↦ ?_⟩
      by_cases hzw : z = w
      · exact (hw_uniq u (hzw ▸ hzu)).trans (hw_uniq a'.1 (hzw ▸ haz.symm)).symm
      have hz_leaf := ha's ⟨z, hzw⟩ haz (fun h ↦ hzb (congrArg Subtype.val h))
      have hzx : z ≠ x := fun h ↦ by
        obtain ⟨d', hxd', hda'⟩ := hx_two a'
        exact hda' (hz_leaf d' ((Subtype.ext h : (⟨z, hzw⟩ : W') = ⟨x, hxw⟩) ▸ hxd'))
      exact congrArg Subtype.val (hz_leaf ⟨u, fun h ↦ hzx (hw_uniq z (h ▸ hzu.symm))⟩ hzu)

/-- In an `F`-free graph for a balanced forest `F` on `2 * p` vertices (`2 ≤ p`) containing a
complete bipartite graph between `U` (`|U| = p - 1`) and `X` (`|X| ≥ 2p`), no vertex `u ∈ U` is
adjacent to a vertex `w ∉ U` of degree at least `p`. -/
theorem no_edge_between_U_and_highDeg {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) {p n : ℕ} (hp : 2 ≤ p) (hcard : Fintype.card W = 2 * p)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hfree : F.Free G)
    {U X : Finset (Fin n)} (hUcard : U.card = p - 1) (hXcard : 2 * p ≤ X.card)
    (hdisj : Disjoint U X) (hXadj : ∀ x ∈ X, ∀ u' ∈ U, G.Adj x u')
    {u w : Fin n} (huU : u ∈ U) (hwU : w ∉ U) (hwdeg : p ≤ G.degree w) : ¬ G.Adj u w := by
  classical
  intro hadj_uw
  have hF_ne_bot : F ≠ ⊥ := fun hbot ↦ by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    have h2 := (IsBalancedTree.even_card_and_two_le (hF.2 (F.connectedComponentMk v₀))).2
    have hnt : Nontrivial (F.connectedComponentMk v₀).supp :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, hdeg⟩ := (hF.2 (F.connectedComponentMk v₀)).1.exists_vert_degree_one_of_nontrivial
    obtain ⟨b, hab, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    exact absurd (hab : F.Adj a.1 b.1) (by simp [hbot])
  obtain ⟨c₀⟩ := hF.even_card_and_isBipartite.2
  have hex_color (x : W) : ∃ c : F.Coloring (Fin 2), c x = 0 := by
    by_cases hx0 : c₀ x = 0; · exact ⟨c₀, hx0⟩
    refine ⟨Coloring.mk (fun z ↦ 1 - c₀ z) fun {a b} hab h ↦ c₀.valid hab (by
      have ha := (c₀ a).isLt; have hb := (c₀ b).isLt
      have hv := congrArg Fin.val h; simp only [Fin.val_sub] at hv; ext; omega), ?_⟩
    have hx := (c₀ x).isLt
    have hx1 : (c₀ x).val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
    ext
    change (1 - c₀ x).val = 0
    rw [Fin.val_sub]
    simp
    omega
  have embed_via_support :
      ∀ (x y : W) (Lx : Finset W) (vx vy : Fin n) (N_used W_rem U_rem : Finset (Fin n)),
        F.Adj x y → (∀ z ∈ Lx, F.Adj x z ∧ z ≠ y ∧ ∀ a : W, F.Adj z a → a = x) →
        (∀ z : W, F.Adj x z → z ≠ y → z ∈ Lx) →
        ((∀ a : W, F.Adj y a → a = x) ∨ ∀ z ∈ W_rem, G.Adj z vy) →
        N_used.card = Lx.card → p - 1 ≤ W_rem.card → (p - 1) - Lx.card ≤ U_rem.card →
        vx ∉ W_rem → vy ∉ N_used ∪ U_rem → Disjoint N_used U_rem →
        Disjoint (insert vx W_rem) (insert vy (N_used ∪ U_rem)) →
        G.Adj vx vy → (∀ z ∈ N_used, G.Adj vx z) →
        (∀ z ∈ W_rem, ∀ u' ∈ U_rem, G.Adj z u') → False := by
    intro x y Lx vx vy N_used W_rem U_rem hxy hLx_prop hLx_all hy_opt hN_card hW_rem hU_rem
      hvxW hvyNU hNU hS01 hadj_vxy hN_adj hWU_adj
    obtain ⟨c, hcx⟩ := hex_color x
    obtain ⟨hC0, hC1⟩ := isBalancedForest_coloring_card_eq hF hcard c
    let C0 := Finset.univ.filter fun z ↦ c z = 0
    let C1 := Finset.univ.filter fun z ↦ c z = 1
    have hC1_eq (z : W) : z ∉ C0 ↔ z ∈ C1 := by simp [C0, C1, fin_two_ne_zero_iff]
    have hyC1 : y ∈ C1 := (hC1_eq y).mp fun hy0 ↦
      c.valid hxy (hcx.trans (Finset.mem_filter.mp hy0).2.symm)
    let embL := subsetEmb (le_of_eq hN_card.symm)
    let embW := subsetEmb (B := W_rem)
      (by rw [Finset.card_erase_of_mem (by simp [C0, hcx] : x ∈ C0), hC0]; omega)
    let embU := subsetEmb (B := U_rem) (by
      rw [Finset.card_sdiff_of_subset (fun z hz ↦ Finset.mem_erase.mpr ⟨(hLx_prop z hz).2.1,
        (hC1_eq z).mp fun hz0 ↦ c.valid (hLx_prop z hz).1 (hcx.trans
          (Finset.mem_filter.mp hz0).2.symm)⟩), Finset.card_erase_of_mem hyC1, hC1]; omega)
    let f : W → Fin n := fun z ↦ if hz0 : z ∈ C0 then
        if hzx : z = x then vx else (embW ⟨z, Finset.mem_erase.mpr ⟨hzx, hz0⟩⟩).1
      else if hzy : z = y then vy else if hzL : z ∈ Lx then (embL ⟨z, hzL⟩).1
      else (embU ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzy, (hC1_eq z).mp hz0⟩, hzL⟩⟩).1
    have hf0 {z : W} (hz : z ∈ C0) : f z ∈ insert vx W_rem := by
      simp only [f, hz, ↓reduceDIte]
      split_ifs
      exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (embW _).2]
    have hf1 {z : W} (hz : z ∉ C0) : f z ∈ insert vy (N_used ∪ U_rem) := by
      simp only [f, hz, ↓reduceDIte]
      split_ifs
      exacts [Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (embL _).2),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (embU _).2)]
    have hadj_C0_C1 {a' b' : W} (ha'0 : a' ∈ C0) (hb'1 : b' ∈ C1) (hab' : F.Adj a' b') :
        G.Adj (f a') (f b') := by
      have hb'0 : b' ∉ C0 := fun h ↦ ((hC1_eq b').mpr hb'1) h
      simp only [f, ha'0, hb'0, ↓reduceDIte]
      by_cases ha'x : a' = x
      · by_cases hb'y : b' = y
        · simp only [ha'x, hb'y, ↓reduceDIte]; exact hadj_vxy
        have hb'L : b' ∈ Lx := hLx_all b' (ha'x ▸ hab') hb'y
        simp only [ha'x, hb'y, hb'L, ↓reduceDIte]; exact hN_adj _ (embL _).2
      have hb'L : b' ∉ Lx := fun hb'L ↦ ha'x ((hLx_prop b' hb'L).2.2 a' hab'.symm)
      by_cases hb'y : b' = y
      · simp only [ha'x, hb'y, ↓reduceDIte]
        rcases hy_opt with hy_u | hy_w
        exacts [(ha'x (hy_u a' (hb'y ▸ hab'.symm))).elim, hy_w _ (embW _).2]
      simp only [ha'x, hb'y, hb'L, ↓reduceDIte]
      exact hWU_adj _ (embW _).2 _ (embU _).2
    refine hfree ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
    · by_cases ha0 : a ∈ C0
      · exact hadj_C0_C1 ha0 ((hC1_eq b).mp fun hb0 ↦ c.valid hab
          ((Finset.mem_filter.mp ha0).2.trans (Finset.mem_filter.mp hb0).2.symm)) hab
      have hb0 : b ∈ C0 := by
        by_contra hb0
        exact c.valid hab
          (((fin_two_ne_zero_iff (c a)).mp (by simpa [C0] using ha0)).trans
            ((fin_two_ne_zero_iff (c b)).mp (by simpa [C0] using hb0)).symm)
      exact (hadj_C0_C1 hb0 ((hC1_eq a).mp ha0) hab.symm).symm
    · change f a = f b at hab
      by_cases ha0 : a ∈ C0 <;> by_cases hb0 : b ∈ C0
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [ha, hb, ↓reduceDIte] at hab
        exacts [ha.trans hb.symm, (hvxW (hab ▸ (embW _).2)).elim,
          (hvxW (hab.symm ▸ (embW _).2)).elim,
          congrArg Subtype.val (embW.injective (Subtype.ext hab))]
      · exact (Finset.disjoint_left.mp hS01 (hf0 ha0) (hab ▸ hf1 hb0)).elim
      · exact (Finset.disjoint_left.mp hS01 (hf0 hb0) (hab.symm ▸ hf1 ha0)).elim
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        by_cases ha : a = y <;> by_cases hb : b = y <;>
          simp only [ha, hb, ↓reduceDIte] at hab <;> (try split_ifs at hab)
        exacts [ha.trans hb.symm, (hvyNU (hab ▸ Finset.mem_union_left _ (embL _).2)).elim,
          (hvyNU (hab ▸ Finset.mem_union_right _ (embU _).2)).elim,
          (hvyNU (hab.symm ▸ Finset.mem_union_left _ (embL _).2)).elim,
          (hvyNU (hab.symm ▸ Finset.mem_union_right _ (embU _).2)).elim,
          congrArg Subtype.val (embL.injective (Subtype.ext hab)),
          (Finset.disjoint_left.mp hNU (embL _).2 (hab ▸ (embU _).2)).elim,
          (Finset.disjoint_left.mp hNU (embL _).2 (hab.symm ▸ (embU _).2)).elim,
          congrArg Subtype.val (embU.injective (Subtype.ext hab))]
  have h_erase (S : Finset (Fin n)) (a : Fin n) : S.card - 1 ≤ (S.erase a).card := by
    by_cases ha : a ∈ S; · rw [Finset.card_erase_of_mem ha]
    rw [Finset.erase_eq_of_notMem ha]; omega
  obtain ⟨w₁, hw₁_mem⟩ := Finset.card_pos.mp (by
    have := Finset.card_le_card (Finset.inter_subset_right : (G.neighborFinset w) ∩ U ⊆ U)
    have := Finset.card_sdiff_add_card_inter (G.neighborFinset w) U
    rw [card_neighborFinset_eq_degree] at *; omega : 0 < ((G.neighborFinset w) \ U).card)
  obtain ⟨hw₁_nbr, hw₁U⟩ := Finset.mem_sdiff.mp hw₁_mem
  have hadj_ww₁ : G.Adj w w₁ := (mem_neighborFinset G w w₁).mp hw₁_nbr
  rcases exists_isolated_edge_or_support_vertex (Fintype.card W) rfl hF.1 hF_ne_bot with
    ⟨x, y, hxy, hx_uniq, hy_uniq⟩ | ⟨x, y, hxy, ⟨z₀, hxz₀, hz₀y⟩, hx_supp⟩
  · exact embed_via_support x y ∅ w w₁ ∅ ((X.erase w).erase w₁) U hxy (by simp)
      (fun z hxz hzy ↦ (hzy (hx_uniq z hxz)).elim) (Or.inl hy_uniq) rfl
      (by have := h_erase X w; have := h_erase (X.erase w) w₁; omega) (by omega)
      (by simp) (by simp [hw₁U]) (Finset.disjoint_empty_left _)
      (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.empty_union] at hz1 hz2
        rcases hz1 with rfl | ⟨hzw₁, _, hzX⟩ <;> rcases hz2 with rfl | hzU
        exacts [hadj_ww₁.ne rfl, hwU hzU, hzw₁ rfl, Finset.disjoint_left.mp hdisj hzU hzX])
      hadj_ww₁ (by simp)
      (fun z hzW u' hu' ↦ hXadj z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzW)) u' hu')
  · let Lx := (F.neighborFinset x).erase y
    have hLx_pos : 1 ≤ Lx.card := Finset.card_pos.mpr ⟨z₀,
      Finset.mem_erase.mpr ⟨hz₀y, (mem_neighborFinset F x z₀).mpr hxz₀⟩⟩
    have hLx_le : Lx.card ≤ p - 1 := by
      obtain ⟨cx, hcxx⟩ := hex_color x
      obtain ⟨_, hC1'⟩ := isBalancedForest_coloring_card_eq hF hcard cx
      refine (Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hz).1, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          (fin_two_ne_zero_iff (cx z)).mp fun h0 ↦ cx.valid ((mem_neighborFinset F x z).mp
            (Finset.mem_of_mem_erase hz)) (hcxx.trans h0.symm)⟩⟩).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          (fin_two_ne_zero_iff (cx y)).mp fun h0 ↦ cx.valid hxy (hcxx.trans h0.symm)⟩), hC1'])
    obtain ⟨N0, hN0_sub, hN0_card⟩ := Finset.exists_subset_card_eq (by
      have : p - 1 ≤ ((G.neighborFinset w).erase u).card := by
        rw [Finset.card_erase_of_mem ((mem_neighborFinset G w u).mpr hadj_uw.symm),
          card_neighborFinset_eq_degree]
        omega
      have := h_erase ((G.neighborFinset w).erase u) w₁
      omega : Lx.card - 1 ≤ (((G.neighborFinset w).erase u).erase w₁).card)
    let N_used := insert w₁ N0
    have hN_card_eq : N_used.card = Lx.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hN0_sub h)).1 rfl), hN0_card]
      omega
    have hu_not_N : u ∉ N_used := by
      intro huN
      rcases Finset.mem_insert.mp huN with rfl | hu0
      · exact hw₁U huU
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hN0_sub hu0)).2).1 rfl
    have hN_adj (z : Fin n) (hz : z ∈ N_used) : G.Adj w z := by
      rcases Finset.mem_insert.mp hz with rfl | hz0
      exacts [hadj_ww₁, (mem_neighborFinset G w z).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hN0_sub hz0)))]
    exact embed_via_support x y Lx w u N_used ((X.erase w) \ N_used) (U \ insert u N_used) hxy
      (fun z hz ↦ ⟨(mem_neighborFinset F x z).mp (Finset.mem_of_mem_erase hz),
        (Finset.mem_erase.mp hz).1, hx_supp z ((mem_neighborFinset F x z).mp
          (Finset.mem_of_mem_erase hz)) (Finset.mem_erase.mp hz).1⟩)
      (fun z hxz hzy ↦ Finset.mem_erase.mpr ⟨hzy, (mem_neighborFinset F x z).mpr hxz⟩)
      (Or.inr fun z hzW ↦ hXadj z (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hzW).1) u huU)
      hN_card_eq (by
          have := h_erase X w
          have := Finset.card_sdiff_add_card_inter (X.erase w) N_used
          have := Finset.card_le_card (Finset.inter_subset_right : (X.erase w) ∩ N_used ⊆ N_used)
          omega) (by
          have hsub : U ∩ insert u N_used ⊆ insert u N0 := fun z hz ↦ by
            rcases Finset.mem_inter.mp hz with ⟨hzU, hzins⟩
            rcases Finset.mem_insert.mp hzins with rfl | hzN; · exact Finset.mem_insert_self z N0
            rcases Finset.mem_insert.mp hzN with rfl | hz0
            exacts [(hw₁U hzU).elim, Finset.mem_insert_of_mem hz0]
          have := (Finset.card_le_card hsub).trans (Finset.card_insert_le u N0)
          have := Finset.card_sdiff_add_card_inter U (insert u N_used); omega)
      (by simp) (by simp [hu_not_N])
      (Finset.disjoint_left.mpr fun z hzN hzU ↦ (Finset.mem_sdiff.mp hzU).2 (by simp [hzN]))
      (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union]
          at hz1 hz2
        rcases hz1 with rfl | ⟨⟨_, hzX⟩, hzN⟩ <;> rcases hz2 with rfl | hzN2 | ⟨hzU, _⟩
        exacts [hwU huU, (hN_adj z hzN2).ne rfl, hwU hzU,
          Finset.disjoint_left.mp hdisj huU hzX, hzN hzN2, Finset.disjoint_left.mp hdisj hzU hzX])
      hadj_uw.symm hN_adj (fun z hzW u' hu' ↦ hXadj z
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hzW).1) u' (Finset.mem_sdiff.mp hu').1)

end Theorem8Helpers

end Papers.arxiv_2307_11983

end
