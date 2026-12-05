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

public import Papers.arxiv_2307_11983.BalancedForestPrelims

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Turán Number for Balanced Forests

This module proves the exact classical Turán number and extremal graph characterization for
$\{F, M_{s+1}\}$ when $F$ is a balanced forest on $2p \le 2s$ vertices (`2 ≤ p`), conditional on
the Erdős–Sós conjecture for connected components, together with an unconditional instantiation on
$F = M_2$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_11983.theorem8_balancedForest`
- `Papers.arxiv_2307_11983.theorem8_balancedForest_matchingTwo`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`, Section 4):
- Theorem 8 (`\label{thm2}`, `main.tex:261–266`; proof `main.tex:272–303`):
  `theorem8_balancedForest`, `theorem8_balancedForest_matchingTwo`.

## Formalization Notes

None in this module (the standing condition $2 \le p$ guards division by $p - 1$ in the parameter
bound $t \le (s - p + 1)/(p - 1)$ on `main.tex:265`, and the tree extremal characterization takes
`SimpleGraph.ErdosSosExtremalConjectureFor F` used at `main.tex:302`).
-/

public section

namespace Papers.arxiv_2307_11983

open Finset SimpleGraph

section Theorem8Main

private lemma isContained_of_isTree_of_clique_plus_pendant {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : F.IsTree) {p n : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card W = 2 * p) {G : SimpleGraph (Fin n)}
    {D : Finset (Fin n)} (hDcard : D.card = 2 * p - 1) (hDclq : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b)
    {v y : Fin n} (hvD : v ∈ D) (hyD : y ∉ D) (hadj_vy : G.Adj v y) : F ⊑ G := by
  classical
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ℓ, hdeg⟩ := hF.exists_vert_degree_one_of_nontrivial
  obtain ⟨r, hℓr, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hrℓ : r ≠ ℓ := hℓr.ne'
  let emb := subsetEmb (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrℓ, Finset.mem_univ r⟩),
      Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, hcard,
      Finset.card_erase_of_mem hvD, hDcard] :
      ((Finset.univ.erase ℓ).erase r).card ≤ (D.erase v).card)
  let f : W → Fin n := fun z ↦ if hz : z = ℓ then y else if hzr : z = r then v
    else (emb ⟨z, Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩⟩⟩).1
  have hf_memD {z : W} (hz : z ≠ ℓ) : f z ∈ D := by
    by_cases hzr : z = r
    · subst hzr; simp only [f, hrℓ, ↓reduceDIte]; exact hvD
    · simp only [f, hz, hzr, ↓reduceDIte]; exact Finset.mem_of_mem_erase (emb _).2
  have hfinj : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
    · exact ha.trans hb.symm
    · have h1 : f a = y := by simp only [f, ha, ↓reduceDIte]
      exact (hyD (h1 ▸ hab ▸ hf_memD hb)).elim
    · have h1 : f b = y := by simp only [f, hb, ↓reduceDIte]
      exact (hyD (h1 ▸ hab.symm ▸ hf_memD ha)).elim
    · by_cases har : a = r <;> by_cases hbr : b = r
      · exact har.trans hbr.symm
      · subst har; simp only [f, hrℓ, hb, hbr, ↓reduceDIte] at hab
        exact ((Finset.mem_erase.mp (emb _).2).1 hab.symm).elim
      · subst hbr; simp only [f, hrℓ, ha, har, ↓reduceDIte] at hab
        exact ((Finset.mem_erase.mp (emb _).2).1 hab).elim
      · simp only [f, ha, hb, har, hbr, ↓reduceDIte] at hab
        exact congrArg Subtype.val (emb.injective (Subtype.ext hab))
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hfinj⟩⟩
  by_cases ha : a = ℓ
  · subst ha; rw [huniq b hab]; simp only [f, hrℓ, ↓reduceDIte]; exact hadj_vy.symm
  · by_cases hb : b = ℓ
    · subst hb; rw [huniq a hab.symm]; simp only [f, hrℓ, ↓reduceDIte]; exact hadj_vy
    · exact hDclq _ (hf_memD ha) _ (hf_memD hb) (fun h ↦ hab.ne (hfinj h))

private lemma iso_joinEmptyGraph_of_partition {p n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {U : Finset (Fin n)} (hUcard : U.card = p - 1)
    (hU_nbr : ∀ y : Fin n, y ∉ U → G.neighborFinset y = U) :
    ∃ H : SimpleGraph (Fin (p - 1)), Nonempty (G ≃g joinEmptyGraph H n) := by
  classical
  let eU : Fin (p - 1) ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
  let eW : Fin (n - (p - 1)) ≃ (Finset.univ \ U : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin, hUcard])).symm
  have heW_notU (b) : (eW b).1 ∉ U := (Finset.mem_sdiff.mp (eW b).2).2
  refine ⟨G.comap fun a ↦ (eU a).1, ⟨SimpleGraph.Iso.symm
    { toFun := fun | Sum.inl a => (eU a).1 | Sum.inr b => (eW b).1
      invFun := fun x ↦ if hx : x ∈ U then Sum.inl (eU.symm ⟨x, hx⟩)
        else Sum.inr (eW.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      left_inv := fun | Sum.inl a => by simp [(eU a).2] | Sum.inr b => by simp [heW_notU b]
      right_inv := fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]
      map_rel_iff' := @fun z₁ z₂ ↦ by
        rcases z₁ with a | a <;> rcases z₂ with b | b
        · exact Iff.rfl
        · simp [((mem_neighborFinset G _ _).mp
            (by rw [hU_nbr _ (heW_notU b)]; exact (eU a).2)).symm]
        · simp [(mem_neighborFinset G _ _).mp (by rw [hU_nbr _ (heW_notU a)]; exact (eU b).2)]
        · simp only [joinEmptyGraph_adj_inr, iff_false]
          intro h
          have hmem : (eW b).1 ∈ G.neighborFinset (eW a).1 := (mem_neighborFinset G _ _).mpr h
          rw [hU_nbr _ (heW_notU a)] at hmem
          exact heW_notU b hmem }⟩⟩

private lemma iso_treeExtremalGraph_of_partition {p n t : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {U W_new W'_new : Finset (Fin n)}
    (hUcard : U.card = p - 1) (hW'_card : W'_new.card = t * (2 * p - 1))
    (hdisjUW' : Disjoint U W'_new) (hW_eq : W_new = (Finset.univ \ U) \ W'_new)
    (hW_nbr : ∀ y ∈ W_new, G.neighborFinset y = U) (hno_UW' : ∀ u ∈ U, ∀ v ∈ W'_new, ¬ G.Adj u v)
    (ht : Nat.card (G.induce (W'_new : Set (Fin n))).ConnectedComponent = t)
    (hD_card : ∀ D : (G.induce (W'_new : Set (Fin n))).ConnectedComponent,
      Fintype.card D.supp = 2 * p - 1)
    (hD_clq : ∀ D : (G.induce (W'_new : Set (Fin n))).ConnectedComponent,
      ∀ a b : D.supp, a ≠ b → ((G.induce (W'_new : Set (Fin n))).induce D.supp).Adj a b) :
    ∃ H : SimpleGraph (Fin (p - 1)), Nonempty (G ≃g treeExtremalGraph H n t) := by
  classical
  let G_W' := G.induce (W'_new : Set (Fin n))
  let eU : Fin (p - 1) ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
  let eW : Fin (n - t * (2 * p - 1) - (p - 1)) ≃ W_new := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hW_eq, Finset.card_sdiff_of_subset fun v hv ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, fun h ↦ Finset.disjoint_left.mp hdisjUW' h hv⟩,
      Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
      hUcard, hW'_card]
    omega)).symm
  let eComp : G_W'.ConnectedComponent ≃ Fin t :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact ht)
  let eD : ∀ D : G_W'.ConnectedComponent, D.supp ≃ Fin (2 * p - 1) :=
    fun D ↦ Fintype.equivFinOfCardEq (hD_card D)
  have hcomp_eval : ∀ (D : G_W'.ConnectedComponent) (j : Fin (2 * p - 1)),
      eD (G_W'.connectedComponentMk ((eD D).symm j).1) ⟨((eD D).symm j).1, rfl⟩ = j := by
    intro D j
    let x := ((eD D).symm j).1
    have hD : G_W'.connectedComponentMk x = D := ((eD D).symm j).2
    have haux : ∀ (D' : G_W'.ConnectedComponent) (h : G_W'.connectedComponentMk x = D')
        (y : D'.supp), y.1 = x → eD (G_W'.connectedComponentMk x) ⟨x, rfl⟩ = eD D' y := by
      rintro D' rfl ⟨y, hy⟩ rfl; rfl
    rw [haux D hD ((eD D).symm j) rfl, Equiv.apply_symm_apply]
  let eW' : (Fin t × Fin (2 * p - 1)) ≃ W'_new :=
    { toFun := fun q ↦ ((eD (eComp.symm q.1)).symm q.2).1
      invFun := fun x ↦
        (eComp (G_W'.connectedComponentMk x), eD (G_W'.connectedComponentMk x) ⟨x, rfl⟩)
      left_inv := fun ⟨i, j⟩ ↦ by
        have hcomp : G_W'.connectedComponentMk ((eD (eComp.symm i)).symm j).1 = eComp.symm i :=
          ((eD (eComp.symm i)).symm j).2
        refine Prod.ext (by dsimp only; rw [hcomp]; exact eComp.apply_symm_apply i) ?_
        exact hcomp_eval (eComp.symm i) j
      right_inv := fun x ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val ((eD (G_W'.connectedComponentMk x)).symm_apply_apply ⟨x, rfl⟩) }
  have heW'_comp (q : Fin t × Fin (2 * p - 1)) :
      G_W'.connectedComponentMk (eW' q) = eComp.symm q.1 := ((eD (eComp.symm q.1)).symm q.2).2
  have hdisjUW : Disjoint U W_new := Finset.disjoint_left.mpr fun x hxU hxW ↦ by
    rw [hW_eq] at hxW
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxW).1).2 hxU
  have hUW_adj (a b) : G.Adj (eU a).1 (eW b).1 :=
    ((mem_neighborFinset G _ _).mp (by rw [hW_nbr _ (eW b).2]; exact (eU a).2)).symm
  have hno_WW' (y) (hy : y ∈ W_new) (v) (hv : v ∈ W'_new) : ¬ G.Adj y v := fun hadj ↦
    Finset.disjoint_left.mp hdisjUW' (hW_nbr y hy ▸ (mem_neighborFinset G y v).mpr hadj) hv
  refine ⟨G.comap fun a ↦ (eU a).1, ⟨SimpleGraph.Iso.symm
    { toFun := fun
        | Sum.inl (Sum.inl a) => (eU a).1
        | Sum.inl (Sum.inr b) => (eW b).1
        | Sum.inr q => (eW' q).1
      invFun := fun x ↦ if hxU : x ∈ U then Sum.inl (Sum.inl (eU.symm ⟨x, hxU⟩))
        else if hxW' : x ∈ W'_new then Sum.inr (eW'.symm ⟨x, hxW'⟩)
        else Sum.inl (Sum.inr (eW.symm ⟨x, by
          rw [hW_eq]
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hxW'⟩⟩))
      left_inv := fun
        | Sum.inl (Sum.inl a) => by simp [(eU a).2]
        | Sum.inl (Sum.inr b) => by
          have hb : (eW b).1 ∈ (Finset.univ \ U) \ W'_new := hW_eq ▸ (eW b).2
          have hbU : (eW b).1 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
          have hbW' : (eW b).1 ∉ W'_new := (Finset.mem_sdiff.mp hb).2
          simp [hbU, hbW']
        | Sum.inr q => by
          have hqU : (eW' q).1 ∉ U := fun h ↦ Finset.disjoint_left.mp hdisjUW' h (eW' q).2
          simp [hqU, (eW' q).2]
      right_inv := fun x ↦ by
        by_cases hxU : x ∈ U <;> by_cases hxW' : x ∈ W'_new <;> simp [hxU, hxW']
      map_rel_iff' := @fun z₁ z₂ ↦ by
        rcases z₁ with (a₁ | b₁) | q₁ <;> rcases z₂ with (a₂ | b₂) | q₂
        · change G.Adj (eU a₁).1 (eU a₂).1 ↔ (treeExtremalGraph _ n t).Adj _ _
          rw [treeExtremalGraph_def]; rfl
        · rw [treeExtremalGraph_def]; simp [hUW_adj a₁ b₂]
        · rw [treeExtremalGraph_def]
          exact ⟨fun h ↦ (hno_UW' _ (eU a₁).2 _ (eW' q₂).2 h).elim, by simp⟩
        · rw [treeExtremalGraph_def]; simp [(hUW_adj a₂ b₁).symm]
        · rw [treeExtremalGraph_def]
          simp only [SimpleGraph.sum_adj_inl, joinEmptyGraph_adj_inr, iff_false]
          intro h
          have hmem : (eW b₂).1 ∈ G.neighborFinset (eW b₁).1 := (mem_neighborFinset G _ _).mpr h
          rw [hW_nbr _ (eW b₁).2] at hmem
          exact Finset.disjoint_left.mp hdisjUW hmem (eW b₂).2
        · rw [treeExtremalGraph_def]
          exact ⟨fun h ↦ (hno_WW' _ (eW b₁).2 _ (eW' q₂).2 h).elim, by simp⟩
        · rw [treeExtremalGraph_def]
          exact ⟨fun h ↦ (hno_UW' _ (eU a₂).2 _ (eW' q₁).2 h.symm).elim, by simp⟩
        · rw [treeExtremalGraph_def]
          exact ⟨fun h ↦ (hno_WW' _ (eW b₂).2 _ (eW' q₁).2 h.symm).elim, by simp⟩
        · rw [treeExtremalGraph_def]
          change G.Adj (eW' q₁).1 (eW' q₂).1 ↔
            (SimpleGraph.uniformDisjointCliques t (2 * p - 1)).Adj q₁ q₂
          rw [SimpleGraph.uniformDisjointCliques_adj]
          refine ⟨fun hadj ↦ ?_, fun ⟨hq1, hq2⟩ ↦ ?_⟩
          · have hadj' : G_W'.Adj (eW' q₁) (eW' q₂) := hadj
            have hcomp_eq : q₁.1 = q₂.1 :=
              eComp.symm.injective ((heW'_comp q₁).symm.trans
                ((ConnectedComponent.sound hadj'.reachable).trans (heW'_comp q₂)))
            refine ⟨hcomp_eq, fun h2 ↦ hadj.ne (congrArg (fun q ↦ (eW' q).1)
              (Prod.ext hcomp_eq h2))⟩
          · exact hD_clq (G_W'.connectedComponentMk (eW' q₁)) ⟨eW' q₁, rfl⟩
              ⟨eW' q₂, ((heW'_comp q₁).trans
                ((congrArg eComp.symm hq1).trans (heW'_comp q₂).symm)).symm⟩
              fun h ↦ hq2 (congrArg Prod.snd (eW'.injective (congrArg Subtype.val h))) }⟩⟩

private lemma hasMatchingOfSize_treeExtremalGraph {p n t : ℕ} (H : SimpleGraph (Fin (p - 1)))
    (hp : 2 ≤ p) (hn : 2 * (p - 1) + t * (2 * p - 1) ≤ n) :
    (treeExtremalGraph H n t).HasMatchingOfSize ((p - 1) + t * (p - 1)) := by
  let V_ext :=
    (Fin (p - 1) ⊕ Fin (n - t * (2 * p - 1) - (p - 1))) ⊕ (Fin t × Fin (2 * p - 1))
  let f_edge : Fin (p - 1) ⊕ (Fin t × Fin (p - 1)) → Sym2 V_ext :=
    fun
      | Sum.inl i => s(Sum.inl (Sum.inl i), Sum.inl (Sum.inr ⟨i.1, by have := i.isLt; omega⟩))
      | Sum.inr q => s(Sum.inr (q.1, ⟨2 * q.2.1, by have := q.2.isLt; omega⟩),
                       Sum.inr (q.1, ⟨2 * q.2.1 + 1, by have := q.2.isLt; omega⟩))
  have hf_disj : ∀ a b, a ≠ b → Disjoint (f_edge a : Set V_ext) (f_edge b : Set V_ext) :=
    fun a b hab ↦ Set.disjoint_left.mpr fun x hxa hxb ↦ hab <| by
      rcases a with i | ⟨c₁, j₁⟩ <;> rcases b with j | ⟨c₂, j₂⟩ <;>
        simp only [f_edge, SetLike.mem_coe, Sym2.mem_iff] at hxa hxb <;>
        rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;>
        have h := h1.symm.trans h2
      · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
      · cases Sum.inl_injective h
      · cases Sum.inl_injective h
      · have h' := Sum.inr_injective (Sum.inl_injective h)
        exact congrArg Sum.inl (Fin.ext (Fin.mk.inj h'))
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · obtain ⟨rfl, h3⟩ := Prod.mk.inj (Sum.inr_injective h)
        have hv : 2 * j₁.1 = 2 * j₂.1 := congrArg Fin.val h3
        exact congrArg Sum.inr (Prod.ext rfl (Fin.ext
          (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hv)))
      · obtain ⟨_, h3⟩ := Prod.mk.inj (Sum.inr_injective h)
        have hv : 2 * j₁.1 = 2 * j₂.1 + 1 := congrArg Fin.val h3
        omega
      · obtain ⟨_, h3⟩ := Prod.mk.inj (Sum.inr_injective h)
        have hv : 2 * j₁.1 + 1 = 2 * j₂.1 := congrArg Fin.val h3
        omega
      · obtain ⟨rfl, h3⟩ := Prod.mk.inj (Sum.inr_injective h)
        have hv : 2 * j₁.1 + 1 = 2 * j₂.1 + 1 := congrArg Fin.val h3
        exact congrArg Sum.inr (Prod.ext rfl (Fin.ext
          (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.succ.inj hv))))
  have hf_inj : Function.Injective f_edge := fun a b h ↦ by
    by_contra hab
    exact Set.disjoint_left.mp (hf_disj a b hab)
      (Sym2.out_fst_mem (f_edge a)) (h ▸ Sym2.out_fst_mem (f_edge a))
  let emb : (Fin (p - 1) ⊕ (Fin t × Fin (p - 1))) ↪ _ := ⟨f_edge, hf_inj⟩
  refine ⟨Finset.univ.map emb, ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, -, rfl⟩
    cases a with
    | inl i =>
      change (treeExtremalGraph H n t).Adj (Sum.inl (Sum.inl i)) _
      rw [treeExtremalGraph_def]
      exact trivial
    | inr q =>
      change (treeExtremalGraph H n t).Adj (Sum.inr _) (Sum.inr _)
      rw [treeExtremalGraph_def, SimpleGraph.sum_adj_inr, SimpleGraph.uniformDisjointCliques_adj]
      exact ⟨rfl, fun h ↦ by have hv : 2 * q.2.1 = 2 * q.2.1 + 1 := congrArg Fin.val h; omega⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨a, -, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨b, -, rfl⟩
    exact hf_disj a b (fun h ↦ hne (congrArg emb h))
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]

/-- Let `F` be a balanced forest on `2 * p` vertices (`2 ≤ p ≤ s`) whose connected components
satisfy `SimpleGraph.ErdosSosConjectureFor`. For all sufficiently large `n`:
1. $\mathrm{ex}(n, \{F, M_{s+1}\}) = (p - 1)(n - p + 1) + \mathrm{ex}(p - 1, \mathcal{F}[p - 1])$;
2. if `F` has at least two connected components, every extremal graph is isomorphic to
   $G(n, p - 1, H)$ for an $\mathcal{F}[p - 1]$-free graph $H$ on $p - 1$ vertices;
3. if `F` is connected and satisfies `SimpleGraph.ErdosSosExtremalConjectureFor F`, every extremal
   graph is isomorphic to $G(n - t(2p - 1), p - 1, H) \cup t K_{2p - 1}$ with
   $t(p - 1) \le s - p + 1$.
-/
theorem theorem8_balancedForest {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : IsBalancedForest F) {p s : ℕ} (hp : 2 ≤ p) (hps : p ≤ s) (hcard : Fintype.card W = 2 * p)
    (hES : ∀ C : F.ConnectedComponent, ∀ [Fintype C.supp],
      SimpleGraph.ErdosSosConjectureFor (F.induce C.supp)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2))
        {toFinGraph F, matchingGraph (s + 1)} =
        (p - 1) * (n - p + 1) + familyExtremalNumber (p - 1) (coveringFamily F (p - 1)) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G → #G.edgeFinset =
          (p - 1) * (n - p + 1) + familyExtremalNumber (p - 1) (coveringFamily F (p - 1)) →
        (2 ≤ Nat.card F.ConnectedComponent → ∃ H : SimpleGraph (Fin (p - 1)),
            IsFamilyFree (coveringFamily F (p - 1)) H ∧ Nonempty (G ≃g joinEmptyGraph H n)) ∧
        (F.Connected → SimpleGraph.ErdosSosExtremalConjectureFor F →
          ∃ (t : ℕ) (H : SimpleGraph (Fin (p - 1))),
            t * (p - 1) ≤ s - p + 1 ∧ (p - 1) + t * (2 * p - 1) ≤ n ∧
            IsFamilyFree (coveringFamily F (p - 1)) H ∧
            Nonempty (G ≃g treeExtremalGraph H n t)) := by
  classical
  let exF := familyExtremalNumber (p - 1) (coveringFamily F (p - 1))
  let N₀ := (2 * s) * (2 * s) + 2 * s * (p * (2 * s).choose p) +
    2 * s * (2 * s).choose (p - 1) + (p - 1) * (p - 1) + 2 * p + 2 * s + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hlb : (p - 1) * (n - p + 1) + exF ≤
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2))
        {toFinGraph F, matchingGraph (s + 1)} := by
    obtain ⟨H₀, hH₀_free, hH₀_copy⟩ := exists_isFamilyFree_copyCount_eq
      (H := (⊤ : SimpleGraph (Fin 2))) ⟨⊥, isFamilyFree_coveringFamily_bot hF hp hcard⟩
    rw [copyCount_top_fin_two] at hH₀_copy
    have hcardJ : #(joinEmptyGraph H₀ n).edgeFinset = (p - 1) * (n - p + 1) + exF := by
      rw [card_edgeFinset_joinEmptyGraph, hH₀_copy, show n - (p - 1) = n - p + 1 by omega]
      change exF + (p - 1) * (n - p + 1) = (p - 1) * (n - p + 1) + exF
      ring
    rw [← hcardJ]
    exact card_edgeFinset_le_familyExtremalNumber
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      ((isFamilyFree_pair _ _ _).mpr ⟨(free_congr (toFinGraphIso F) .refl).mp
        (isFamilyFree_coveringFamily_imp_free_joinEmptyGraph hH₀_free n),
        (matchingGraph_free_iff (joinEmptyGraph H₀ n) (s + 1)).mpr fun hm ↦
          not_hasMatchingOfSize_joinEmptyGraph H₀ n (hm.mono_size (by omega))⟩)
  have hub_and_char : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsFamilyFree {toFinGraph F, matchingGraph (s + 1)} G →
      (p - 1) * (n - p + 1) + exF ≤ #G.edgeFinset → #G.edgeFinset ≤ (p - 1) * (n - p + 1) + exF ∧
      (#G.edgeFinset = (p - 1) * (n - p + 1) + exF → (2 ≤ Nat.card F.ConnectedComponent →
          ∃ H : SimpleGraph (Fin (p - 1)),
            IsFamilyFree (coveringFamily F (p - 1)) H ∧ Nonempty (G ≃g joinEmptyGraph H n)) ∧
        (F.Connected → SimpleGraph.ErdosSosExtremalConjectureFor F →
          ∃ (t : ℕ) (H : SimpleGraph (Fin (p - 1))),
            t * (p - 1) ≤ s - p + 1 ∧ (p - 1) + t * (2 * p - 1) ≤ n ∧
            IsFamilyFree (coveringFamily F (p - 1)) H ∧
            Nonempty (G ≃g treeExtremalGraph H n t))) := by
    intro G _ hfree hedges_lb
    have hfreeF : F.Free G := (free_congr (toFinGraphIso F) .refl).mpr (hfree _ (by simp))
    obtain ⟨U, X, hUcard, hXcard, hdisjUX, hXnbr⟩ := exists_common_neighborhood_twin_set
      hF hp hcard hfree (by omega) (by omega)
    obtain ⟨G', _, hedges', hfree', hXnbr', hdone', hU_eq', hpres', heq_case'⟩ :=
      exists_iterated_shifted_graph hp hps hcard hUcard hXcard hdisjUX
        (n - (Finset.univ.filter fun v ↦ v ∉ U ∧ G.neighborFinset v = U).card) G rfl hfree hXnbr
    have hfreeF' : F.Free G' := (free_congr (toFinGraphIso F) .refl).mpr (hfree' _ (by simp))
    let W_new := Finset.univ.filter fun v ↦ v ∉ U ∧ G'.neighborFinset v = U
    let W'_new := Finset.univ.filter fun v ↦ v ∉ U ∧ G'.neighborFinset v ≠ U
    have hW_new_ge : 2 * p ≤ W_new.card := by
      have := hXcard ▸ Finset.card_le_card (s := X) (t := W_new) fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, fun h ↦ Finset.disjoint_left.mp hdisjUX h hx, hXnbr' x hx⟩
      omega
    have hno_UW' : ∀ u ∈ U, ∀ v ∈ W'_new, ¬ G'.Adj u v := fun u huU v hvW' hadj ↦ by
      rcases Finset.mem_filter.mp hvW' with ⟨_, hvU, hvnbr⟩
      exact no_edge_between_U_and_highDeg hF hp hcard hfreeF' hUcard hW_new_ge
        (Finset.disjoint_left.mpr fun _ hxU hxW ↦ (Finset.mem_filter.mp hxW).2.1 hxU)
        (fun x hxW u' hu' ↦ (mem_neighborFinset G' x u').mp ((Finset.mem_filter.mp hxW).2.2 ▸ hu'))
        huU hvU (by by_contra hlt; exact hvnbr (hdone' v hvU (by omega))) hadj
    have hdisjUW' : Disjoint U W'_new :=
      Finset.disjoint_left.mpr fun _ hu hw ↦ (Finset.mem_filter.mp hw).2.1 hu
    have hdisjWW' : Disjoint W_new W'_new := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hW_part : W_new.card + W'_new.card = n - p + 1 := by
      have hunion : W_new ∪ W'_new = Finset.univ \ U := by ext v; simp [W_new, W'_new]; tauto
      rw [← Finset.card_union_of_disjoint hdisjWW', hunion,
        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hUcard]
      omega
    let G_U := G'.induce (U : Set (Fin n))
    let G_W' := G'.induce (W'_new : Set (Fin n))
    have hG_U_le : #G_U.edgeFinset ≤ exF := by
      let eU : Fin (p - 1) ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
      have hcard_eq : #(G_U.comap eU).edgeFinset = #G_U.edgeFinset :=
        Finset.card_bij (fun e _ ↦ Sym2.map eU e)
          (fun e he ↦ by
            induction e using Sym2.ind
            simp only [SetLike.coe_sort_coe, Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢
            exact he)
          (fun _ _ _ _ h ↦ Sym2.map.injective eU.injective h)
          (fun e he ↦ by
            induction e using Sym2.ind with | _ a b =>
            exact ⟨s(eU.symm a, eU.symm b), mem_edgeFinset.mpr (by
              change G_U.Adj (eU (eU.symm a)) (eU (eU.symm b)); simpa using mem_edgeFinset.mp he),
              by simp⟩)
      rw [← hcard_eq]
      refine card_edgeFinset_le_familyExtremalNumber (Fintype.card_fin _)
        (free_joinEmptyGraph_imp_isFamilyFree_coveringFamily (n := (p - 1) + 2 * s) (by omega)
          fun ⟨f⟩ ↦ ?_)
      let eX : Fin ((p - 1) + 2 * s - (p - 1)) ≃ X :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXcard]; omega)).symm
      let embFun : Fin (p - 1) ⊕ Fin ((p - 1) + 2 * s - (p - 1)) → Fin n := fun
        | Sum.inl a => (eU a).1
        | Sum.inr b => (eX b).1
      let emb : (Fin (p - 1) ⊕ Fin ((p - 1) + 2 * s - (p - 1))) ↪ Fin n :=
        ⟨embFun, fun z₁ z₂ h ↦ by
          rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂ <;> dsimp only [embFun] at h
          exacts [congrArg Sum.inl (eU.injective (Subtype.ext h)),
            (Finset.disjoint_left.mp hdisjUX (eU a₁).2 (h ▸ (eX b₂).2)).elim,
            (Finset.disjoint_left.mp hdisjUX (eU a₂).2 (h.symm ▸ (eX b₁).2)).elim,
            congrArg Sum.inr (eX.injective (Subtype.ext h))]⟩
      refine hfreeF' ⟨⟨⟨emb ∘ f, fun {u v} huv ↦ ?_⟩, emb.injective.comp f.injective⟩⟩
      have hadj := f.toHom.map_adj huv
      change (joinEmptyGraph (G_U.comap eU) ((p - 1) + 2 * s)).Adj (f u) (f v) at hadj
      cases hfu : f u with
      | inl a =>
        cases hfv : f v with
        | inl b =>
          rw [hfu, hfv] at hadj
          change G'.Adj (embFun (f u)) (embFun (f v))
          rw [hfu, hfv]
          exact hadj
        | inr b =>
          change G'.Adj (embFun (f u)) (embFun (f v))
          rw [hfu, hfv]
          exact ((mem_neighborFinset G' _ _).mp
            (by rw [hXnbr' _ (eX b).2]; exact (eU a).2)).symm
      | inr a =>
        cases hfv : f v with
        | inl b =>
          change G'.Adj (embFun (f u)) (embFun (f v))
          rw [hfu, hfv]
          exact (mem_neighborFinset G' _ _).mp (by rw [hXnbr' _ (eX a).2]; exact (eU b).2)
        | inr b =>
          rw [hfu, hfv] at hadj
          exact hadj.elim
    have hT_free : ∀ C : F.ConnectedComponent, (F.induce C.supp).Free G_W' := fun C ⟨f⟩ ↦ by
      obtain ⟨c⟩ := hF.even_card_and_isBipartite.2
      obtain ⟨hF0, hF1⟩ := isBalancedForest_coloring_card_eq hF hcard c
      have hC_ge : 1 ≤ (Finset.univ.filter fun w : W ↦ w ∈ C.supp ∧ c w = 0).card ∧
          1 ≤ (Finset.univ.filter fun w : W ↦ w ∈ C.supp ∧ c w = 1).card := by
        let cC : (F.induce C.supp).Coloring (Fin 2) :=
          Coloring.mk (fun x ↦ c x.1) fun {x y} hxy ↦ c.valid hxy
        have hhalf := (hF.2 C).card_colorClass_eq_half cC
        have h2 := (hF.2 C).even_card_and_two_le.2
        have hcardC (k : Fin 2) :
            (Finset.univ.filter fun w : W ↦ w ∈ C.supp ∧ c w = k).card =
              (Finset.univ.filter fun x : C.supp ↦ cC x = k).card :=
          Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2.1⟩)
            (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
        rw [hcardC 0, hcardC 1, hhalf.1, hhalf.2]
        omega
      have hA_le (k : Fin 2) :
          (Finset.univ.filter fun w : W ↦ w ∉ C.supp ∧ c w = k).card ≤ p - 1 := by
        have hsum : (Finset.univ.filter fun w : W ↦ w ∉ C.supp ∧ c w = k).card +
            (Finset.univ.filter fun w : W ↦ w ∈ C.supp ∧ c w = k).card =
            (Finset.univ.filter fun w : W ↦ c w = k).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 ↦
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
          congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> omega
      let emb0 := subsetEmb (hUcard ▸ hA_le 0)
      let emb1 := subsetEmb (by have := hA_le 1; omega :
        (Finset.univ.filter fun w : W ↦ w ∉ C.supp ∧ c w = 1).card ≤ X.card)
      let g : W → Fin n := fun w ↦ if hw : w ∈ C.supp then (f ⟨w, hw⟩).1
        else if hc0 : c w = 0 then (emb0 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hc0⟩⟩).1
        else (emb1 ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, hw, (fin_two_ne_zero_iff (c w)).mp hc0⟩⟩).1
      have hdisjW'X : Disjoint W'_new X :=
        Finset.disjoint_left.mpr fun v hvW' hvX ↦ (Finset.mem_filter.mp hvW').2.2 (hXnbr' v hvX)
      refine hfreeF' ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
      · by_cases ha : a ∈ C.supp
        · have hb : b ∈ C.supp := (ConnectedComponent.sound hab.symm.reachable).trans ha
          simp only [g, ha, hb, ↓reduceDIte]; exact f.toHom.map_adj hab
        have hb : b ∉ C.supp := fun hb ↦ ha ((ConnectedComponent.sound hab.reachable).trans hb)
        simp only [g, ha, hb, ↓reduceDIte]
        by_cases hca : c a = 0
        · have hcb : c b ≠ 0 := fun hcb ↦ c.valid hab (hca.trans hcb.symm)
          simp only [hca, hcb, ↓reduceDIte]
          exact ((mem_neighborFinset G' _ _).mp
            (by rw [hXnbr' _ (emb1 _).2]; exact (emb0 _).2)).symm
        have hcb : c b = 0 := by
          by_contra hcb
          exact c.valid hab
            (((fin_two_ne_zero_iff (c a)).mp hca).trans ((fin_two_ne_zero_iff (c b)).mp hcb).symm)
        simp only [hca, hcb, ↓reduceDIte]
        exact (mem_neighborFinset G' _ _).mp (by rw [hXnbr' _ (emb1 _).2]; exact (emb0 _).2)
      · change g a = g b at hab
        by_cases ha : a ∈ C.supp <;> by_cases hb : b ∈ C.supp <;>
          simp only [g, ha, hb, ↓reduceDIte] at hab
        · exact congrArg Subtype.val (f.injective (Subtype.ext hab))
        · split_ifs at hab
          exacts [(Finset.disjoint_left.mp hdisjUW' (emb0 _).2 (hab ▸ (f _).2)).elim,
            (Finset.disjoint_left.mp hdisjW'X (f _).2 (hab ▸ (emb1 _).2)).elim]
        · split_ifs at hab
          exacts [(Finset.disjoint_left.mp hdisjUW' (emb0 _).2 (hab.symm ▸ (f _).2)).elim,
            (Finset.disjoint_left.mp hdisjW'X (f _).2 (hab.symm ▸ (emb1 _).2)).elim]
        · split_ifs at hab with hca hcb hcb
          exacts [congrArg Subtype.val (emb0.injective (Subtype.ext hab)),
            (Finset.disjoint_left.mp hdisjUX (emb0 _).2 (hab ▸ (emb1 _).2)).elim,
            (Finset.disjoint_left.mp hdisjUX (emb0 _).2 (hab.symm ▸ (emb1 _).2)).elim,
            congrArg Subtype.val (emb1.injective (Subtype.ext hab))]
    have hC_bound : ∀ C : F.ConnectedComponent,
        2 * #G_W'.edgeFinset ≤ (Fintype.card C.supp - 2) * W'_new.card := fun C ↦ by
      by_contra hgt
      push Not at hgt
      rw [← Fintype.card_coe W'_new] at hgt
      exact hT_free C (@SimpleGraph.ErdosSosConjectureFor.isContained _ _ _ _ _ (hES C) (hF.2 C).1
        (IsBalancedTree.even_card_and_two_le (hF.2 C)).2 G_W' _ hgt)
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    let C₀ := F.connectedComponentMk v₀
    have hG_W'_le : #G_W'.edgeFinset ≤ (p - 1) * W'_new.card := by
      have := (IsBalancedTree.even_card_and_two_le (hF.2 C₀)).2
      have : Fintype.card C₀.supp ≤ 2 * p := hcard ▸ Fintype.card_subtype_le (fun w ↦ w ∈ C₀.supp)
      have := hC_bound C₀
      have : (Fintype.card C₀.supp - 2) * W'_new.card ≤ 2 * ((p - 1) * W'_new.card) :=
        (Nat.mul_le_mul_right W'_new.card
          (show Fintype.card C₀.supp - 2 ≤ 2 * (p - 1) by omega)).trans_eq (by ring)
      omega
    have hG'_edges :
        #G'.edgeFinset = #G_U.edgeFinset + (p - 1) * W_new.card + #G_W'.edgeFinset := by
      have h1 := G'.sum_degrees_eq_twice_card_edges
      have hsum_all : ∑ v : Fin n, G'.degree v =
          ∑ u ∈ U, G'.degree u + ∑ w ∈ W_new, G'.degree w + ∑ v ∈ W'_new, G'.degree v := by
        rw [show (Finset.univ : Finset (Fin n)) = U ∪ (W_new ∪ W'_new) by
          ext v
          simp only [W_new, W'_new, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          tauto,
          Finset.sum_union (Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_left.mpr fun _ hu hw ↦ (Finset.mem_filter.mp hw).2.1 hu, hdisjUW'⟩),
          Finset.sum_union hdisjWW']
        ring
      have hsum_U : ∑ u ∈ U, G'.degree u = 2 * #G_U.edgeFinset + (p - 1) * W_new.card := by
        let fU : U → ℕ := fun u ↦ G_U.degree u
        rw [← Finset.sum_coe_sort U (fun x ↦ G'.degree x),
          Finset.sum_congr rfl (g := fun u : U ↦ fU u + W_new.card) fun u _ ↦ by
            dsimp only [fU]
            rw [← card_neighborFinset_eq_degree G' u.1, ← Finset.card_inter_add_card_sdiff _ U,
              ← card_neighborFinset_eq_degree G_U u]
            refine congrArg₂ (· + ·)
              (Finset.card_bij (fun x hx ↦ (⟨x, (Finset.mem_inter.mp hx).2⟩ : U))
                (fun x hx ↦ (mem_neighborFinset G_U u _).mpr
                  ((mem_neighborFinset G' u.1 x).mp (Finset.mem_inter.mp hx).1))
                (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun u' hu' ↦ ⟨u'.1, Finset.mem_inter.mpr
                  ⟨(mem_neighborFinset G' u.1 u'.1).mpr ((mem_neighborFinset G_U u u').mp hu'),
                   u'.2⟩, rfl⟩)) (congrArg Finset.card (by
                ext x; simp only [Finset.mem_sdiff, mem_neighborFinset]
                exact ⟨fun ⟨hadj, hxU⟩ ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, hxU, by
                    by_contra hne
                    exact hno_UW' u.1 u.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, hne⟩)
                      hadj⟩,
                  fun hxW ↦ ⟨((mem_neighborFinset G' x u.1).mp
                    ((Finset.mem_filter.mp hxW).2.2 ▸ u.2)).symm,
                    (Finset.mem_filter.mp hxW).2.1⟩⟩)),
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hUcard,
          smul_eq_mul,
          show ∑ u : U, fU u = 2 * #G_U.edgeFinset by convert G_U.sum_degrees_eq_twice_card_edges]
      have hsum_W : ∑ w ∈ W_new, G'.degree w = (p - 1) * W_new.card := by
        rw [Finset.sum_congr rfl fun w hw ↦ by
          rw [← card_neighborFinset_eq_degree, (Finset.mem_filter.mp hw).2.2, hUcard],
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_W' : ∑ v ∈ W'_new, G'.degree v = 2 * #G_W'.edgeFinset := by
        rw [← Finset.sum_coe_sort W'_new (fun x ↦ G'.degree x),
          Finset.sum_congr rfl (g := fun v : W'_new ↦ G_W'.degree v) fun v _ ↦ by
            rw [← card_neighborFinset_eq_degree G' v.1, ← card_neighborFinset_eq_degree G_W' v]
            refine Finset.card_bij (fun x hx ↦ (⟨x, ?_⟩ : W'_new))
              (fun x hx ↦ (mem_neighborFinset G_W' v _).mpr ((mem_neighborFinset G' v.1 x).mp hx))
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun v' hv' ↦ ⟨v'.1, (mem_neighborFinset G' v.1 v'.1).mpr
                ((mem_neighborFinset G_W' v v').mp hv'), rfl⟩)
            have hadj := (mem_neighborFinset G' v.1 x).mp hx
            by_cases hxU : x ∈ U; · exact (hno_UW' x hxU v.1 v.2 hadj.symm).elim
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, fun hnbr ↦
                (Finset.mem_filter.mp v.2).2.1
                  (hnbr ▸ (mem_neighborFinset G' x v.1).mpr hadj.symm)⟩]
        convert G_W'.sum_degrees_eq_twice_card_edges
      change ∑ v, G'.degree v = 2 * #G'.edgeFinset at h1
      omega
    have hmul_part : (p - 1) * W_new.card + (p - 1) * W'_new.card = (p - 1) * (n - p + 1) := by
      rw [← Nat.mul_add, hW_part]
    refine ⟨by omega, fun hedge_eq ↦ ?_⟩
    have hG_eq_G' : #G.edgeFinset = #G'.edgeFinset := by omega
    have hGW'_eq : #G_W'.edgeFinset = (p - 1) * W'_new.card := by omega
    have hno_Uh_G : ∀ u ∈ U, ∀ z ∉ U, p ≤ G.degree z → ¬ G.Adj u z := fun u huU z hzU hzdeg ↦
      no_edge_between_U_and_highDeg hF hp hcard hfreeF hUcard (by omega) hdisjUX
        (fun x hx u' hu' ↦ (mem_neighborFinset G x u').mp (hXnbr x hx ▸ hu')) huU hzU hzdeg
    refine ⟨fun hcomp2 ↦ ?_, fun hconn hES_ext ↦ ?_⟩
    · obtain ⟨C₁, hC₁ne⟩ : ∃ C : F.ConnectedComponent, C ≠ C₀ := by
        by_contra hall
        push Not at hall
        have : Nonempty F.ConnectedComponent := ⟨C₀⟩
        have : Subsingleton F.ConnectedComponent := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
        have := Nat.card_unique (α := F.ConnectedComponent)
        omega
      have hC₁_ge := (IsBalancedTree.even_card_and_two_le (hF.2 C₁)).2
      have hsum_le : Fintype.card C₀.supp + Fintype.card C₁.supp ≤ 2 * p := by
        rw [Fintype.card_of_subtype (Finset.univ.filter fun w ↦ w ∈ C₀.supp) (fun _ ↦ by simp),
          Fintype.card_of_subtype (Finset.univ.filter fun w ↦ w ∈ C₁.supp) (fun _ ↦ by simp),
          ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h0 h1 ↦
            hC₁ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h0).2)),
          ← hcard]
        exact Finset.card_le_univ _
      have hW'_zero : W'_new.card = 0 := by
        by_contra hne
        have h1 := hC_bound C₀
        have h2 : (Fintype.card C₀.supp - 2) * W'_new.card ≤ 2 * ((p - 2) * W'_new.card) :=
          (Nat.mul_le_mul_right W'_new.card
            (show Fintype.card C₀.supp - 2 ≤ 2 * (p - 2) by omega)).trans_eq (by ring)
        have := Nat.mul_lt_mul_of_pos_right (show p - 2 < p - 1 by omega) (Nat.pos_of_ne_zero hne)
        omega
      have hno_W' : ∀ y ∉ U, G'.neighborFinset y = U := fun y hyU ↦ by
        by_contra hne
        exact Finset.notMem_empty y (Finset.card_eq_zero.mp hW'_zero ▸
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyU, hne⟩ : y ∈ W'_new))
      obtain ⟨H, ⟨e⟩⟩ := iso_joinEmptyGraph_of_partition hUcard fun y hyU ↦ heq_case' hG_eq_G'
        hno_Uh_G (fun v hvU hvnbr _ _ _ ↦ (hvnbr (hno_W' v hvU)).elim) y hyU (hno_W' y hyU)
      exact ⟨H, free_joinEmptyGraph_imp_isFamilyFree_coveringFamily (by omega)
        ((free_congr .refl e).mp hfreeF), ⟨e⟩⟩
    · have hF_free_GW' : F.Free G_W' := by
        have hisoC : F ≃g F.induce C₀.supp :=
          { toFun := fun w ↦ ⟨w, ConnectedComponent.sound (hconn.preconnected w v₀)⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact (free_congr hisoC .refl).mpr (hT_free C₀)
      have hD_prop : ∀ D : G_W'.ConnectedComponent,
          Nat.card D.supp = 2 * p - 1 ∧
            ∀ a b : D.supp, a ≠ b → (G_W'.induce D.supp).Adj a b := fun D ↦ by
        have h := hES_ext.connectedComponent_isClique ⟨hconn, hF.1⟩ (by omega) G_W' hF_free_GW' (by
          have hle2 : (Fintype.card W - 2) * W'_new.card ≤ 2 * #G_W'.edgeFinset := by
            rw [hcard, show 2 * p - 2 = 2 * (p - 1) by omega, hGW'_eq]
            exact le_of_eq (by ring)
          rwa [← Fintype.card_coe W'_new] at hle2) D
        rwa [hcard] at h
      have hD_card : ∀ D : G_W'.ConnectedComponent, Fintype.card D.supp = 2 * p - 1 := fun D ↦ by
        have := (hD_prop D).1
        rw [Nat.card_eq_fintype_card] at this
        exact this
      have hD_nat : ∀ D : G_W'.ConnectedComponent,
          Nat.card {x : W'_new // G_W'.connectedComponentMk x = D} = 2 * p - 1 := fun D ↦
        (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans (hD_prop D).1
      let t := Nat.card G_W'.ConnectedComponent
      have hW'_eq_t : W'_new.card = t * (2 * p - 1) := by
        have h1 := Nat.card_congr
          (Equiv.sigmaFiberEquiv fun x : W'_new ↦ G_W'.connectedComponentMk x).symm
        rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
        exact h1.trans (by
          simp_rw [hD_nat, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            smul_eq_mul]
          rfl)
      have hno_cross_G : ∀ v ∉ U, G'.neighborFinset v ≠ U →
          ∀ y ∉ U, G'.neighborFinset y = U → ¬ G.Adj v y := fun v hvU hvnbr y hyU hynbr hadj ↦ by
        have hvW' : v ∈ W'_new := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, hvnbr⟩
        let D_comp := G_W'.connectedComponentMk ⟨v, hvW'⟩
        let D_fin : Finset (Fin n) := D_comp.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
        refine hfreeF (isContained_of_isTree_of_clique_plus_pendant (D := D_fin) ⟨hconn, hF.1⟩ hp
          hcard (by simp only [D_fin, Finset.card_map, Set.toFinset_card]; exact hD_card D_comp)
          (fun a ha b hb hab ↦ ?_) (Finset.mem_map.mpr ⟨⟨v, hvW'⟩, Set.mem_toFinset.mpr rfl, rfl⟩)
          (fun hy ↦ by
            rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
            exact (Finset.mem_filter.mp z.2).2.2 hynbr) hadj)
        rcases Finset.mem_map.mp ha with ⟨za, hza, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨zb, hzb, rfl⟩
        rcases Finset.mem_filter.mp za.2 with ⟨_, hzaU, hzanbr⟩
        exact (mem_neighborFinset G za.1 zb.1).mp ((hpres' za.1 hzaU hzanbr).1
          ((mem_neighborFinset G' za.1 zb.1).mpr ((hD_prop D_comp).2 ⟨za, Set.mem_toFinset.mp hza⟩
            ⟨zb, Set.mem_toFinset.mp hzb⟩ fun h ↦ hab (congrArg (fun q : D_comp.supp ↦ q.1.1) h))))
      have hG_eq_G'_graph : G = G' := by
        have hle : G' ≤ G := fun a b hadj' ↦ by
          by_cases haU : a ∈ U
          · by_cases hbU : b ∈ U; · exact (hU_eq' a haU b hbU).mp hadj'
            by_cases hbW : b ∈ W_new
            · exact ((mem_neighborFinset G b a).mp (heq_case' hG_eq_G' hno_Uh_G hno_cross_G
                b hbU (Finset.mem_filter.mp hbW).2.2 ▸ haU)).symm
            exact (hno_UW' a haU b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbU,
              fun h ↦ hbW (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbU, h⟩)⟩) hadj').elim
          by_cases haW : a ∈ W_new
          · exact (mem_neighborFinset G a b).mp (heq_case' hG_eq_G' hno_Uh_G hno_cross_G
              a haU (Finset.mem_filter.mp haW).2.2 ▸
              ((Finset.mem_filter.mp haW).2.2 ▸ (mem_neighborFinset G' a b).mpr hadj'))
          exact (mem_neighborFinset G a b).mp ((hpres' a haU (Finset.mem_filter.mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haU, fun h ↦ haW (Finset.mem_filter.mpr
              ⟨Finset.mem_univ a, haU, h⟩)⟩ : a ∈ W'_new)).2.2).1
            ((mem_neighborFinset G' a b).mpr hadj'))
        refine le_antisymm (fun a b hadj ↦ ?_) hle
        change s(a, b) ∈ G'.edgeSet
        rw [← mem_edgeFinset,
          Finset.eq_of_subset_of_card_le (edgeFinset_mono hle) (le_of_eq hG_eq_G'),
          mem_edgeFinset]
        exact hadj
      obtain ⟨H, ⟨e'⟩⟩ := iso_treeExtremalGraph_of_partition hUcard hW'_eq_t hdisjUW'
        (by ext v; simp only [W_new, W'_new, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff]; tauto)
        (fun y hy ↦ (Finset.mem_filter.mp (hy : y ∈ W_new)).2.2) hno_UW' rfl hD_card
        (fun D ↦ (hD_prop D).2)
      subst hG_eq_G'_graph
      have hn_bound : (p - 1) + t * (2 * p - 1) ≤ n := by
        have := Finset.card_le_card (fun u hu ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
          fun h ↦ Finset.disjoint_left.mp hdisjUW' hu h⟩ : U ⊆ Finset.univ \ W'_new)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W'_new), Finset.card_univ,
          Fintype.card_fin, hUcard, hW'_eq_t] at this
        omega
      have hfree_tree : F.Free (treeExtremalGraph H n t) := (free_congr .refl e').mp hfreeF
      have hW_large : (p - 1) + 2 * p ≤ n - t * (2 * p - 1) := by
        have hWcard_eq : W_new.card = n - t * (2 * p - 1) - (p - 1) := by omega
        omega
      refine ⟨t, H, ?_, hn_bound, free_joinEmptyGraph_imp_isFamilyFree_coveringFamily
        (by omega : (p - 1) + Fintype.card W ≤ n - t * (2 * p - 1)) fun ⟨f⟩ ↦
          hfree_tree ⟨SimpleGraph.Embedding.toCopy
            { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := by
                intro a b; rw [treeExtremalGraph_def]; rfl } |>.comp f⟩,
        ⟨e'⟩⟩
      by_contra hgt
      push Not at hgt
      exact ((matchingGraph_free_iff (treeExtremalGraph H n t) (s + 1)).mp
        ((free_congr .refl e').mp (hfree _ (by simp))))
        ((hasMatchingOfSize_treeExtremalGraph H hp (by omega)).mono_size (by omega))
  refine ⟨le_antisymm ?_ hlb, fun G _ hfree hedge_eq ↦ ?_⟩
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro G hfree
    rw [copyCount_top_fin_two]
    by_cases hge : (p - 1) * (n - p + 1) + exF ≤ #G.edgeFinset
    · exact (hub_and_char G hfree hge).1
    · omega
  · exact (hub_and_char G hfree (le_of_eq hedge_eq.symm)).2 hedge_eq

/-- Unconditional specialization of `theorem8_balancedForest` to the `4`-vertex balanced forest
$F = M_2 = K_2 \cup K_2$ (`2 ≤ s`), establishing $\mathrm{ex}(n, \{M_2, M_{s+1}\}) = n - 1$ for
all sufficiently large `n`. -/
theorem theorem8_balancedForest_matchingTwo {s : ℕ} (hs : 2 ≤ s) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2))
        {toFinGraph (matchingGraph 2).2, matchingGraph (s + 1)} = n - 1 := by
  classical
  let F : SimpleGraph (Fin 4) := (matchingGraph 2).2
  have hF_adj : ∀ u v : Fin 4, F.Adj u v ↔ u.val / 2 = v.val / 2 ∧ u ≠ v :=
    fun u v ↦ matchingGraph_adj 2 u v
  have hcomp_card : ∀ C : F.ConnectedComponent, ∀ [Fintype C.supp], Fintype.card C.supp = 2 := by
    intro C _
    obtain ⟨v₀, hv₀⟩ := C.exists_rep
    have hreach_div : ∀ {x y : Fin 4}, F.Reachable x y → x.val / 2 = y.val / 2 := fun h ↦ by
      obtain ⟨walk⟩ := h
      induction walk with
      | nil => rfl
      | @cons a b _ hab _ ih => exact ((hF_adj a b).mp hab).1.trans ih
    have hmem : ∀ w : Fin 4, w ∈ C.supp ↔ w.val / 2 = v₀.val / 2 := fun w ↦ by
      constructor
      · intro hw
        exact hreach_div (ConnectedComponent.exact (hw.trans hv₀.symm))
      · intro hdiv
        by_cases hEq : w = v₀
        · exact hEq ▸ hv₀
        · exact (ConnectedComponent.sound
            (SimpleGraph.Adj.reachable ((hF_adj w v₀).mpr ⟨hdiv, hEq⟩))).trans hv₀
    let partner : Fin 4 := ⟨if v₀.val % 2 = 0 then v₀.val + 1 else v₀.val - 1, by
      have := v₀.isLt; split_ifs <;> omega⟩
    have hne : v₀ ≠ partner := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [partner] at hv; split_ifs at hv <;> omega
    have hsub : (Finset.univ.filter fun w : Fin 4 ↦ w ∈ C.supp) = {v₀, partner} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hdiv
        have hw := w.isLt; have hv := v₀.isLt
        by_cases h : w = v₀
        · exact Or.inl h
        · right; apply Fin.ext; dsimp only [partner]; split_ifs <;> omega
      · rintro (rfl | rfl)
        · rfl
        · have hv := v₀.isLt; dsimp only [partner]; split_ifs <;> omega
    have hcoe_card : Fintype.card C.supp = (Finset.univ.filter fun w : Fin 4 ↦ w ∈ C.supp).card :=
      Fintype.card_of_subtype (Finset.univ.filter fun w : Fin 4 ↦ w ∈ C.supp) fun _ ↦ by simp
    rw [hcoe_card, hsub, Finset.card_pair hne]
  have hacyc : F.IsAcyclic := by
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ b _ hab q =>
      cases q with
      | nil => exact hab.ne rfl
      | @cons _ c _ hbc r =>
        have hc_eq : c = v := by
          have h1 := ((hF_adj v b).mp hab).1
          have h2 := ((hF_adj b c).mp hbc).1
          have hv := v.isLt; have hb := b.isLt; have hc := c.isLt
          have hne1 : v.val ≠ b.val := fun h ↦ hab.ne (Fin.ext h)
          have hne2 : b.val ≠ c.val := fun h ↦ hbc.ne (Fin.ext h)
          exact Fin.ext (by omega)
        subst hc_eq
        cases r with
        | nil =>
          have hne := hp.edges_nodup
          simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hne
          exact hne.1 Sym2.eq_swap
        | @cons _ d _ hcd s =>
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support s)
  have hF : IsBalancedForest F := by
    refine ⟨hacyc, fun C ↦ ⟨hacyc.isTree_connectedComponent C, ?_⟩⟩
    let c : (F.induce C.supp).Coloring (Fin 2) :=
      Coloring.mk (fun x ↦ ⟨x.1.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) fun {x y} hxy ↦ by
        obtain ⟨hdiv, hne⟩ := (hF_adj x.1 y.1).mp hxy
        intro hmod
        have hval : x.1.val % 2 = y.1.val % 2 := congrArg Fin.val hmod
        exact hne (Fin.ext (by omega))
    refine ⟨c, ?_⟩
    have hcardC := hcomp_card C
    have hsum : #{x : C.supp | c x = 0} + #{x : C.supp | c x = 1} = 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h0 h1 ↦ by
        have h0' := (Finset.mem_filter.mp h0).2
        have h1' := (Finset.mem_filter.mp h1).2
        exact (by decide : (0 : Fin 2) ≠ 1) (h0'.symm.trans h1')),
        show (Finset.univ.filter fun x : C.supp ↦ c x = 0) ∪
          (Finset.univ.filter fun x : C.supp ↦ c x = 1) = Finset.univ by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; exact Fin.exists_fin_two.mp ⟨c x, rfl⟩,
        Finset.card_univ, hcardC]
    obtain ⟨v₀, hv₀⟩ := C.exists_rep
    let partner : Fin 4 := ⟨if v₀.val % 2 = 0 then v₀.val + 1 else v₀.val - 1, by
      have := v₀.isLt; split_ifs <;> omega⟩
    have hadj_vp : F.Adj v₀ partner := by
      rw [hF_adj]
      have hv := v₀.isLt
      refine ⟨by dsimp only [partner]; split_ifs <;> omega, fun h ↦ ?_⟩
      have hval := congrArg Fin.val h; dsimp only [partner] at hval; split_ifs at hval <;> omega
    have hp_mem : partner ∈ C.supp := (ConnectedComponent.sound hadj_vp.symm.reachable).trans hv₀
    have hvalid := c.valid (show (F.induce C.supp).Adj ⟨v₀, hv₀⟩ ⟨partner, hp_mem⟩ from hadj_vp)
    have hpos0 : 0 < #{x : C.supp | c x = 0} := by
      rcases Fin.exists_fin_two.mp ⟨c ⟨v₀, hv₀⟩, rfl⟩ with h0 | h1
      · exact Finset.card_pos.mpr ⟨⟨v₀, hv₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      · rcases Fin.exists_fin_two.mp ⟨c ⟨partner, hp_mem⟩, rfl⟩ with hp0 | hp1
        · exact Finset.card_pos.mpr ⟨⟨partner, hp_mem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩⟩
        · exact (hvalid (h1.trans hp1.symm)).elim
    have hpos1 : 0 < #{x : C.supp | c x = 1} := by
      rcases Fin.exists_fin_two.mp ⟨c ⟨v₀, hv₀⟩, rfl⟩ with h0 | h1
      · rcases Fin.exists_fin_two.mp ⟨c ⟨partner, hp_mem⟩, rfl⟩ with hp0 | hp1
        · exact (hvalid (h0.trans hp0.symm)).elim
        · exact Finset.card_pos.mpr ⟨⟨partner, hp_mem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩⟩
      · exact Finset.card_pos.mpr ⟨⟨v₀, hv₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have heq : #{x : C.supp | c x = 0} = #{x : C.supp | c x = 1} := by omega
    convert heq
  obtain ⟨N₀, hN₀⟩ := theorem8_balancedForest (F := F) hF (p := 2) (s := s) le_rfl hs
    (Fintype.card_fin 4)
    (fun C _ ↦ SimpleGraph.erdosSosConjectureFor_of_card_eq_two _ (hcomp_card C))
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have h1 := (hN₀ n (le_of_max_le_left hn)).1
  have hex0 : familyExtremalNumber (2 - 1) (coveringFamily F (2 - 1)) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    rw [familyExtremalNumber_le_iff_of_card_eq (Fintype.card_fin 1)]
    intro H _ _
    have hsub : H.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      exact (mem_edgeFinset.mp he).ne (Subsingleton.elim a b)
    simp [hsub]
  rw [hex0] at h1
  have h2le : 2 ≤ n := le_of_max_le_right hn
  change familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2))
    {toFinGraph F, matchingGraph (s + 1)} = n - 1
  rw [h1]
  omega

end Theorem8Main

end Papers.arxiv_2307_11983

end
