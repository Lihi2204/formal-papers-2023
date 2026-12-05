module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2301_05678.StarDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Localized Bounds for Forbidding Stars

Formalization of Kirsch and Nir's localized template for generalized Turán problems forbidding
stars (`arXiv:2301.05678v2`, §5.1, `thm:local_star`, lines 488–592), all three equality
characterizations (`sum_starWeight_eq_iff_of_starGraph`, `sum_starWeight_eq_iff_of_starGraph_one`,
`sum_starWeight_eq_iff_of_two_le_or_not_starGraph`), and genuine finite-graph counterexamples for
both boundary discrepancies in the source text, proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2301_05678
open Finset SimpleGraph

/-! ### 1. Copy-Count Bounds in Induced Common Neighborhoods -/
private lemma mul_choose_cc {k : ℕ} (P : SimpleGraph (Fin k)) (d : ℕ) :
    Nat.card (P ≃g P) * (d.choose k * (⊤ : SimpleGraph (Fin k)).copyCount P) =
      d.descFactorial k := by
  have h1 := (⊤ : SimpleGraph (Fin k)).labelledCopyCount_eq_card_iso_mul_copyCount P
  rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_top, Nat.card_fin,
    Nat.descFactorial_self] at h1
  rw [mul_left_comm, ← h1, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
private lemma card_iso_self_pos {α : Type*} [Finite α] (P : SimpleGraph α) :
    0 < Nat.card (P ≃g P) := by
  have _ : Finite (P ≃g P) :=
    Finite.of_injective (fun f : P ≃g P ↦ (f : α → α)) fun _ _ h ↦ DFunLike.coe_injective h
  have _ : Nonempty (P ≃g P) := ⟨Iso.refl⟩; exact Nat.card_pos
/-- Every `k`-vertex pattern `P` embeds into `K_k`, so `0 < K_k.copyCount P`. -/
theorem copyCount_top_fin_pos {k : ℕ} (P : SimpleGraph (Fin k)) :
    0 < (⊤ : SimpleGraph (Fin k)).copyCount P := by
  have h := mul_choose_cc P k; rw [Nat.choose_self, one_mul, Nat.descFactorial_self] at h
  exact Nat.pos_of_ne_zero fun h0 ↦ k.factorial_pos.ne' (by rw [h0, mul_zero] at h; exact h.symm)
/-- Any finite graph `Q` satisfies `Q.copyCount P ≤ (card α).choose k * K_k.copyCount P`. -/
theorem copyCount_le_card_choose_mul_copyCount_top {α : Type*} [Fintype α] (Q : SimpleGraph α)
    {k : ℕ} (P : SimpleGraph (Fin k)) :
    Q.copyCount P ≤ (Fintype.card α).choose k * (⊤ : SimpleGraph (Fin k)).copyCount P := by
  refine Nat.le_of_mul_le_mul_left ?_ (card_iso_self_pos P)
  rw [mul_choose_cc, ← Q.labelledCopyCount_eq_card_iso_mul_copyCount P,
    ← card_injective_hom_eq_labelledCopyCount]
  simpa [Nat.card_eq_fintype_card] using card_injective_hom_le P Q
private lemma cc_eq_of_all {α : Type*} [Fintype α] {Q : SimpleGraph α} {k : ℕ}
    {P : SimpleGraph (Fin k)} (hall : ∀ f : Fin k ↪ α, P.map f ≤ Q) :
    Q.copyCount P = (Fintype.card α).choose k * (⊤ : SimpleGraph (Fin k)).copyCount P := by
  classical
  refine Nat.mul_left_cancel (card_iso_self_pos P) ?_
  rw [mul_choose_cc, ← Q.labelledCopyCount_eq_card_iso_mul_copyCount P,
    ← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le]
  simp [hall, Fintype.card_embedding_eq]
/-- On a complete graph (`Q.IsClique Set.univ`), `Q.copyCount P` attains the `choose` bound. -/
theorem copyCount_eq_card_choose_mul_of_isClique {α : Type*} [Fintype α] {Q : SimpleGraph α}
    (hQ : Q.IsClique Set.univ) {k : ℕ} (P : SimpleGraph (Fin k)) :
    Q.copyCount P = (Fintype.card α).choose k * (⊤ : SimpleGraph (Fin k)).copyCount P :=
  cc_eq_of_all fun f _ _ h ↦ hQ trivial trivial ((P.map f).ne_of_adj h)
private lemma cc_lt_of_nadj {α : Type*} [Fintype α] {Q : SimpleGraph α} {k : ℕ}
    {P : SimpleGraph (Fin k)} (hkd : k ≤ Fintype.card α) {x y : Fin k} (hxy : P.Adj x y)
    {a b : α} (hab_ne : a ≠ b) (hnab : ¬ Q.Adj a b) :
    Q.copyCount P < (Fintype.card α).choose k * (⊤ : SimpleGraph (Fin k)).copyCount P := by
  classical
  refine Nat.lt_of_mul_lt_mul_left (a := Nat.card (P ≃g P)) ?_
  rw [mul_choose_cc, ← Q.labelledCopyCount_eq_card_iso_mul_copyCount P,
    ← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := α) (by simpa using hkd)
  let τ₁ := Equiv.swap (g x) a; let τ₂ := Equiv.swap (τ₁ (g y)) b
  let f₀ : Fin k ↪ α := g.trans (τ₁.trans τ₂).toEmbedding; have hxne : x ≠ y := P.ne_of_adj hxy
  have hf₀x : f₀ x = a := by
    change τ₂ (τ₁ (g x)) = a; rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxne <| g.injective <| τ₁.injective <|
      (Equiv.swap_apply_left (g x) a).trans h) hab_ne
  have hnot_le : ¬ (P.map f₀ ≤ Q) := fun hle ↦ hnab <| hf₀x ▸
    (Equiv.swap_apply_left _ _ : f₀ y = b) ▸ hle ⟨f₀.injective.ne hxne, x, y, hxy, rfl, rfl⟩
  exact (sum_lt_sum (g := fun _ ↦ 1) (fun _ _ ↦ by split_ifs <;> omega) ⟨f₀, mem_univ f₀,
    by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]; omega⟩).trans_eq
      (by simp [Fintype.card_embedding_eq])

/-! ### 2. Extension Bijection and Double-Counting Inequality -/
section ExtensionAndUpperBound
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
private lemma card_cn [DecidableRel G.Adj] (U : Finset V) :
    Fintype.card ↥(G.commonNeighborsFinset U : Set V) = commonDegree G U := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, commonDegree_def]
private def restrictCN [DecidableRel G.Adj] (U : Finset V) (T : G.Subgraph) :
    (G.induce (G.commonNeighborsFinset U : Set V)).Subgraph where
  verts := {z | z.1 ∈ T.verts}; Adj z₁ z₂ := T.Adj z₁.1 z₂.1
  adj_sub h := T.adj_sub h; edge_vert h := T.edge_vert h; symm := ⟨fun _ _ h ↦ h.symm⟩
private def extendCN [DecidableEq V] [DecidableRel G.Adj] {u : ℕ} {U : Finset V}
    (hU : U ∈ G.cliqueFinset u)
    (T' : (G.induce (G.commonNeighborsFinset U : Set V)).Subgraph) : G.Subgraph where
  verts := (U : Set V) ∪ Subtype.val '' T'.verts
  Adj x y := (x ∈ U ∧ y ∈ U ∧ x ≠ y) ∨
    (x ∈ U ∧ ∃ hy : y ∈ G.commonNeighborsFinset U, ⟨y, hy⟩ ∈ T'.verts) ∨
    (y ∈ U ∧ ∃ hx : x ∈ G.commonNeighborsFinset U, ⟨x, hx⟩ ∈ T'.verts) ∨
    (∃ hx hy, T'.Adj ⟨x, hx⟩ ⟨y, hy⟩)
  adj_sub := by
    rintro x y (⟨hx, hy, hne⟩ | ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩ | ⟨_, _, h⟩)
    exacts [(G.mem_cliqueFinset_iff.mp hU).isClique hx hy hne,
      (G.mem_commonNeighborsFinset.mp hy) x hx, ((G.mem_commonNeighborsFinset.mp hx) y hy).symm,
      T'.adj_sub h]
  edge_vert := by
    rintro x _ (⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨_, hx, h⟩ | ⟨hx, _, h⟩)
    exacts [.inl hx, .inl hx, .inr ⟨⟨x, hx⟩, h, rfl⟩, .inr ⟨⟨x, hx⟩, T'.edge_vert h, rfl⟩]
  symm := ⟨by
    rintro _ _ (⟨hx, hy, hne⟩ | ⟨hx, hy, hyT⟩ | ⟨hy, hx, hxT⟩ | ⟨hx, hy, h⟩)
    exacts [.inl ⟨hy, hx, hne.symm⟩, .inr (.inr (.inl ⟨hx, hy, hyT⟩)),
      .inr (.inl ⟨hy, hx, hxT⟩), .inr (.inr (.inr ⟨hy, hx, h.symm⟩))]⟩
private lemma not_mem_cn [DecidableRel G.Adj] {U : Finset V} {z : V}
    (hz : z ∈ G.commonNeighborsFinset U) : z ∉ U :=
  fun h ↦ disjoint_left.mp (disjoint_commonNeighborsFinset G U) h hz
private lemma mem_cn_dom [DecidableRel G.Adj] {U : Finset V} {T : G.Subgraph}
    (hUd : U ⊆ subgraphDomFinset T) {y : V} (hy : y ∈ T.verts) (hyU : y ∉ U) :
    y ∈ G.commonNeighborsFinset U := G.mem_commonNeighborsFinset.mpr fun _ hvU ↦
  T.adj_sub (adj_of_mem_subgraphDomFinset (hUd hvU) hy fun hvy ↦ hyU (hvy ▸ hvU))
private lemma mem_restrictCN [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ} {U : Finset V}
    (hUc : #U = u) {T : G.Subgraph} (hT : T ∈ subgraphCopies G H)
    (hUd : U ⊆ subgraphDomFinset T) : restrictCN G U T ∈
      subgraphCopies (G.induce (G.commonNeighborsFinset U : Set V)) (dropUniversalVerts H u) := by
  obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
  let UT : Set T.verts := {x : T.verts | x.1 ∈ U}; let UW : Set W := φ ⁻¹' UT
  have hUW_u : UW ⊆ H.universalVerts := fun w hw w' hne ↦ φ.map_rel_iff.mp
    (adj_of_mem_subgraphDomFinset (hUd hw) (φ w').2 (Subtype.coe_ne_coe.mpr (φ.injective.ne hne)))
  have hUW_c : UW.ncard = u := by
    have heqU : Subtype.val '' UT = (U : Set V) := Set.ext fun v ↦
      ⟨fun ⟨_, h, r⟩ ↦ r ▸ h, fun h ↦ ⟨⟨v, subgraphDomFinset_subset_verts T (hUd h)⟩, h, rfl⟩⟩
    rw [← Set.ncard_image_of_injective UW φ.injective, Set.image_preimage_eq UT φ.surjective,
      ← Set.ncard_image_of_injective UT Subtype.val_injective, heqU, Set.ncard_coe_finset, hUc]
  exact mem_subgraphCopies_iff.mpr ⟨(dropUniversalVertsIsoInduceCompl hUW_u hUW_c).trans
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨(φ w).1, mem_cn_dom G hUd (φ w).2 hw⟩, (φ w).2⟩
      invFun := fun ⟨⟨y, hyCN⟩, hyT⟩ ↦ ⟨φ.symm ⟨y, hyT⟩, fun h ↦ not_mem_cn G hyCN <| by
        have hy : (φ (φ.symm ⟨y, hyT⟩)).1 ∈ U := h; rwa [φ.apply_symm_apply] at hy⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.symm_apply_apply w)
      right_inv := fun ⟨⟨y, _⟩, hyT⟩ ↦ Subtype.ext <| Subtype.ext <| by
        change (φ (φ.symm ⟨y, hyT⟩)).1 = y; rw [φ.apply_symm_apply]
      map_rel_iff' := fun {a b} ↦ φ.map_rel_iff (a := a.1) (b := b.1) }⟩
private lemma mem_extendCN [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ}
    (hu : u ≤ #(universalFinset H)) {U : Finset V} (hU : U ∈ G.cliqueFinset u)
    {T' : (G.induce (G.commonNeighborsFinset U : Set V)).Subgraph}
    (hT' : T' ∈ subgraphCopies (G.induce (G.commonNeighborsFinset U : Set V))
      (dropUniversalVerts H u)) :
    extendCN G hU T' ∈ (subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T := by
  classical
  have hUc : #U = u := (G.mem_cliqueFinset_iff.mp hU).card_eq
  obtain ⟨ψ⟩ := mem_subgraphCopies_iff.mp hT'; obtain ⟨U₀, hU₀s, hU₀c⟩ := exists_subset_card_eq hu
  let isoR := (dropUniversalVertsIsoInduceComplFinset hU₀s hU₀c).symm.trans ψ
  let eU : ↥(U₀ : Set W) ≃ ↥(U : Set V) := Fintype.equivOfCardEq (by simp [hU₀c, hUc])
  let T_ext := extendCN G hU T'
  have hdomU : U ⊆ subgraphDomFinset T_ext := fun v hvU ↦ mem_subgraphDomFinset_iff.mpr
    ⟨.inl hvU, fun {y} hne ↦ y.2.elim (fun hyU ↦ .inl ⟨hvU, hyU, Subtype.coe_ne_coe.mpr hne⟩)
      fun ⟨⟨_, hzCN⟩, hzT, rfl⟩ ↦ .inr (.inl ⟨hvU, hzCN, hzT⟩)⟩
  let toExt : W → T_ext.verts := fun w ↦ if hw : w ∈ U₀ then ⟨(eU ⟨w, hw⟩).1, .inl (eU _).2⟩
    else ⟨(isoR ⟨w, hw⟩).1.1, .inr ⟨(isoR _).1, (isoR _).2, rfl⟩⟩
  have hinj : Function.Injective toExt := fun w₁ w₂ h ↦ by
    have hv := congrArg Subtype.val h
    by_cases hw₁ : w₁ ∈ U₀ <;> by_cases hw₂ : w₂ ∈ U₀ <;>
      simp only [toExt, hw₁, hw₂, dite_true, dite_false] at hv
    exacts [congrArg Subtype.val (eU.injective (Subtype.ext hv)),
      absurd (hv ▸ (eU ⟨w₁, hw₁⟩).2) (not_mem_cn G (isoR ⟨w₂, hw₂⟩).1.2),
      absurd (hv.symm ▸ (eU ⟨w₂, hw₂⟩).2) (not_mem_cn G (isoR ⟨w₁, hw₁⟩).1.2),
      congrArg Subtype.val (isoR.injective (Subtype.ext (Subtype.ext hv)))]
  have hcard_eq : Fintype.card T_ext.verts = Fintype.card W := by
    have hdisj : Disjoint (U : Set V) (Subtype.val '' T'.verts) :=
      Set.disjoint_left.mpr fun _ hxU ⟨z, _, hzx⟩ ↦ not_mem_cn G z.2 (hzx ▸ hxU)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; change ((U : Set V) ∪ _).ncard = _
    rw [Set.ncard_union_eq hdisj, Set.ncard_coe_finset, hUc, Set.ncard_image_of_injective _
      Subtype.val_injective, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Fintype.card_congr ψ.toEquiv, Fintype.card_fin]
    have := hu.trans (card_le_univ _); omega
  refine mem_filter.mpr ⟨mem_subgraphCopies_iff.mpr ⟨{
    toEquiv := Equiv.ofBijective toExt
      ((Fintype.bijective_iff_injective_and_card toExt).mpr ⟨hinj, hcard_eq.symm⟩)
    map_rel_iff' := fun {w₁ w₂} ↦ ?_ }⟩, hdomU⟩
  by_cases hw : w₁ = w₂; · subst hw; simp
  have hene : (toExt w₁).1 ≠ (toExt w₂).1 := Subtype.coe_ne_coe.mpr (hinj.ne hw)
  change T_ext.Adj (toExt w₁).1 (toExt w₂).1 ↔ H.Adj w₁ w₂
  by_cases hw₁ : w₁ ∈ U₀
  · exact iff_of_true (adj_of_mem_subgraphDomFinset (hdomU (by simp [toExt, hw₁]))
      (toExt w₂).2 hene) ((mem_universalFinset_iff.mp (hU₀s hw₁)) hw)
  by_cases hw₂ : w₂ ∈ U₀
  · exact iff_of_true ((adj_of_mem_subgraphDomFinset (hdomU (by simp [toExt, hw₂]))
      (toExt w₁).2 hene.symm).symm) (((mem_universalFinset_iff.mp (hU₀s hw₂)) (Ne.symm hw)).symm)
  simp only [toExt, hw₁, hw₂, dite_false]
  refine (?_ : T_ext.Adj _ _ ↔ T'.Adj _ _).trans
    (isoR.map_rel_iff (a := ⟨w₁, hw₁⟩) (b := ⟨w₂, hw₂⟩))
  simp only [T_ext, extendCN, not_mem_cn G (isoR _).1.2, false_and, false_or]
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨(isoR _).1.2, (isoR _).1.2, hadj⟩⟩
/-- Bijection between copies `T ∈ subgraphCopies G H` with `U ⊆ subgraphDomFinset T` and copies
of `dropUniversalVerts H u` in `G.induce (G.commonNeighborsFinset U : Set V)`. -/
noncomputable def subgraphExtensionsEquiv [DecidableEq V] [DecidableRel G.Adj] (H : SimpleGraph W)
    {u : ℕ} (hu : u ≤ #(universalFinset H)) {U : Finset V} (hU : U ∈ G.cliqueFinset u) :
    ((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T) ≃
      subgraphCopies (G.induce (G.commonNeighborsFinset U : Set V)) (dropUniversalVerts H u) where
  toFun := fun ⟨T, hTf⟩ ↦ ⟨restrictCN G U T, mem_restrictCN G
    (G.mem_cliqueFinset_iff.mp hU).card_eq (mem_filter.mp hTf).1 (mem_filter.mp hTf).2⟩
  invFun := fun ⟨T', hT'⟩ ↦ ⟨extendCN G hU T', mem_extendCN G hu hU hT'⟩
  left_inv := fun ⟨T, hTf⟩ ↦ by
    have hUd := (mem_filter.mp hTf).2
    refine Subtype.ext <| Subgraph.ext (Set.ext fun v ↦ ?_)
      (funext fun x ↦ funext fun y ↦ propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · simp only [extendCN, restrictCN, Set.mem_union, Finset.mem_coe, Set.mem_image,
        Subtype.exists, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun hvU ↦ subgraphDomFinset_subset_verts T (hUd hvU))
        fun ⟨_, _, hvT, rfl⟩ ↦ hvT, fun hvT ↦ if hvU : v ∈ U then .inl hvU else
          .inr ⟨v, mem_cn_dom G hUd hvT hvU, hvT, rfl⟩⟩
    · rcases h with ⟨hxU, hyU, hne⟩ | ⟨hxU, hyCN, hyT⟩ | ⟨hyU, hxCN, hxT⟩ | ⟨_, _, hadj⟩
      exacts [adj_of_mem_subgraphDomFinset (hUd hxU) (subgraphDomFinset_subset_verts T (hUd hyU))
          hne, adj_of_mem_subgraphDomFinset (hUd hxU) hyT fun h ↦ not_mem_cn G (h ▸ hyCN) hxU,
        (adj_of_mem_subgraphDomFinset (hUd hyU) hxT fun h ↦ not_mem_cn G (h ▸ hxCN) hyU).symm,
        hadj]
    · by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      exacts [.inl ⟨hxU, hyU, G.ne_of_adj (T.adj_sub h)⟩,
        .inr (.inl ⟨hxU, mem_cn_dom G hUd (T.edge_vert h.symm) hyU, T.edge_vert h.symm⟩),
        .inr (.inr (.inl ⟨hyU, mem_cn_dom G hUd (T.edge_vert h) hxU, T.edge_vert h⟩)),
        .inr (.inr (.inr ⟨mem_cn_dom G hUd (T.edge_vert h) hxU,
          mem_cn_dom G hUd (T.edge_vert h.symm) hyU, h⟩))]
  right_inv := fun ⟨T', _⟩ ↦ Subtype.ext <| Subgraph.ext
    (by ext z; simp [restrictCN, extendCN, not_mem_cn G z.2])
    (funext fun z₁ ↦ funext fun z₂ ↦ propext <| by
      simp only [restrictCN, extendCN, not_mem_cn G z₁.2, not_mem_cn G z₂.2, false_and, false_or]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨z₁.2, z₂.2, h⟩⟩)
/-- `#((subgraphCopies G H).filter (U ⊆ subgraphDomFinset ·))` equals the copy count of
`dropUniversalVerts H u` in `G.induce (G.commonNeighborsFinset U : Set V)`. -/
theorem card_filter_subgraphCopies_eq_copyCount [DecidableEq V] [DecidableRel G.Adj]
    (H : SimpleGraph W) {u : ℕ} (hu : u ≤ #(universalFinset H)) {U : Finset V}
    (hU : U ∈ G.cliqueFinset u) :
    #((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T) =
      (G.induce (G.commonNeighborsFinset U : Set V)).copyCount (dropUniversalVerts H u) := by
  classical
  rw [← card_subgraphCopies_eq_copyCount, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (subgraphExtensionsEquiv G H hu hU)
/-- For `U ⊆ subgraphDomFinset T` (`#U = u ≥ 1`),
`commonDegree G U ≤ starMaxDegree G T - u + 1`. -/
theorem commonDegree_le_starMaxDegree_sub_add_one [DecidableRel G.Adj] {T : G.Subgraph}
    {U : Finset V} {u : ℕ} (hu1 : 1 ≤ u) (hUdom : U ⊆ subgraphDomFinset T) (hUcard : #U = u) :
    commonDegree G U ≤ starMaxDegree G T - u + 1 := by
  classical
  obtain ⟨v, hvU⟩ := card_pos.mp (by omega : 0 < #U)
  have hdeg : commonDegree G U + (#U - 1) ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, commonDegree_def, ← card_erase_of_mem hvU,
      ← card_union_of_disjoint ((disjoint_commonNeighborsFinset G U).symm.mono_right
        (erase_subset _ _))]
    exact card_le_card fun x hx ↦ (G.mem_neighborFinset v x).mpr <| (mem_union.mp hx).elim
      (fun hxCN ↦ (G.mem_commonNeighborsFinset.mp hxCN) v hvU) fun hxEr ↦ T.adj_sub
        (adj_of_mem_subgraphDomFinset (hUdom hvU) (subgraphDomFinset_subset_verts T
          (hUdom (mem_erase.mp hxEr).2)) (mem_erase.mp hxEr).1.symm)
  have := starMaxDegree_def G T ▸ le_sup (f := fun w ↦ G.degree w) (hUdom hvU); omega
private lemma double_sum_sw [DecidableEq V] [DecidableRel G.Adj] (H : SimpleGraph W) (t u : ℕ) :
    (((#(universalFinset H)).choose u : ℕ) : ℝ) * ∑ T ∈ subgraphCopies G H, starWeight G t u T =
      ∑ U ∈ G.cliqueFinset u,
        ∑ T ∈ (subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T),
          starWeight G t u T := by
  classical
  have hdom_cl {T : G.Subgraph} (_ : T ∈ subgraphCopies G H) :
      (G.cliqueFinset u).filter (fun U ↦ U ⊆ subgraphDomFinset T) =
        (subgraphDomFinset T).powersetCard u := by
    ext U; rw [mem_filter, G.mem_cliqueFinset_iff, G.isNClique_iff, mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨fun _ ha _ hb hab ↦
      T.adj_sub (adj_of_mem_subgraphDomFinset (hsub ha)
        (subgraphDomFinset_subset_verts T (hsub hb)) hab), hc⟩, hsub⟩⟩
  rw [mul_sum, sum_congr rfl (g := fun T ↦ ∑ _U ∈ (G.cliqueFinset u).filter
      (fun U ↦ U ⊆ subgraphDomFinset T), starWeight G t u T)
    (fun T hT ↦ by rw [hdom_cl hT, sum_const, card_powersetCard,
      card_subgraphDomFinset_eq_of_mem_subgraphCopies hT, nsmul_eq_mul]),
    sum_congr rfl fun _ _ ↦ sum_filter .., sum_comm, sum_congr rfl fun _ _ ↦ (sum_filter ..).symm]
private lemma le_cd_ext [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ}
    (hu : u ≤ #(universalFinset H)) {U : Finset V} (hU : U ∈ G.cliqueFinset u)
    (hne : ((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T).Nonempty) :
    Fintype.card W - u ≤ commonDegree G U := by
  have hpos := card_pos.mpr hne; rw [card_filter_subgraphCopies_eq_copyCount G H hu hU] at hpos
  by_contra hlt; have hbd := copyCount_le_card_choose_mul_copyCount_top
    (G.induce (G.commonNeighborsFinset U : Set V)) (dropUniversalVerts H u)
  rw [card_cn, Nat.choose_eq_zero_of_lt (by omega), zero_mul] at hbd; omega
private lemma local_ext_bds [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ}
    (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) {U : Finset V} (hU : U ∈ G.cliqueFinset u)
    (hne : ((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T).Nonempty) :
    0 < ((commonDegree G U).choose (Fintype.card W - u) : ℝ) ∧
    (∀ T ∈ (subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T),
      starWeight G (Fintype.card W) u T ≤
        1 / ((commonDegree G U).choose (Fintype.card W - u) : ℝ)) ∧
    ∑ _T ∈ (subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T),
        (1 / ((commonDegree G U).choose (Fintype.card W - u) : ℝ)) ≤
      ((⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount (dropUniversalVerts H u) : ℝ) := by
  have hch_pos : 0 < ((commonDegree G U).choose (Fintype.card W - u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_cd_ext G hu hU hne))
  refine ⟨hch_pos, fun T hT ↦ ?_, ?_⟩
  · rw [starWeight_def, starAuxWeight_def]
    exact one_div_le_one_div_of_le hch_pos (Nat.cast_le.mpr (Nat.choose_le_choose _
      (commonDegree_le_starMaxDegree_sub_add_one G hu1 (mem_filter.mp hT).2
        (G.mem_cliqueFinset_iff.mp hU).card_eq)))
  · rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ hch_pos, mul_comm,
      card_filter_subgraphCopies_eq_copyCount G H hu hU]
    have hbd := copyCount_le_card_choose_mul_copyCount_top
      (G.induce (G.commonNeighborsFinset U : Set V)) (dropUniversalVerts H u)
    rw [card_cn] at hbd; exact_mod_cast hbd
private lemma local_ext_sum_le [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ}
    (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) {U : Finset V} (hU : U ∈ G.cliqueFinset u) :
    ∑ T ∈ (subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T),
        starWeight G (Fintype.card W) u T ≤
      ((⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount (dropUniversalVerts H u) : ℝ) := by
  classical
  by_cases hne : ((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T).Nonempty
  · obtain ⟨_, hterm, hsum2⟩ := local_ext_bds G hu1 hu hU hne
    exact (sum_le_sum hterm).trans hsum2
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; exact Nat.cast_nonneg _
/-- **Localized Star-Forbidding Subgraph Bound**: for any `t`-vertex graph `H` with
`1 ≤ u ≤ #(universalFinset H)`, the `starWeight` sum over copies of `H` is bounded above. -/
theorem sum_starWeight_le [DecidableRel G.Adj] {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) :
    ∑ T ∈ subgraphCopies G H, starWeight G t u T ≤
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ) := by
  classical
  rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.mpr (Nat.choose_pos hu)), double_sum_sw]
  subst ht; refine (sum_le_sum fun _ hU ↦ local_ext_sum_le G hu1 hu hU).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_comm, SimpleGraph.copyCount_top_eq_card_cliqueFinset]
/-- Replacing `starMaxDegree` by `starContainmentSize` never increases the `starWeight` sum. -/
theorem sum_starContainmentSize_weight_le_sum_starWeight [DecidableRel G.Adj] {H : SimpleGraph W}
    {t u : ℕ} (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) :
    ∑ T ∈ subgraphCopies G H, starAuxWeight t u (starContainmentSize G T) ≤
      ∑ T ∈ subgraphCopies G H, starWeight G t u T := by
  have hut : u ≤ t := hu.trans ((card_le_univ _).trans_eq (by simp [ht]))
  refine sum_le_sum fun T hT ↦ ?_; rw [starWeight_def]
  have hθ := sub_one_le_starMaxDegree G ht (hu1.trans hu) hT
  have hle := starMaxDegree_le_starContainmentSize G T
  exact antitoneOn_starAuxWeight hu1 hut (Set.mem_Ici.mpr hθ) (Set.mem_Ici.mpr (hθ.trans hle)) hle
/-- The weight sum defined with `starContainmentSize` also satisfies the localized upper bound. -/
theorem sum_starContainmentSize_weight_le {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) :
    ∑ T ∈ subgraphCopies G H, starAuxWeight t u (starContainmentSize G T) ≤
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ) := by
  classical
  exact (sum_starContainmentSize_weight_le_sum_starWeight G ht hu1 hu).trans
    (sum_starWeight_le G ht hu1 hu)

/-! ### 3. Local Equality Criterion and Cases 1–3 -/
private lemma local_eq_iff [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W} {u : ℕ}
    (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) :
    (∑ T ∈ subgraphCopies G H, starWeight G (Fintype.card W) u T =
      (((⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ)) ↔
      ∀ U ∈ G.cliqueFinset u,
        ((subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T)).Nonempty ∧
        (G.induce (G.commonNeighborsFinset U : Set V)).copyCount (dropUniversalVerts H u) =
          (commonDegree G U).choose (Fintype.card W - u) *
            (⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount (dropUniversalVerts H u) ∧
        ∀ T ∈ subgraphCopies G H, U ⊆ subgraphDomFinset T →
          (starMaxDegree G T - u + 1).choose (Fintype.card W - u) =
            (commonDegree G U).choose (Fintype.card W - u) := by
  classical
  set cH := (⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount (dropUniversalVerts H u)
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos hu)).ne',
    mul_comm, double_sum_sw, SimpleGraph.copyCount_top_eq_card_cliqueFinset,
    show (cH : ℝ) * (#(G.cliqueFinset u) : ℝ) = ∑ _U ∈ G.cliqueFinset u, (cH : ℝ) by
      rw [sum_const, nsmul_eq_mul, mul_comm],
    sum_eq_sum_iff_of_le fun _ hU ↦ local_ext_sum_le G hu1 hu hU]
  refine forall₂_congr fun U hU ↦ ⟨fun heq ↦ ?_, fun ⟨hne, hcnt, hθ⟩ ↦ ?_⟩
  · set extU := (subgraphCopies G H).filter (fun T ↦ U ⊆ subgraphDomFinset T)
    have hne : extU.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at heq
      exact (Nat.cast_pos.mpr (copyCount_top_fin_pos (dropUniversalVerts H u))).ne' heq.symm
    obtain ⟨hch_pos, hterm_le, hsum2⟩ := local_ext_bds G hu1 hu hU hne
    have heq_mid := le_antisymm hsum2 (heq ▸ sum_le_sum hterm_le)
    have heq_terms := (sum_eq_sum_iff_of_le hterm_le).mp (heq.trans heq_mid.symm)
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_eq_iff hch_pos.ne'] at heq_mid
    have heq_cnt : #extU = (commonDegree G U).choose (Fintype.card W - u) * cH := by
      exact_mod_cast (by linarith : (#extU : ℝ) =
        (cH : ℝ) * ((commonDegree G U).choose (Fintype.card W - u) : ℝ)).trans (mul_comm ..)
    rw [card_filter_subgraphCopies_eq_copyCount G H hu hU] at heq_cnt
    refine ⟨hne, heq_cnt, fun T hT hUdom ↦ ?_⟩
    have hTw := heq_terms T (mem_filter.mpr ⟨hT, hUdom⟩)
    have hposT := (Nat.cast_pos (α := ℝ).mpr (starAuxWeight_denom_pos hu1
      (hu.trans (card_le_univ _)) (sub_one_le_starMaxDegree G rfl (hu1.trans hu) hT))).ne'
    have hch_ne := hch_pos.ne'; rw [starWeight_def, starAuxWeight_def] at hTw
    field_simp at hTw; exact_mod_cast hTw.symm
  · have hpos : 0 < #((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T) :=
      card_pos.mpr hne
    rw [card_filter_subgraphCopies_eq_copyCount G H hu hU, hcnt] at hpos
    have hch_ne : ((commonDegree G U).choose (Fintype.card W - u) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hpos; exact Nat.lt_irrefl 0 hpos
    rw [sum_congr rfl (g := fun _ ↦ 1 / ((commonDegree G U).choose (Fintype.card W - u) : ℝ))
      (fun T hT ↦ by
        rw [starWeight_def, starAuxWeight_def, hθ T (mem_filter.mp hT).1 (mem_filter.mp hT).2]),
      sum_const, nsmul_eq_mul, mul_one_div, card_filter_subgraphCopies_eq_copyCount G H hu hU,
      hcnt]; push_cast; exact mul_div_cancel_left₀ (cH : ℝ) hch_ne
private lemma mem_cl_sing [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    ({v} : Finset V) ∈ G.cliqueFinset 1 := G.mem_cliqueFinset_iff.mpr ⟨by simp, card_singleton v⟩
private lemma singleton_ext_bot [DecidableEq V] [DecidableRel G.Adj] {H : SimpleGraph W}
    (hu : 1 ≤ #(universalFinset H)) (hdrop : ∀ a b, ¬ (dropUniversalVerts H 1).Adj a b) (v : V) :
    #((subgraphCopies G H).filter fun T ↦ ({v} : Finset V) ⊆ subgraphDomFinset T) =
      (G.degree v).choose (Fintype.card W - 1) *
        (⊤ : SimpleGraph (Fin (Fintype.card W - 1))).copyCount (dropUniversalVerts H 1) := by
  have hcnt : (G.induce (G.commonNeighborsFinset {v} : Set V)).copyCount
      (dropUniversalVerts H 1) = (commonDegree G {v}).choose (Fintype.card W - 1) *
        (⊤ : SimpleGraph (Fin (Fintype.card W - 1))).copyCount (dropUniversalVerts H 1) := by
    rw [← card_cn]; exact cc_eq_of_all fun _ _ _ ⟨_, _, _, h, _, _⟩ ↦ False.elim (hdrop _ _ h)
  rw [card_filter_subgraphCopies_eq_copyCount G H hu (mem_cl_sing G v), hcnt,
    commonDegree_singleton]
/-- **Case 1 Equality (`H ≃g S_{t-1}`, `3 ≤ t`)**: equality holds iff `∀ v, t - 1 ≤ G.degree v`.
-/
theorem sum_starWeight_eq_iff_of_starGraph [DecidableRel G.Adj] {H : SimpleGraph W} {t u : ℕ}
    {r : Fin t} (ht : 3 ≤ t) (htW : Fintype.card W = t) (hu1 : 1 ≤ u)
    (hu : u ≤ #(universalFinset H)) (hstar : Nonempty (H ≃g starGraph r)) :
    (∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ)) ↔
      ∀ v : V, t - 1 ≤ G.degree v := by
  classical
  obtain ⟨φH⟩ := hstar
  have hdom1 :=
    (card_universalFinset_congr φH).trans (card_universalFinset_starGraph_of_three_le ht r)
  have hu_eq : u = 1 := by omega
  subst hu_eq; subst htW; rw [local_eq_iff G (le_refl 1) hu]
  have hdrop_bot : ∀ a b, ¬ (dropUniversalVerts H 1).Adj a b := by
    have hc_u : H.IsUniversal (φH.symm r) := fun w hw ↦ φH.map_rel_iff.mp <| by
      rw [φH.apply_symm_apply]
      exact isUniversal_starGraph_self fun h ↦ hw (by simpa using congrArg φH.symm h)
    let iso1 := dropUniversalVertsIsoInduceCompl (H := H) (u := 1) (U := {φH.symm r})
      (Set.singleton_subset_iff.mpr hc_u) (Set.ncard_singleton _)
    intro a b hab
    exact (starGraph_adj.mp (φH.map_rel_iff.mpr (iso1.map_rel_iff.mpr hab))).2.elim
      (fun ha ↦ (iso1 a).2 (by simpa using congrArg φH.symm ha))
      fun hb ↦ (iso1 b).2 (by simpa using congrArg φH.symm hb)
  have hdom_eq {T : G.Subgraph} (hTc : T ∈ subgraphCopies G H) {v : V}
      (hv : ({v} : Finset V) ⊆ subgraphDomFinset T) : subgraphDomFinset T = {v} :=
    (eq_of_subset_of_card_le hv
      (by rw [(card_subgraphDomFinset_eq_of_mem_subgraphCopies hTc).trans hdom1]; rfl)).symm
  refine ⟨fun h v ↦ ?_, fun hdeg U hU ↦ ?_⟩
  · obtain ⟨⟨T, hT⟩, _, _⟩ := h {v} (mem_cl_sing G v); rcases mem_filter.mp hT with ⟨hTc, hvd⟩
    have hle := sub_one_le_starMaxDegree G rfl (by omega) hTc
    rwa [starMaxDegree_def, hdom_eq hTc hvd, sup_singleton] at hle
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (G.mem_cliqueFinset_iff.mp hU).card_eq
    have hext := singleton_ext_bot G hu hdrop_bot v
    refine ⟨card_pos.mp (hext ▸ Nat.mul_pos (Nat.choose_pos (hdeg v)) (copyCount_top_fin_pos _)),
      by rw [← card_filter_subgraphCopies_eq_copyCount G H hu hU, hext, commonDegree_singleton],
      fun T hTc hvdom ↦ by
        rw [starMaxDegree_def, hdom_eq hTc hvdom, sup_singleton, commonDegree_singleton,
          show G.degree v - 1 + 1 = G.degree v by have := hdeg v; omega]⟩
/-- `minDegree` formulation of `sum_starWeight_eq_iff_of_starGraph` on nonempty graphs `G`. -/
theorem sum_starWeight_eq_iff_minDegree_of_starGraph [Nonempty V] [DecidableRel G.Adj]
    {H : SimpleGraph W} {t u : ℕ} {r : Fin t} (ht : 3 ≤ t) (htW : Fintype.card W = t)
    (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) (hstar : Nonempty (H ≃g starGraph r)) :
    (∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ)) ↔
      t - 1 ≤ G.minDegree :=
  (sum_starWeight_eq_iff_of_starGraph G ht htW hu1 hu hstar).trans
    ⟨fun h ↦ by obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; exact hv ▸ h v,
      fun h v ↦ h.trans (G.minDegree_le_degree v)⟩
/-- **Case 2 Equality (`H ≃g S_1`, `t = 2`, `u = 1`)**: no isolated vertices & regular components.
-/
theorem sum_starWeight_eq_iff_of_starGraph_one [DecidableEq V] [DecidableRel G.Adj]
    {H : SimpleGraph W} (htW : Fintype.card W = 2)
    (hstar : Nonempty (H ≃g starGraph (0 : Fin 2))) :
    (∑ T ∈ subgraphCopies G H, starWeight G 2 1 T =
      (((⊤ : SimpleGraph (Fin (2 - 1))).copyCount (dropUniversalVerts H 1) : ℝ) /
        ((#(universalFinset H)).choose 1 : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin 1)) : ℝ)) ↔
      (∀ v : V, 1 ≤ G.degree v) ∧
        ∀ C : G.ConnectedComponent, ∃ d : ℕ, (G.induce C.supp).IsRegularOfDegree d := by
  classical
  obtain ⟨φH⟩ := hstar
  have hdom2 := (card_universalFinset_congr φH).trans (card_universalFinset_starGraph_two 0)
  have hu : 1 ≤ #(universalFinset H) := by omega
  have hdrop_bot : ∀ a b, ¬ (dropUniversalVerts H 1).Adj a b := fun a b h ↦
    (dropUniversalVerts H 1).ne_of_adj h (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  have hdeg_ind (C : G.ConnectedComponent) (x : C.supp) :
      (G.induce C.supp).degree x = G.degree x.1 := by
    simp only [← card_neighborFinset_eq_degree]
    exact card_nbij Subtype.val (fun _ hy ↦ by simpa using hy) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun z hz ↦ ⟨⟨z, (ConnectedComponent.mem_supp_iff C z).mpr
        (((ConnectedComponent.mem_supp_iff C x.1).mp x.2) ▸
          ConnectedComponent.eq.mpr ((G.mem_neighborFinset _ _).mp hz).symm.reachable)⟩,
        by simpa using (G.mem_neighborFinset _ _).mp hz, rfl⟩
  have hcomp_iff : (∀ C : G.ConnectedComponent, ∃ d : ℕ, (G.induce C.supp).IsRegularOfDegree d) ↔
      ∀ a b : V, G.Adj a b → G.degree a = G.degree b :=
    ⟨fun hreg a b hab ↦ by
      obtain ⟨d, hd⟩ := hreg (G.connectedComponentMk a)
      have ha : a ∈ (G.connectedComponentMk a).supp :=
        (ConnectedComponent.mem_supp_iff _ a).mpr rfl
      have hb : b ∈ (G.connectedComponentMk a).supp :=
        (ConnectedComponent.mem_supp_iff _ b).mpr (ConnectedComponent.eq.mpr hab.symm.reachable)
      rw [← hdeg_ind _ ⟨a, ha⟩, ← hdeg_ind _ ⟨b, hb⟩, hd ⟨a, ha⟩, hd ⟨b, hb⟩],
     fun heq C ↦ by
      induction C using ConnectedComponent.ind with | h v₀ =>
      have hwalk : ∀ {z : V}, G.Walk v₀ z → G.degree v₀ = G.degree z := fun q ↦ by
        induction q with | nil => rfl | cons h _ ih => exact (heq _ _ h).trans ih
      refine ⟨G.degree v₀, fun x ↦ (hdeg_ind _ x).trans ?_⟩
      obtain ⟨p⟩ :=
        (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ x.1).mp x.2)).symm
      exact (hwalk p).symm⟩
  rw [hcomp_iff, ← htW, local_eq_iff G (le_refl 1) hu]
  have hch1 (d : ℕ) : d.choose (Fintype.card W - 1) = d := htW ▸ Nat.choose_one_right d
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun a b hab ↦ ?_⟩, fun ⟨hdeg, hadj_eq⟩ U hU ↦ ?_⟩
  · obtain ⟨hne, _, _⟩ := h {v} (mem_cl_sing G v)
    have hpos := (singleton_ext_bot G hu hdrop_bot v).symm ▸ card_pos.mpr hne
    rw [hch1] at hpos; by_contra h0; rw [show G.degree v = 0 by omega, zero_mul] at hpos; omega
  · have hcl_ab : ({a, b} : Finset V) ∈ G.cliqueFinset 2 := G.mem_cliqueFinset_iff.mpr <|
      G.isNClique_iff.mpr ⟨by simp [IsClique, Set.Pairwise, hab, hab.symm], card_pair hab.ne⟩
    let T₀ := (subgraphCopiesTopEquivCliqueFinset G 2).symm ⟨{a, b}, hcl_ab⟩
    let isoTop : starGraph (0 : Fin 2) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Equiv.refl _, map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;> simp [starGraph_adj] }
    have hT₀H : T₀.1 ∈ subgraphCopies G H :=
      mem_subgraphCopies_iff.mpr ⟨(φH.trans isoTop).trans (mem_subgraphCopies_iff.mp T₀.2).some⟩
    have hθa := (h {a} (mem_cl_sing G a)).2.2 T₀.1 hT₀H (by simp [T₀])
    have hθb := (h {b} (mem_cl_sing G b)).2.2 T₀.1 hT₀H (by simp [T₀])
    rw [hch1, hch1, commonDegree_singleton] at hθa hθb
    have := sub_one_le_starMaxDegree G htW (by omega) hT₀H; omega
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (G.mem_cliqueFinset_iff.mp hU).card_eq
    have hext := singleton_ext_bot G hu hdrop_bot v
    refine ⟨card_pos.mp
      (by rw [hext, hch1]; exact Nat.mul_pos (hdeg v) (copyCount_top_fin_pos _)),
      by rw [← card_filter_subgraphCopies_eq_copyCount G H hu hU, hext, commonDegree_singleton],
      fun T _ hvdom ↦ ?_⟩
    rw [hch1, hch1, commonDegree_singleton]; have hv_in := hvdom (mem_singleton_self v)
    have hsup_eq : starMaxDegree G T = G.degree v := starMaxDegree_def G T ▸ le_antisymm
      (Finset.sup_le fun w hw ↦ if hvw : v = w then hvw ▸ le_rfl else (hadj_eq v w (T.adj_sub
        (adj_of_mem_subgraphDomFinset hv_in (subgraphDomFinset_subset_verts T hw) hvw))).symm.le)
      (le_sup (f := fun z ↦ G.degree z) hv_in)
    rw [hsup_eq]; have := hdeg v; omega

section Case3
variable [DecidableEq V] [DecidableRel G.Adj]
/-- **Claim 1**: under equality (`u < t`), any neighbor `x ∉ U` of `v ∈ U` lies in `N_G(U)`. -/
theorem mem_commonNeighborsFinset_of_starWeight_eq {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) (hut : u < t)
    (heq : ∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ))
    {U : Finset V} (hU : U ∈ G.cliqueFinset u) {v x : V} (hvU : v ∈ U) (hxU : x ∉ U)
    (hadj : G.Adj v x) : x ∈ G.commonNeighborsFinset U := by
  classical
  subst ht; by_contra hxCN; obtain ⟨⟨T, hT⟩, _, hθ⟩ := (local_eq_iff G hu1 hu).mp heq U hU
  rcases mem_filter.mp hT with ⟨hTc, hUdom⟩
  have hUcard : #U = u := (G.mem_cliqueFinset_iff.mp hU).card_eq
  have hdeg : commonDegree G U + (u - 1) + 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, commonDegree_def, ← hUcard, ← card_erase_of_mem hvU,
      ← card_union_of_disjoint ((disjoint_commonNeighborsFinset G U).symm.mono_right
        (erase_subset v U)), ← card_insert_of_notMem (by rw [mem_union, not_or]; exact ⟨hxCN,
        fun h ↦ hxU (mem_of_mem_erase h)⟩)]
    exact card_le_card fun z hz ↦ (G.mem_neighborFinset v z).mpr <|
      (mem_insert.mp hz).elim (fun h ↦ h ▸ hadj) fun hz' ↦ (mem_union.mp hz').elim
        (fun hzCN ↦ (G.mem_commonNeighborsFinset.mp hzCN) v hvU) fun hzEr ↦ T.adj_sub
          (adj_of_mem_subgraphDomFinset (hUdom hvU)
            (subgraphDomFinset_subset_verts T (hUdom (mem_erase.mp hzEr).2))
            (mem_erase.mp hzEr).1.symm)
  have hsup := starMaxDegree_def G T ▸ le_sup (f := fun w ↦ G.degree w) (hUdom hvU)
  have hle_cd := le_cd_ext G hu hU ⟨T, hT⟩
  have hlt_w := strictAntiOn_starAuxWeight hu1 hut (Set.mem_Ici.mpr (by omega))
    (Set.mem_Ici.mpr (by omega)) (by omega : commonDegree G U + u - 1 < starMaxDegree G T)
  rw [starAuxWeight_def, starAuxWeight_def,
    show commonDegree G U + u - 1 - u + 1 = commonDegree G U by omega, hθ T hTc hUdom] at hlt_w
  exact lt_irrefl _ hlt_w
private lemma isClique_union_cn {U : Finset V} (hclU : G.IsClique (U : Set V))
    (hpair : ∀ x ∈ G.commonNeighborsFinset U, ∀ y ∈ G.commonNeighborsFinset U,
      x ≠ y → G.Adj x y) : G.IsClique ((U ∪ G.commonNeighborsFinset U : Finset V) : Set V) := by
  intro x hx y hy hxy; rw [coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hx hy
  rcases hx with hxU | hxCN <;> rcases hy with hyU | hyCN
  exacts [hclU hxU hyU hxy, (G.mem_commonNeighborsFinset.mp hyCN) x hxU,
    ((G.mem_commonNeighborsFinset.mp hxCN) y hyU).symm, hpair x hxCN y hyCN hxy]
/-- **Claim 2**: when `2 ≤ u < t` and equality holds, `U ∪ N_G(U)` forms a clique in `G`. -/
theorem isClique_union_commonNeighborsFinset_of_two_le {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu2 : 2 ≤ u) (hu : u ≤ #(universalFinset H)) (hut : u < t)
    (heq : ∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ))
    {U : Finset V} (hU : U ∈ G.cliqueFinset u) :
    G.IsClique ((U ∪ G.commonNeighborsFinset U : Finset V) : Set V) := by
  rcases G.isNClique_iff.mp (G.mem_cliqueFinset_iff.mp hU) with ⟨hclU, hUcard⟩
  refine isClique_union_cn G hclU fun x hxCN y hyCN hxy ↦ ?_; by_contra hnot_adj
  obtain ⟨v, hvU⟩ := card_pos.mp (by omega : 0 < #U)
  obtain ⟨w, hwEr⟩ := card_pos.mp (by rw [card_erase_of_mem hvU]; omega : 0 < #(U.erase v))
  have hU'_mem : insert x (U.erase v) ∈ G.cliqueFinset u := G.mem_cliqueFinset_iff.mpr <|
    G.isNClique_iff.mpr ⟨fun a ha b hb hab ↦ by
      rw [mem_coe, mem_insert] at ha hb; rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      exacts [absurd rfl hab, ((G.mem_commonNeighborsFinset.mp hxCN) b
        (mem_of_mem_erase hb')).symm, (G.mem_commonNeighborsFinset.mp hxCN) a
        (mem_of_mem_erase ha'), hclU (mem_of_mem_erase ha') (mem_of_mem_erase hb') hab],
      by rw [card_insert_of_notMem (fun h ↦ not_mem_cn G hxCN (mem_of_mem_erase h)),
        card_erase_of_mem hvU]; omega⟩
  have hyCN' := mem_commonNeighborsFinset_of_starWeight_eq G ht (by omega) hu hut heq hU'_mem
    (mem_insert_of_mem hwEr) (by rw [mem_insert, not_or]; exact ⟨hxy.symm,
      fun h ↦ not_mem_cn G hyCN (mem_of_mem_erase h)⟩)
    ((G.mem_commonNeighborsFinset.mp hyCN) w (mem_erase.mp hwEr).2)
  exact hnot_adj ((G.mem_commonNeighborsFinset.mp hyCN') x (mem_insert_self x _))
/-- **Claim 3**: when `1 ≤ u < t`, `H^{\downarrow u}` has an edge, and equality holds,
`U ∪ N_G(U)` forms a clique in `G`. -/
theorem isClique_union_commonNeighborsFinset_of_exists_adj {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H))
    (hedg : ∃ a b : Fin (Fintype.card W - u), (dropUniversalVerts H u).Adj a b)
    (heq : ∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ))
    {U : Finset V} (hU : U ∈ G.cliqueFinset u) :
    G.IsClique ((U ∪ G.commonNeighborsFinset U : Finset V) : Set V) := by
  subst ht; refine isClique_union_cn G (G.mem_cliqueFinset_iff.mp hU).isClique
    fun x hxCN y hyCN hxy ↦ ?_; by_contra hnot_adj; obtain ⟨_, _, hab⟩ := hedg
  obtain ⟨hne, hcnt, _⟩ := (local_eq_iff G hu1 hu).mp heq U hU
  have hlt := cc_lt_of_nadj (Q := G.induce (G.commonNeighborsFinset U : Set V))
    (by rw [card_cn]; exact le_cd_ext G hu hU hne) hab
    (a := ⟨x, hxCN⟩) (b := ⟨y, hyCN⟩) (Subtype.coe_ne_coe.mp hxy) hnot_adj
  rw [card_cn] at hlt; omega
/-- **Case 3 Equality (`2 ≤ u` or `H` not a star, `u < t`)**: equality holds iff every component
containing a `u`-clique is a clique of order `≥ t`. -/
theorem sum_starWeight_eq_iff_of_two_le_or_not_starGraph {H : SimpleGraph W} {t u : ℕ}
    (ht : Fintype.card W = t) (hu1 : 1 ≤ u) (hu : u ≤ #(universalFinset H)) (hut : u < t)
    (hcase : 2 ≤ u ∨ ∀ c : W, H ≠ starGraph c) :
    (∑ T ∈ subgraphCopies G H, starWeight G t u T =
      (((⊤ : SimpleGraph (Fin (t - u))).copyCount (dropUniversalVerts H u) : ℝ) /
        ((#(universalFinset H)).choose u : ℝ)) * (G.copyCount (⊤ : SimpleGraph (Fin u)) : ℝ)) ↔
      ∀ C : G.ConnectedComponent, (∃ U ∈ G.cliqueFinset u, (U : Set V) ⊆ C.supp) →
        G.IsClique C.supp ∧ t ≤ C.supp.ncard := by
  classical
  subst ht; refine ⟨fun heq C ⟨U, hU, hUC⟩ ↦ ?_, fun hcomp ↦ ?_⟩
  · have hcl_all : ∀ U' ∈ G.cliqueFinset u,
        G.IsClique ((U' ∪ G.commonNeighborsFinset U' : Finset V) : Set V) := fun U' hU' ↦
      hu1.lt_or_eq.elim
        (fun hu2 ↦ isClique_union_commonNeighborsFinset_of_two_le G rfl hu2 hu hut heq hU')
        fun h1 ↦ by
          subst h1
          exact isClique_union_commonNeighborsFinset_of_exists_adj G rfl (le_refl 1) hu
            (exists_adj_dropUniversalVerts_one_of_not_starGraph (hu1.trans hu)
              (hcase.resolve_left (by omega))) heq hU'
    set K : Finset V := U ∪ G.commonNeighborsFinset U; have hclK := hcl_all U hU
    obtain ⟨hne, _, _⟩ := (local_eq_iff G hu1 hu).mp heq U hU
    have hUcard : #U = u := (G.mem_cliqueFinset_iff.mp hU).card_eq
    have hK_card : Fintype.card W ≤ #K := by
      have := le_cd_ext G hu hU hne
      rw [card_union_of_disjoint (disjoint_commonNeighborsFinset G U), hUcard, ← commonDegree_def]
      omega
    obtain ⟨v₀, hv₀U⟩ := card_pos.mp (by omega : 0 < #U)
    have hC_eq := (ConnectedComponent.mem_supp_iff C v₀).mp (hUC hv₀U)
    have hK_sub_C : (K : Set V) ⊆ C.supp := fun x hx ↦ (mem_union.mp hx).elim (fun h ↦ hUC h)
      fun hxCN ↦ (ConnectedComponent.mem_supp_iff C x).mpr (hC_eq ▸ ConnectedComponent.eq.mpr
        ((G.mem_commonNeighborsFinset.mp hxCN) v₀ hv₀U).symm.reachable)
    have memCN1 {a b : V} : a ∈ G.commonNeighborsFinset {b} ↔ G.Adj b a := by
      simp [G.mem_commonNeighborsFinset]
    have hclosed : ∀ y ∈ K, ∀ z : V, G.Adj y z → z ∈ K := fun y hyK z hyz ↦ by
      by_contra hzK; rcases eq_or_lt_of_le hu1 with rfl | hu2
      · obtain ⟨w, rfl⟩ := card_eq_one.mp hUcard; have hcl_y := hcl_all {y} (mem_cl_sing G y)
        rcases mem_union.mp hyK with hyw | hyCN
        · exact hzK (mem_union_right _ (memCN1.mpr (mem_singleton.mp hyw ▸ hyz)))
        · exact if hzw : z = w then hzK (hzw ▸ mem_union_left _ (mem_singleton_self w))
            else hzK (mem_union_right _ (memCN1.mpr (hcl_y
              (mem_union_right _ (memCN1.mpr (memCN1.mp hyCN).symm))
              (mem_union_right _ (memCN1.mpr hyz)) (Ne.symm hzw))))
      · refine hzK (mem_union_right _ (G.mem_commonNeighborsFinset.mpr fun w hwU ↦ ?_))
        by_cases hwy : w = y; · exact hwy ▸ hyz
        have hpair_sub : ({w, y} : Finset V) ⊆ K := fun a ha ↦ (mem_insert.mp ha).elim
          (fun h ↦ h ▸ mem_union_left _ hwU) fun ha' ↦ mem_singleton.mp ha' ▸ hyK
        obtain ⟨U₁, hpair_U₁, hU₁K, hU₁card⟩ := exists_subsuperset_card_eq hpair_sub
          (by rw [card_pair hwy]; exact hu2) (hu.trans ((card_le_univ _).trans hK_card))
        have hU₁_cl : U₁ ∈ G.cliqueFinset u := G.mem_cliqueFinset_iff.mpr
          (G.isNClique_iff.mpr ⟨hclK.subset (Finset.coe_subset.mpr hU₁K), hU₁card⟩)
        exact (G.mem_commonNeighborsFinset.mp (mem_commonNeighborsFinset_of_starWeight_eq G rfl
          hu1 hu hut heq hU₁_cl (hpair_U₁ (mem_insert_of_mem (mem_singleton_self y)))
          (fun hz1 ↦ hzK (hU₁K hz1)) hyz)) w (hpair_U₁ (mem_insert_self w _))
    have hC_sub_K : C.supp ⊆ (K : Set V) := fun z hz ↦ by
      obtain ⟨p⟩ :=
        ConnectedComponent.eq.mp (hC_eq.trans ((ConnectedComponent.mem_supp_iff C z).mp hz).symm)
      have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∈ K := fun q ↦ by
        induction q with | nil => exact id | cons h _ ih => exact fun ha ↦ ih (hclosed _ ha _ h)
      exact hwalk p (mem_union_left _ hv₀U)
    rw [Set.Subset.antisymm hC_sub_K hK_sub_C, Set.ncard_coe_finset]; exact ⟨hclK, hK_card⟩
  · rw [local_eq_iff G hu1 hu]; intro U hU
    have hUcard : #U = u := (G.mem_cliqueFinset_iff.mp hU).card_eq
    obtain ⟨v₀, hv₀U⟩ := card_pos.mp (by omega : 0 < #U); let C := G.connectedComponentMk v₀
    have hUC : (U : Set V) ⊆ C.supp := fun w hwU ↦ (ConnectedComponent.mem_supp_iff C w).mpr <|
      ConnectedComponent.eq.mpr <| if hwv : w = v₀ then hwv ▸ .rfl
        else ((G.mem_cliqueFinset_iff.mp hU).isClique hwU hv₀U hwv).reachable
    obtain ⟨hclC, hcardC⟩ := hcomp C ⟨U, hU, hUC⟩
    have hCN_eq : G.commonNeighborsFinset U = C.supp.toFinset \ U := by
      ext z; rw [G.mem_commonNeighborsFinset, mem_sdiff, Set.mem_toFinset]
      exact ⟨fun h ↦ ⟨(ConnectedComponent.mem_supp_iff C z).mpr
          (ConnectedComponent.eq.mpr ((h v₀ hv₀U).symm).reachable),
          fun hzU ↦ G.loopless.irrefl z (h z hzU)⟩,
        fun ⟨hzC, hzU⟩ v hvU ↦ hclC (hUC hvU) hzC fun hvz ↦ hzU (hvz ▸ hvU)⟩
    have hcl_ind : (G.induce (G.commonNeighborsFinset U : Set V)).IsClique Set.univ :=
      fun z₁ _ z₂ _ hab ↦ hclC ((ConnectedComponent.mem_supp_iff C z₁.1).mpr
          (ConnectedComponent.eq.mpr
            ((G.mem_commonNeighborsFinset.mp z₁.2 v₀ hv₀U).symm).reachable))
        ((ConnectedComponent.mem_supp_iff C z₂.1).mpr (ConnectedComponent.eq.mpr
          ((G.mem_commonNeighborsFinset.mp z₂.2 v₀ hv₀U).symm).reachable))
        (Subtype.coe_ne_coe.mpr hab)
    have hcnt := copyCount_eq_card_choose_mul_of_isClique hcl_ind (dropUniversalVerts H u)
    rw [card_cn] at hcnt
    have hr_card : #C.supp.toFinset = C.supp.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hcd_eq : commonDegree G U = C.supp.ncard - u := by
      rw [commonDegree_def, hCN_eq,
        card_sdiff_of_subset (fun _ hz ↦ Set.mem_toFinset.mpr (hUC hz)), hr_card, hUcard]
    have hpos : 0 < #((subgraphCopies G H).filter fun T ↦ U ⊆ subgraphDomFinset T) := by
      rw [card_filter_subgraphCopies_eq_copyCount G H hu hU, hcnt, hcd_eq]
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (copyCount_top_fin_pos _)
    refine ⟨card_pos.mp hpos, hcnt, fun T _ hUdom ↦ ?_⟩
    have hdegC (w : V) (hwC : w ∈ C.supp) : G.degree w = C.supp.ncard - 1 := by
      have hN : G.neighborFinset w = C.supp.toFinset.erase w := by
        ext z; rw [G.mem_neighborFinset, mem_erase, Set.mem_toFinset]
        exact ⟨fun hadj ↦ ⟨hadj.ne.symm, (ConnectedComponent.mem_supp_iff C z).mpr
          (((ConnectedComponent.mem_supp_iff C w).mp hwC) ▸
            ConnectedComponent.eq.mpr hadj.symm.reachable)⟩,
          fun ⟨hne, hzC⟩ ↦ hclC hwC hzC hne.symm⟩
      rw [← card_neighborFinset_eq_degree, hN, card_erase_of_mem (Set.mem_toFinset.mpr hwC),
        hr_card]
    have hθ_eq : starMaxDegree G T = C.supp.ncard - 1 := starMaxDegree_def G T ▸ le_antisymm
      (Finset.sup_le fun w hw ↦ (hdegC w (if hwv : w = v₀ then hwv ▸ hUC hv₀U else
        (ConnectedComponent.mem_supp_iff C w).mpr (ConnectedComponent.eq.mpr (T.adj_sub
          (adj_of_mem_subgraphDomFinset (hUdom hv₀U) (subgraphDomFinset_subset_verts T hw)
            (Ne.symm hwv))).symm.reachable))).le)
      ((hdegC v₀ (hUC hv₀U)).symm.trans_le (le_sup (f := fun z ↦ G.degree z) (hUdom hv₀U)))
    rw [hθ_eq, hcd_eq, show C.supp.ncard - 1 - u + 1 = C.supp.ncard - u by omega]
end Case3
end ExtensionAndUpperBound

/-! ### 4. Boundary Counterexamples (`diamondGraph` and `pathGraph 3`) -/
/-- The `4`-vertex diamond graph $K_4 - e$, obtained by deleting edge `{2, 3}` from `K_4`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
/-- Definitional unfolding of `diamondGraph`. -/
theorem diamondGraph_def :
    diamondGraph = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)} := rfl
/-- Adjacency characterization in `diamondGraph`. -/
@[simp, grind =] theorem diamondGraph_adj {u v : Fin 4} :
    diamondGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(2, 3) := by
  simp [diamondGraph_def, deleteEdges_adj]
/-- Decidable adjacency instance for `diamondGraph`. -/
local instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ diamondGraph_adj.symm
/-- `diamondGraph` has `2` dominating vertices (`0` and `1`). -/
theorem card_universalFinset_diamondGraph : #(universalFinset diamondGraph) = 2 := by
  suffices universalFinset diamondGraph = {0, 1} by rw [this]; decide
  ext v; rw [mem_universalFinset_iff]; fin_cases v <;> simp [IsUniversal, Fin.forall_fin_succ]
/-- **Discrepancy 4a Counterexample**: on `diamondGraph` (`K_4 - e`, minimum degree `2`) with
`H = starGraph (0 : Fin 3)` (`S_2`, `t = 3, u = 1`), the `S_2`-copy `T` centered at `2` with
leaves `{0, 1}` satisfies `starMaxDegree diamondGraph T = 2 < 3 = starContainmentSize diamondGraph
T`, and replacing `starMaxDegree` by `starContainmentSize` makes the weight sum strictly `< 4`. -/
theorem diamondGraph_starContainment_counterexample :
    (∀ v : Fin 4, 2 ≤ diamondGraph.degree v) ∧
    (∃ T ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)),
      T.verts = ({0, 1, 2} : Set (Fin 4)) ∧ subgraphDomFinset T = {2} ∧
      starMaxDegree diamondGraph T = 2 ∧ starContainmentSize diamondGraph T = 3) ∧
    ∑ T ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)),
        starAuxWeight 3 1 (starContainmentSize diamondGraph T) < 4 ∧
    ∑ T ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)),
        starWeight diamondGraph 3 1 T = 4 := by
  classical
  have hdeg : ∀ v : Fin 4, 2 ≤ diamondGraph.degree v := by decide
  have hdom1 := card_universalFinset_starGraph_of_three_le (le_refl 3) 0
  have hsum_dom : ∑ T ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)),
      starWeight diamondGraph 3 1 T = 4 := by
    have hdrop : (⊤ : SimpleGraph (Fin (3 - 1))).copyCount
        (dropUniversalVerts (starGraph (0 : Fin 3)) 1) = 1 := by
      rw [copyCount_iso_congr .refl (dropUniversalVertsStarGraphOneIso 0),
        SimpleGraph.copyCount_bot]
    rw [(sum_starWeight_eq_iff_of_starGraph diamondGraph (le_refl 3) (Fintype.card_fin 3)
      (le_refl 1) (by rw [hdom1]) ⟨Iso.refl⟩).mpr hdeg, hdom1, hdrop, copyCount_top_fin_one,
      Fintype.card_fin]; norm_num
  let T₂ : diamondGraph.Subgraph :=
    { verts := ({0, 1, 2} : Set (Fin 4))
      Adj := fun x y ↦ (x = 2 ∧ (y = 0 ∨ y = 1)) ∨ (y = 2 ∧ (x = 0 ∨ x = 1))
      adj_sub := fun {a b} h ↦ by fin_cases a <;> fin_cases b <;> simp_all
      edge_vert := fun {a b} h ↦ by rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
      symm := ⟨fun _ _ h ↦ h.elim .inr .inl⟩ }
  let f2 : Fin 3 → T₂.verts := ![⟨2, by simp [T₂]⟩, ⟨0, by simp [T₂]⟩, ⟨1, by simp [T₂]⟩]
  let g2 : T₂.verts → Fin 3 := fun x ↦ if x.1 = 2 then 0 else if x.1 = 0 then 1 else 2
  have hT₂ : T₂ ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)) :=
    mem_subgraphCopies_iff.mpr ⟨{
      toEquiv := ⟨f2, g2, fun a ↦ by fin_cases a <;> rfl, fun ⟨x, hx⟩ ↦ by
        fin_cases x <;> first | exact absurd hx (by decide) | simp [f2, g2]⟩
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [f2, T₂, starGraph_adj] }⟩
  have hT₂_dom : subgraphDomFinset T₂ = {2} := by
    ext x; rw [mem_subgraphDomFinset_iff, mem_singleton]
    refine ⟨fun ⟨hx, hu⟩ ↦ ?_, fun h ↦ ⟨h ▸ by simp [T₂], fun ⟨y, hyT⟩ hne ↦ by
      subst h; fin_cases y <;> first | exact absurd hyT (by decide) |
        exact absurd (Subtype.ext rfl) hne | simp [T₂]⟩⟩
    fin_cases x
    exacts [absurd (@hu ⟨1, by simp [T₂]⟩ (by intro h; cases h)) (by simp [T₂]),
      absurd (@hu ⟨0, by simp [T₂]⟩ (by intro h; cases h)) (by simp [T₂]), rfl,
      absurd hx (by decide)]
  have hθ₂ : starMaxDegree diamondGraph T₂ = 2 := by
    rw [starMaxDegree_def, hT₂_dom, sup_singleton]; decide
  have hcont₂ : starContainmentSize diamondGraph T₂ = 3 := by
    have hupp : ∀ k ∈ {k : ℕ | ∃ v ∈ T₂.verts, ∃ S : diamondGraph.Subgraph,
        T₂.verts ⊆ S.verts ∧ S.verts ⊆ insert v (diamondGraph.neighborSet v) ∧
          Nonempty (starGraph (0 : Fin (k + 1)) ≃g S.coe)}, k ≤ 3 :=
      fun k ⟨_, _, S, _, _, ⟨ψ⟩⟩ ↦ by
        have hc := (Fintype.card_congr ψ.toEquiv).symm.trans (Fintype.card_fin _)
        have := Fintype.card_subtype_le (· ∈ S.verts); rw [hc, Fintype.card_fin] at this; omega
    let S₀ : diamondGraph.Subgraph :=
      { verts := Set.univ, Adj := (starGraph 0).Adj, edge_vert := fun _ ↦ Set.mem_univ _
        adj_sub := fun {a b} h ↦ by fin_cases a <;> fin_cases b <;> simp_all
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    have hN0 : insert (0 : Fin 4) (diamondGraph.neighborSet 0) = Set.univ := by
      ext x; fin_cases x <;> simp [neighborSet]
    rw [starContainmentSize_def]; refine le_antisymm (csSup_le' hupp) (le_csSup ⟨3, hupp⟩
      ⟨0, by simp [T₂], S₀, Set.subset_univ _, hN0 ▸ Set.Subset.rfl,
        ⟨{ toEquiv := (Equiv.Set.univ (Fin 4)).symm, map_rel_iff' := fun {a b} ↦ by
            fin_cases a <;> fin_cases b <;> simp [S₀, starGraph_adj] }⟩⟩)
  have hsum_lt : ∑ T ∈ subgraphCopies diamondGraph (starGraph (0 : Fin 3)),
      starAuxWeight 3 1 (starContainmentSize diamondGraph T) < 4 := (sum_lt_sum (fun T hT ↦ by
    rw [starWeight_def]
    have hθ := sub_one_le_starMaxDegree diamondGraph (Fintype.card_fin 3) (by rw [hdom1]) hT
    have hle := starMaxDegree_le_starContainmentSize diamondGraph T
    exact antitoneOn_starAuxWeight (le_refl 1) (by omega)
      (Set.mem_Ici.mpr hθ) (Set.mem_Ici.mpr (hθ.trans hle)) hle)
    ⟨T₂, hT₂, by rw [starWeight_def, hθ₂, hcont₂, starAuxWeight_def, starAuxWeight_def]; norm_num⟩
    ).trans_eq hsum_dom
  exact ⟨hdeg, ⟨T₂, hT₂, rfl, hT₂_dom, hθ₂, hcont₂⟩, hsum_lt, hsum_dom⟩
/-- **Discrepancy 4b Counterexample**: at `H = K_2` (`t = 2`) and `u = 2`, `pathGraph 3` (`P_3`)
achieves equality (`2 = 2`) in `sum_starWeight_le`, yet `¬ (pathGraph 3).IsClique Set.univ`. -/
theorem pathGraph_three_starWeight_u_eq_t_counterexample :
    2 ≤ #(universalFinset (⊤ : SimpleGraph (Fin 2))) ∧ (pathGraph 3).Connected ∧
    (∃ U ∈ (pathGraph 3).cliqueFinset 2, (U : Set (Fin 3)) ⊆ Set.univ) ∧
    (∑ T ∈ subgraphCopies (pathGraph 3) (⊤ : SimpleGraph (Fin 2)),
      starWeight (pathGraph 3) 2 2 T =
      (((⊤ : SimpleGraph (Fin (2 - 2))).copyCount
          (dropUniversalVerts (⊤ : SimpleGraph (Fin 2)) 2) : ℝ) /
        ((#(universalFinset (⊤ : SimpleGraph (Fin 2)))).choose 2 : ℝ)) *
        ((pathGraph 3).copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) ∧
    ¬ (pathGraph 3).IsClique Set.univ := by
  have hdom : #(universalFinset (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [universalFinset_top, card_univ, Fintype.card_fin]
  have hconn : (pathGraph 3).Connected := ⟨fun a b ↦ by
    have hr0 (x : Fin 3) : (pathGraph 3).Reachable 0 x := by
      fin_cases x; exacts [.rfl, Adj.reachable (by rw [pathGraph_adj]; simp),
        (Adj.reachable (by rw [pathGraph_adj]; simp : (pathGraph 3).Adj 0 1)).trans
          (Adj.reachable (by rw [pathGraph_adj]; simp : (pathGraph 3).Adj 1 2))]
    exact (hr0 a).symm.trans (hr0 b)⟩
  have hcl2 : ({0, 1} : Finset (Fin 3)) ∈ (pathGraph 3).cliqueFinset 2 :=
    (pathGraph 3).mem_cliqueFinset_iff.mpr <| (pathGraph 3).isNClique_iff.mpr
      ⟨fun a ha b hb hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj], by decide⟩
  have hedges : #((pathGraph 3).edgeFinset) = 2 := by
    suffices (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} by rw [this]; decide
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [mem_edgeFinset, pathGraph_adj]
  refine ⟨by omega, hconn, ⟨{0, 1}, hcl2, Set.subset_univ _⟩, ?_, fun hcl ↦ ?_⟩
  · rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by simp [starWeight_def, starAuxWeight_def]), sum_const,
      card_subgraphCopies_eq_copyCount, nsmul_eq_mul, mul_one,
      copyCount_dropUniversalVerts_top (le_refl 2), hdom, copyCount_top_fin_two, hedges]; norm_num
  · have hadj02 := hcl (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (2 : Fin 3)) (by decide)
    rw [pathGraph_adj] at hadj02; omega

end Papers.arxiv_2301_05678
