module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.MovesBijection
public import Papers.arxiv_2310_18923.LabeledStallings
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Counting Recurrences for Labeled `PSL(2, ℤ)`-Cyclically Reduced Graphs

Formalization of Section 4.2 (Propositions 4.4, 4.5, and 4.6) and the Section 5.4 precomputation
bound of Bassino, Nicaud, and Weil, *Random Generation of Subgroups of the Modular Group with a
Fixed Isomorphism Type* (`arXiv:2310.18923`).

## Main declarations

- **Proposition 4.4**: `prop_claim_4_mul`, `prop_claim_4_dvd`, `prop_claim_4`, `prop_claim_4_rat`,
  `prop_claim_4_pair_fiber_card`, `prop_claim_4_graph_fiber_counterexample`.
- **Proposition 4.5**: `prop_claim_5_mul`, `prop_claim_5_mul_boundary`, `prop_claim_5_mul_all`,
  `prop_claim_5_dvd`, `prop_claim_5`, `prop_claim_5_boundary`, `prop_claim_5_rat`,
  `prop_claim_5_lambda21_pair_fiber_card`, `prop_claim_5_lambda22_pair_fiber_card`,
  `prop_claim_5_lambda21_graph_fiber_counterexample`,
  `prop_claim_5_lambda22_graph_fiber_counterexample`.
- **Proposition 4.6**: `prop_claim_6_mul`, `prop_claim_6_dvd`, `prop_claim_6`, `prop_claim_6_rat`,
  `prop_claim_6_pair_fiber_card`, `prop_claim_6_graph_fiber_counterexample`.
- **Section 5.4 precomputation bound**: `card_nonzero_sCount_le`.
-/

namespace Papers.arxiv_2310_18923

public section

open Finset WeakLabeledGraph

/-! ### 1. Cardinality Helpers for Fibers and Bijections -/

private lemma card_cr {τ : CombType} (Γ : LabeledCRGraph τ) : Γ.1.verts.card = τ.n := by
  rw [← combType_n, Γ.2.2]
private lemma natCard_labeledCR (τ : CombType) : Nat.card (LabeledCRGraph τ) = sCount τ := by
  rw [sCount_def, Nat.card_eq_fintype_card]
private lemma natCard_Icc_one (n : ℕ) : Nat.card (Icc 1 n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]; omega

private lemma natCard_offDiag_Icc_one (n : ℕ) :
    Nat.card { p : ℕ × ℕ // p.1 ∈ Icc 1 n ∧ p.2 ∈ Icc 1 n ∧ p.1 ≠ p.2 } = n * (n - 1) := by
  have e : { p : ℕ × ℕ // p.1 ∈ Icc 1 n ∧ p.2 ∈ Icc 1 n ∧ p.1 ≠ p.2 } ≃ (Icc 1 n).offDiag :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨p, mem_offDiag.mpr hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, mem_offDiag.mp hp⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, offDiag_card, Nat.card_Icc,
    show n + 1 - 1 = n by omega, Nat.mul_sub_one]

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α]
    (hfin : ∀ a, Finite (β a)) (c : ℕ) (h : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a, β a) = Nat.card α * c := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a ↦ @Fintype.ofFinite (β a) (hfin a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  simp [show ∀ a, Fintype.card (β a) = c from fun a ↦ by rw [← Nat.card_eq_fintype_card, h a]]

private noncomputable def sigmaFiberEquiv {α β γ : Type*} {P : α → Type*} {Q : β → Type*}
    (e : (Σ a, P a) ≃ (Σ b, Q b) × γ) (b₀ : β) :
    { p : Σ a, P a // (e p).1.1 = b₀ } ≃ Q b₀ × γ where
  toFun := fun ⟨p, hp⟩ ↦ (hp ▸ (e p).1.2, (e p).2)
  invFun := fun ⟨q, c⟩ ↦ ⟨e.symm (⟨b₀, q⟩, c), by simp⟩
  left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
    dsimp only
    have h1 : ∀ (x : Σ b, Q b) (hx : x.1 = b₀), (⟨b₀, hx ▸ x.2⟩ : Σ b, Q b) = x := by
      rintro ⟨_, _⟩ rfl; rfl
    rw [h1 (e p).1 hp, Prod.mk.eta, e.symm_apply_apply]
  right_inv := fun ⟨q, c⟩ ↦ by
    have h2 : ∀ (x : Σ b, Q b) (hx : x = ⟨b₀, q⟩) (hp : x.1 = b₀), hp ▸ x.2 = q := by
      rintro _ rfl _; rfl
    apply Prod.ext <;> dsimp only
    · exact h2 _ (congr_arg Prod.fst (e.apply_symm_apply (⟨b₀, q⟩, c))) _
    · exact congr_arg Prod.snd (e.apply_symm_apply (⟨b₀, q⟩, c))

private def bLoopsEquiv {τ : CombType} (Γ : LabeledCRGraph τ) :
    { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v } ≃
      ↑(Γ.1.verts.filter fun v ↦ Γ.1.bEdge v = some v) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mpr hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mp hv⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma natCard_bLoops {τ : CombType} (Γ : LabeledCRGraph τ) :
    Nat.card { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v } = τ.l₃ := by
  rw [Nat.card_congr (bLoopsEquiv Γ), Nat.card_eq_fintype_card, Fintype.card_coe,
    ← combType_l₃, Γ.2.2]
private def aLoopsEquiv {τ : CombType} (Γ : LabeledCRGraph τ) :
    { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v } ≃
      ↑(Γ.1.verts.filter fun v ↦ Γ.1.aEdge v = some v) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mpr hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, mem_filter.mp hv⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma natCard_aLoops {τ : CombType} (Γ : LabeledCRGraph τ) :
    Nat.card { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v } = τ.l₂ := by
  rw [Nat.card_congr (aLoopsEquiv Γ), Nat.card_eq_fintype_card, Fintype.card_coe,
    ← combType_l₂, Γ.2.2]

private noncomputable def isoBEquiv {τ : CombType} (Γ : LabeledCRGraph τ)
    [DecidablePred fun v ↦ ∃ w, w ≠ v ∧ Γ.1.bEdge v = some w ∧ Γ.1.bEdge w = none] :
    { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
      Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none } ≃
    ↑(Γ.1.verts.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.1.bEdge v = some w ∧ Γ.1.bEdge w = none) where
  toFun := fun ⟨⟨u, w⟩, hu, _, hne, hbu, hbw⟩ ↦ ⟨u, mem_filter.mpr ⟨hu, w, hne.symm, hbu, hbw⟩⟩
  invFun := fun ⟨u, hu⟩ ↦
    have hm := mem_filter.mp hu; let w := hm.2.choose; have hw := hm.2.choose_spec
    ⟨(u, w), hm.1, (Γ.1.bEdge_mem hw.2.1).2, hw.1.symm, hw.2.1, hw.2.2⟩
  left_inv := fun ⟨⟨u, w⟩, _, _, hne, hbu, hbw⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
    have hex : ∃ z, z ≠ u ∧ Γ.1.bEdge u = some z ∧ Γ.1.bEdge z = none := ⟨w, hne.symm, hbu, hbw⟩
    exact Option.some.inj (hex.choose_spec.2.1.symm.trans hbu)
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl

private lemma natCard_isoB {τ : CombType} (Γ : LabeledCRGraph τ) :
    Nat.card { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
      Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none } = τ.k₃ := by
  classical
  rw [Nat.card_congr (isoBEquiv Γ), Nat.card_eq_fintype_card, Fintype.card_coe,
    ← combType_k₃, Γ.2.2]

private noncomputable def isoALtEquiv {τ : CombType} (Γ : LabeledCRGraph τ)
    [DecidablePred fun v ↦ ∃ w, v < w ∧ Γ.1.aEdge v = some w] :
    { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 < p.2 ∧
      Γ.1.aEdge p.1 = some p.2 } ≃
    ↑(Γ.1.verts.filter fun v ↦ ∃ w, v < w ∧ Γ.1.aEdge v = some w) where
  toFun := fun ⟨⟨u, w⟩, hu, _, hlt, hau⟩ ↦ ⟨u, mem_filter.mpr ⟨hu, w, hlt, hau⟩⟩
  invFun := fun ⟨u, hu⟩ ↦
    have hm := mem_filter.mp hu; let w := hm.2.choose; have hw := hm.2.choose_spec
    ⟨(u, w), hm.1, (Γ.1.aEdge_mem hw.2).2, hw.1, hw.2⟩
  left_inv := fun ⟨⟨u, w⟩, _, _, hlt, hau⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
    have hex : ∃ z, u < z ∧ Γ.1.aEdge u = some z := ⟨w, hlt, hau⟩
    exact Option.some.inj (hex.choose_spec.2.symm.trans hau)
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl

private lemma natCard_isoA_lt {τ : CombType} (Γ : LabeledCRGraph τ) :
    Nat.card { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 < p.2 ∧
      Γ.1.aEdge p.1 = some p.2 } = τ.k₂ := by
  classical
  let S := Γ.1.verts.filter fun v ↦ (Γ.1.aEdge v).isSome ∧ Γ.1.aEdge v ≠ some v
  let Slt := Γ.1.verts.filter fun v ↦ ∃ w, v < w ∧ Γ.1.aEdge v = some w
  let Sgt := Γ.1.verts.filter fun v ↦ ∃ w, w < v ∧ Γ.1.aEdge v = some w
  have hbij : Slt.card = Sgt.card := Finset.card_bij (fun v _ ↦ (Γ.1.aEdge v).getD 0)
    (fun v hv ↦ by
      rcases mem_filter.mp hv with ⟨_, w, hlt, hav⟩; rw [hav]
      exact mem_filter.mpr ⟨(Γ.1.aEdge_mem hav).2, v, hlt, Γ.1.aEdge_symm hav⟩)
    (fun u hu v hv heq ↦ by
      rcases mem_filter.mp hu with ⟨_, _, _, hau⟩; rcases mem_filter.mp hv with ⟨_, _, _, hav⟩
      rw [hau, hav] at heq; dsimp only [Option.getD_some] at heq; subst heq
      exact Option.some.inj ((Γ.1.aEdge_symm hau).symm.trans (Γ.1.aEdge_symm hav)))
    (fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨_, v, hlt, haw⟩
      exact ⟨v, mem_filter.mpr ⟨(Γ.1.aEdge_mem haw).2, w, hlt, Γ.1.aEdge_symm haw⟩,
        by simp [Γ.1.aEdge_symm haw]⟩)
  have hdisj : Disjoint Slt Sgt := disjoint_left.mpr fun v h1 h2 ↦ by
    rcases mem_filter.mp h1 with ⟨_, w₁, h1, ha1⟩; rcases mem_filter.mp h2 with ⟨_, w₂, h2, ha2⟩
    have := Option.some.inj (ha1.symm.trans ha2); omega
  have hunion : Slt ∪ Sgt = S := by
    ext v; simp only [Slt, Sgt, S, mem_union, mem_filter]
    refine ⟨by rintro (⟨hv, w, h, ha⟩ | ⟨hv, w, h, ha⟩)
               exacts [⟨hv, by simp [ha], by simp [ha, ne_of_gt h]⟩,
                 ⟨hv, by simp [ha], by simp [ha, ne_of_lt h]⟩],
      by rintro ⟨hv, his, hne⟩; rcases Option.isSome_iff_exists.mp his with ⟨w, ha⟩
         rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [ha, h]) : v ≠ w) with h | h
         exacts [Or.inl ⟨hv, w, h, ha⟩, Or.inr ⟨hv, w, h, ha⟩]⟩
  have hcard : S.card = 2 * Slt.card := by rw [← hunion, card_union_of_disjoint hdisj, hbij]; omega
  rw [Nat.card_congr (isoALtEquiv Γ), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hk2 : τ.k₂ = S.card / 2 := by rw [← Γ.2.2, combType_k₂]
  dsimp only [Slt] at hcard; omega

private lemma card_fiber_gt_of_strict_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (k : ℕ) (b₀ : β)
    (hle : ∀ b : β, (Finset.univ.filter fun a ↦ f a = b).card ≤ k)
    (hlt : (Finset.univ.filter fun a ↦ f a = b₀).card < k) :
    Fintype.card α < k * Fintype.card β := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _)]
  calc ∑ b : β, (Finset.univ.filter fun a ↦ f a = b).card
      < ∑ _b : β, k := Finset.sum_lt_sum (fun b _ ↦ hle b) ⟨b₀, Finset.mem_univ _, hlt⟩
    _ = k * Fintype.card β := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma card_le_mul_of_fiber_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (k : ℕ) (hle : ∀ b : β, (Finset.univ.filter fun a ↦ f a = b).card ≤ k) :
    Fintype.card α ≤ k * Fintype.card β := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _)]
  calc ∑ b : β, (Finset.univ.filter fun a ↦ f a = b).card
      ≤ ∑ _b : β, k := Finset.sum_le_sum fun b _ ↦ hle b
    _ = k * Fintype.card β := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma k2_pos_isoA {Γ : WeakLabeledGraph} {u v : ℕ} (hu : u ∈ Γ.verts) (hv : v ∈ Γ.verts)
    (huv : u ≠ v) (ha : Γ.aEdge u = some v) : 1 ≤ Γ.combType.k₂ := by
  rw [combType_k₂]
  set S := Γ.verts.filter fun x ↦ (Γ.aEdge x).isSome ∧ Γ.aEdge x ≠ some x
  have h2 := card_le_card (show ({u, v} : Finset ℕ) ⊆ S from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨hu, by simp [ha], by simp [ha, huv.symm]⟩
    · exact mem_filter.mpr ⟨hv, by simp [Γ.aEdge_symm ha], by simp [Γ.aEdge_symm ha, huv]⟩)
  rw [card_pair huv] at h2; omega

private lemma rtg_of_a {a b : ℕ → Option ℕ} {u v : ℕ} (h : a u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inl h))
private lemma rtg_of_b {a b : ℕ → Option ℕ} {u v : ℕ} (h : b u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inr (Or.inl h)))
private lemma rtg_of_bi {a b : ℕ → Option ℕ} {u v : ℕ} (h : b v = some u) :
    Relation.ReflTransGen (NatAdj a b) u v := .single ((natAdj_iff a b u v).mpr (Or.inr (Or.inr h)))

private lemma conn_path3 {a b : ℕ → Option ℕ} {x y z : ℕ}
    (hxy : Relation.ReflTransGen (NatAdj a b) x y) (hyx : Relation.ReflTransGen (NatAdj a b) y x)
    (hyz : Relation.ReflTransGen (NatAdj a b) y z) (hzy : Relation.ReflTransGen (NatAdj a b) z y) :
    ∀ u ∈ ({x, y, z} : Finset ℕ), ∀ v ∈ ({x, y, z} : Finset ℕ),
      Relation.ReflTransGen (NatAdj a b) u v := fun u hu v hv ↦ by
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  exacts [.refl, hxy, hxy.trans hyz, hyx, .refl, hyz, hzy.trans hyx, hzy, .refl]

private lemma conn_path4 {a b : ℕ → Option ℕ} {w x y z : ℕ}
    (hwx : Relation.ReflTransGen (NatAdj a b) w x) (hxw : Relation.ReflTransGen (NatAdj a b) x w)
    (hxy : Relation.ReflTransGen (NatAdj a b) x y) (hyx : Relation.ReflTransGen (NatAdj a b) y x)
    (hyz : Relation.ReflTransGen (NatAdj a b) y z) (hzy : Relation.ReflTransGen (NatAdj a b) z y) :
    ∀ u ∈ ({w, x, y, z} : Finset ℕ), ∀ v ∈ ({w, x, y, z} : Finset ℕ),
      Relation.ReflTransGen (NatAdj a b) u v := fun u hu v hv ↦ by
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  exacts [.refl, hwx, hwx.trans hxy, (hwx.trans hxy).trans hyz, hxw, .refl, hxy, hxy.trans hyz,
    hyx.trans hxw, hyx, .refl, hyz, (hzy.trans hyx).trans hxw, hzy.trans hyx, hzy, .refl]

private lemma combType_eq_of_isoB_set (Γ : WeakLabeledGraph) (τ : CombType) (S : Finset ℕ)
    (hn : Γ.verts.card = τ.n)
    (hk2 : (Γ.verts.filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2 = τ.k₂)
    (hSsub : S ⊆ Γ.verts)
    (hS : ∀ v ∈ Γ.verts,
      (∃ w ∈ Γ.verts, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none) ↔ v ∈ S)
    (hk3 : S.card = τ.k₃) (hl2 : (Γ.verts.filter fun v ↦ Γ.aEdge v = some v).card = τ.l₂)
    (hl3 : (Γ.verts.filter fun v ↦ Γ.bEdge v = some v).card = τ.l₃) : Γ.combType = τ := by
  classical
  ext
  · rw [combType_n]; exact hn
  · rw [combType_k₂]; exact hk2
  · rw [combType_k₃, show (Γ.verts.filter fun v ↦
      ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none) = S from by
        ext v; rw [mem_filter]
        refine ⟨fun ⟨hv, w, hne, hbv, hbw⟩ ↦ (hS v hv).mp ⟨w, (Γ.bEdge_mem hbv).2, hne, hbv, hbw⟩,
          fun hvS ↦ ⟨hSsub hvS, by rcases (hS v (hSsub hvS)).mpr hvS with ⟨w, _, h⟩; exact ⟨w, h⟩⟩⟩]
    exact hk3
  · rw [combType_l₂]; exact hl2
  · rw [combType_l₃]; exact hl3

private def mkGraph (V : Finset ℕ) (a b : ℕ → Option ℕ)
    (hpos : ∀ v ∈ V, 0 < v) (hne : V.Nonempty)
    (ha0 : ∀ u, u ∉ V → a u = none) (hb0 : ∀ u, u ∉ V → b u = none)
    (hchk : (∀ u ∈ V, (a u).all (· ∈ V)) ∧ (∀ u ∈ V, ∀ v ∈ V, a u = some v → a v = some u) ∧
      (∀ u ∈ V, (b u).all (· ∈ V)) ∧
      (∀ u₁ ∈ V, ∀ u₂ ∈ V, ∀ v ∈ V, b u₁ = some v → b u₂ = some v → u₁ = u₂) ∧
      (∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, b u = some v → b v = some w → b w = some u) ∧
      (∀ v ∈ V, (a v).isSome) ∧ (∀ v ∈ V, (b v).isSome ∨ ∃ u ∈ V, b u = some v))
    (hconn : ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (NatAdj a b) u v) : WeakLabeledGraph :=
  have hmA : ∀ {u v}, a u = some v → u ∈ V ∧ v ∈ V := fun {u _} h ↦ by
    have hu : u ∈ V := by by_contra hn; rw [ha0 u hn] at h; cases h
    have hv := hchk.1 u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  have hmB : ∀ {u v}, b u = some v → u ∈ V ∧ v ∈ V := fun {u _} h ↦ by
    have hu : u ∈ V := by by_contra hn; rw [hb0 u hn] at h; cases h
    have hv := hchk.2.2.1 u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  ⟨V, hpos, hne, a, b, hmA, fun h ↦ hchk.2.1 _ (hmA h).1 _ (hmA h).2 h, hmB,
    fun h₁ h₂ ↦ hchk.2.2.2.1 _ (hmB h₁).1 _ (hmB h₂).1 _ (hmB h₁).2 h₁ h₂,
    fun h₁ h₂ ↦ hchk.2.2.2.2.1 _ (hmB h₁).1 _ (hmB h₁).2 _ (hmB h₂).2 h₁ h₂,
    hconn, hchk.2.2.2.2.2.1, hchk.2.2.2.2.2.2⟩

/-! ### 2. Proposition 4.4 ($\lambda_3$-Recurrence, Repaired Fiber, and Counterexample) -/

/-- When $n \ge 2$, $\ell_3 > 0$, and $k_2 = 0$, no `PSL(2, ℤ)`-cyclically reduced graph of type
$\tau$ exists. -/
theorem sCount_eq_zero_of_k₂_eq_zero_of_l₃_pos (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃)
    (hk₂ : τ.k₂ = 0) : sCount τ = 0 := by
  rw [sCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun Γ ↦ ?_⟩
  rcases card_pos.mp (by rw [← combType_l₃, Γ.2.2]; exact hl₃) with ⟨v, hv⟩
  rcases mem_filter.mp hv with ⟨hvV, hbv⟩
  rcases canLambda3_of_bLoop (by rw [card_cr Γ]; exact hn) hvV hbv with ⟨w, hcan⟩
  have hc := (canLambda3_def _ _ _).mp hcan
  have := k2_pos_isoA hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2; rw [Γ.2.2, hk₂] at this; omega

/-- **Proposition 4.4 (multiplicative form)**: $\ell_3\, s(\tau) = n(\ell_2 + 1)\, s(\tau +
\lambda_3)$ for $n \ge 2$, $\ell_3 > 0$, $k_2 \ge 1$. -/
theorem prop_claim_4_mul (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂) :
    τ.l₃ * sCount τ = τ.n * (τ.l₂ + 1) * sCount (tauAddLambda3 τ) := by
  have hcard := Nat.card_congr (lambda3Equiv τ hn hl₃ hk₂)
  rw [natCard_sigma_const (fun Γ ↦ Finite.of_equiv _ (bLoopsEquiv Γ).symm) τ.l₃ natCard_bLoops,
    Nat.card_prod, natCard_sigma_const (fun Δ ↦ Finite.of_equiv _ (aLoopsEquiv Δ).symm) (τ.l₂ + 1)
      (fun Δ ↦ by simpa using natCard_aLoops Δ),
    natCard_Icc_one, natCard_labeledCR, natCard_labeledCR] at hcard; linarith

/-- Divisibility form of Proposition 4.4: $\ell_3 \mid n(\ell_2 + 1)\, s(\tau + \lambda_3)$. -/
theorem prop_claim_4_dvd (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂) :
    τ.l₃ ∣ τ.n * (τ.l₂ + 1) * sCount (tauAddLambda3 τ) :=
  ⟨sCount τ, (prop_claim_4_mul τ hn hl₃ hk₂).symm⟩

/-- **Proposition 4.4 (Equation (1))**: $s(\tau) = \frac{n(\ell_2 + 1)}{\ell_3}\, s(\tau +
\lambda_3)$ in $\mathbb{N}$. -/
theorem prop_claim_4 (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂) :
    sCount τ = τ.n * (τ.l₂ + 1) * sCount (tauAddLambda3 τ) / τ.l₃ := by
  rw [← prop_claim_4_mul τ hn hl₃ hk₂, Nat.mul_div_right _ hl₃]

/-- **Proposition 4.4 (Equation (1), rational form)**. -/
theorem prop_claim_4_rat (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃) (hk₂ : 1 ≤ τ.k₂) :
    (sCount τ : ℚ) = (τ.n * (τ.l₂ + 1) : ℚ) / τ.l₃ * sCount (tauAddLambda3 τ) := by
  have h := congr_arg (Nat.cast (R := ℚ)) (prop_claim_4_mul τ hn hl₃ hk₂)
  have hl3 : (τ.l₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl₃)
  push_cast at h; field_simp; linarith

/-- **Proposition 4.4 (repaired pair-fiber count)**: for any fixed $\Delta$ of type
$\tau + \lambda_3$, there are exactly $n(\ell_2 + 1)$ pairs $(\Gamma, v)$ whose normalized
$\lambda_3$-move image is $\Delta$. -/
theorem prop_claim_4_pair_fiber_card (τ : CombType) (hn : 2 ≤ τ.n) (hl₃ : 0 < τ.l₃)
    (hk₂ : 1 ≤ τ.k₂) (Δ : LabeledCRGraph (tauAddLambda3 τ)) :
    Nat.card { p : LabeledCRGraph τ × ℕ //
      ∃ (w : ℕ) (hcan : CanLambda3 p.1.1 p.2 w), (applyLambda3 p.1.1 p.2 w hcan).norm = Δ.1 } =
      τ.n * (τ.l₂ + 1) := by
  let e := lambda3Equiv τ hn hl₃ hk₂
  have e1 : { p : LabeledCRGraph τ × ℕ //
        ∃ (w : ℕ) (hcan : CanLambda3 p.1.1 p.2 w), (applyLambda3 p.1.1 p.2 w hcan).norm = Δ.1 } ≃
      { q : Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v } //
        (e q).1.1 = Δ } :=
    { toFun := fun ⟨⟨Γ, v⟩, hp⟩ ↦
        have hv : v ∈ Γ.1.verts ∧ Γ.1.bEdge v = some v := by
          rcases hp with ⟨w, hcan, _⟩; have hc := (canLambda3_def _ _ _).mp hcan
          exact ⟨hc.1, hc.2.2.2.1⟩
        ⟨⟨Γ, ⟨v, hv.1, hv.2⟩⟩, Subtype.ext <| by
          rcases hp with ⟨w, hcan, hnorm⟩
          rw [lambda3Equiv_apply_fst_val τ hn hl₃ hk₂ ⟨Γ, ⟨v, hv.1, hv.2⟩⟩ w hcan, hnorm]⟩
      invFun := fun ⟨⟨Γ, ⟨v, hv, hbv⟩⟩, hq⟩ ↦
        have hex := canLambda3_of_bLoop (by rw [card_cr Γ]; exact hn) hv hbv
        ⟨(Γ, v), hex.choose, hex.choose_spec, by
          rw [← lambda3Equiv_apply_fst_val τ hn hl₃ hk₂ ⟨Γ, ⟨v, hv, hbv⟩⟩ hex.choose
            hex.choose_spec]
          exact congr_arg Subtype.val hq⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _, _⟩⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr (e1.trans (sigmaFiberEquiv e Δ)), Nat.card_prod,
    show Nat.card { w : ℕ // w ∈ Δ.1.verts ∧ Δ.1.aEdge w = some w } = τ.l₂ + 1 from by
      simpa using natCard_aLoops Δ, natCard_Icc_one, mul_comm]

private def ce4Delta : WeakLabeledGraph :=
  mkGraph {1, 2, 3} (fun | 1 => some 1 | 2 => some 3 | 3 => some 2 | _ => none)
    (fun | 1 => some 2 | 3 => some 3 | _ => none) (by decide) ⟨1, by simp⟩
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | u <;> simp at hu <;> rfl) (by decide)
    (conn_path3 (x := 1) (y := 2) (z := 3)
      (rtg_of_b rfl) (rtg_of_bi rfl) (rtg_of_a rfl) (rtg_of_a rfl))
private lemma ce4Delta_prop : ce4Delta.IsProperlyLabeled := by rw [isProperlyLabeled_iff]; decide
private lemma ce4Delta_combType : ce4Delta.combType = ⟨3, 1, 1, 1, 1⟩ :=
  combType_eq_of_isoB_set ce4Delta ⟨3, 1, 1, 1, 1⟩ {1} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Erratum counterexample for Proposition 4.4**: at $\tau = (4, 2, 1, 0, 2)$, there exists
$\Delta$ of type $\tau + \lambda_3 = (3, 1, 1, 1, 1)$ such that the set of labeled cyclically
reduced graphs $\Gamma$ of type $\tau$ admitting a $\lambda_3$-move to $\Delta$ has cardinality
$4 \ne 2 = \frac{n(\ell_2 + 1)}{\ell_3}$. -/
theorem prop_claim_4_graph_fiber_counterexample :
    let τ : CombType := ⟨4, 2, 1, 0, 2⟩
    ∃ Δ : LabeledCRGraph (tauAddLambda3 τ),
      Nat.card { Γ : LabeledCRGraph τ //
        ∃ (v w : ℕ) (hcan : CanLambda3 Γ.1 v w), (applyLambda3 Γ.1 v w hcan).norm = Δ.1 } = 4 ∧
      Nat.card { Γ : LabeledCRGraph τ //
        ∃ (v w : ℕ) (hcan : CanLambda3 Γ.1 v w), (applyLambda3 Γ.1 v w hcan).norm = Δ.1 } ≠
        τ.n * (τ.l₂ + 1) / τ.l₃ := by
  let τ : CombType := ⟨4, 2, 1, 0, 2⟩
  let Δ : LabeledCRGraph (tauAddLambda3 τ) :=
    ⟨ce4Delta, ce4Delta_prop, by rw [ce4Delta_combType, tauAddLambda3_def]; rfl⟩
  have h4 : Nat.card { Γ : LabeledCRGraph τ //
      ∃ (v w : ℕ) (hcan : CanLambda3 Γ.1 v w), (applyLambda3 Γ.1 v w hcan).norm = Δ.1 } = 4 := by
    have hpair := prop_claim_4_pair_fiber_card τ (by decide) (by decide) (by decide) Δ
    have hw_norm : ∀ {Γ : WeakLabeledGraph} {v w : ℕ} (hcan : CanLambda3 Γ v w),
        (applyLambda3 Γ v w hcan).norm = ce4Delta →
        normMap (applyLambda3 Γ v w hcan).verts w = 1 ∧ (Γ.bEdge w).isSome := by
      intro Γ v w hcan hnorm
      set H := applyLambda3 Γ v w hcan; have hc := (canLambda3_def _ _ _).mp hcan
      have hwm : w ∈ H.verts := (applyLambda3_verts ..).symm ▸ mem_erase.mpr ⟨hc.2.2.1.symm, hc.2.1⟩
      have hm1 : normMap H.verts w ∈ ce4Delta.verts := by
        rw [← hnorm, norm_verts, ← image_normMap]; exact mem_image_of_mem _ hwm
      have ha_eq : ce4Delta.aEdge (normMap H.verts w) = some (normMap H.verts w) := by
        rw [← hnorm, norm_aEdge H hwm]; simp [H, hc.2.2.1.symm]
      have hw1 : normMap H.verts w = 1 := by
        change _ ∈ ({1, 2, 3} : Finset ℕ) at hm1; simp only [mem_insert, mem_singleton] at hm1
        rcases hm1 with h | h | h
        · exact h
        all_goals rw [h] at ha_eq; simp [ce4Delta, mkGraph] at ha_eq
      refine ⟨hw1, ?_⟩
      have hb_eq : (H.bEdge w).map (normMap H.verts) = some 2 := by
        rw [← norm_bEdge H hwm, hw1, hnorm]; rfl
      have his : (H.bEdge w).isSome := by rw [← Option.isSome_map (f := _), hb_eq]; rfl
      simpa [H, hc.2.2.1.symm] using his
    have huniq : ∀ {Γ : LabeledCRGraph τ} {v₁ v₂ : ℕ},
        (∃ (w : ℕ) (hcan : CanLambda3 Γ.1 v₁ w), (applyLambda3 Γ.1 v₁ w hcan).norm = Δ.1) →
        (∃ (w : ℕ) (hcan : CanLambda3 Γ.1 v₂ w), (applyLambda3 Γ.1 v₂ w hcan).norm = Δ.1) →
        v₁ = v₂ := by
      rintro Γ v₁ v₂ ⟨w₁, hcan₁, hnorm₁⟩ ⟨w₂, hcan₂, hnorm₂⟩; by_contra hne
      have hc₁ := (canLambda3_def _ _ _).mp hcan₁; have hc₂ := (canLambda3_def _ _ _).mp hcan₂
      change (applyLambda3 Γ.1 v₁ w₁ hcan₁).norm = ce4Delta at hnorm₁
      have ⟨hw1_eq, _⟩ := hw_norm hcan₁ hnorm₁; have ⟨_, hbw2_some⟩ := hw_norm hcan₂ hnorm₂
      set H := applyLambda3 Γ.1 v₁ w₁ hcan₁
      have hv2m : v₂ ∈ H.verts := (applyLambda3_verts ..).symm ▸ mem_erase.mpr ⟨Ne.symm hne, hc₂.1⟩
      have hm3 : normMap H.verts v₂ ∈ ce4Delta.verts := by
        rw [← hnorm₁, norm_verts, ← image_normMap]; exact mem_image_of_mem _ hv2m
      have hbv2 : ce4Delta.bEdge (normMap H.verts v₂) = some (normMap H.verts v₂) := by
        rw [← hnorm₁, norm_bEdge H hv2m]; simp [H, Ne.symm hne, hc₂.2.2.2.1]
      have hv2_3 : normMap H.verts v₂ = 3 := by
        change _ ∈ ({1, 2, 3} : Finset ℕ) at hm3; simp only [mem_insert, mem_singleton] at hm3
        rcases hm3 with h | h | h
        · rw [h] at hbv2; simp [ce4Delta, mkGraph] at hbv2
        · rw [h] at hbv2; simp [ce4Delta, mkGraph] at hbv2
        · exact h
      have hv2_ne_w1 : v₂ ≠ w₁ := fun h ↦ by rw [h, hw1_eq] at hv2_3; omega
      have hw2_ne_v1 : w₂ ≠ v₁ := fun h ↦
        hv2_ne_w1 (Option.some.inj ((Γ.1.aEdge_symm (h ▸ hc₂.2.2.2.2)).symm.trans hc₁.2.2.2.2))
      have hw2m : w₂ ∈ H.verts := (applyLambda3_verts ..).symm ▸ mem_erase.mpr ⟨hw2_ne_v1, hc₂.2.1⟩
      have h1 := norm_aEdge H hv2m
      rw [hv2_3, hnorm₁, show H.aEdge v₂ = some w₂ by simp [H, Ne.symm hne, hv2_ne_w1, hc₂.2.2.2.2],
        Option.map_some] at h1
      have hw2_2 : normMap H.verts w₂ = 2 := Option.some.inj h1.symm
      have hb2 : (H.bEdge w₂).map (normMap H.verts) = none := by
        rw [← norm_bEdge H hw2m, hw2_2, hnorm₁]; rfl
      have hb2_none : Γ.1.bEdge w₂ = none := by
        have := Option.map_eq_none_iff.mp hb2; simpa [H, hw2_ne_v1] using this
      rw [hb2_none] at hbw2_some; simp at hbw2_some
    have efg : { p : LabeledCRGraph τ × ℕ //
          ∃ (w : ℕ) (hcan : CanLambda3 p.1.1 p.2 w), (applyLambda3 p.1.1 p.2 w hcan).norm = Δ.1 } ≃
        { Γ : LabeledCRGraph τ //
          ∃ (v w : ℕ) (hcan : CanLambda3 Γ.1 v w), (applyLambda3 Γ.1 v w hcan).norm = Δ.1 } :=
      ⟨fun ⟨⟨Γ, v⟩, h⟩ ↦ ⟨Γ, v, h⟩, fun ⟨Γ, h⟩ ↦ ⟨(Γ, h.choose), h.choose_spec⟩,
        fun ⟨⟨Γ, v⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
          have hex : ∃ v', ∃ (w : ℕ) (hcan : CanLambda3 Γ.1 v' w),
              (applyLambda3 Γ.1 v' w hcan).norm = Δ.1 := ⟨v, h⟩
          exact huniq hex.choose_spec h, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Nat.card_congr efg, hpair]; rfl
  exact ⟨Δ, h4, by rw [h4]; decide⟩

/-! ### 3. Proposition 4.5 ($\lambda_2$-Recurrence, Repaired Fibers, and Counterexamples) -/

private lemma lambda22_empty_of_k₂_or_k₃_zero {τ : CombType} (hb : τ.k₂ = 0 ∨ τ.k₃ = 0) :
    IsEmpty (Σ Γ : LabeledCRGraph τ,
      { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) :=
  ⟨fun ⟨Γ, ⟨v, _, _, w, w', dir, hcan⟩⟩ ↦ by
    classical
    have hc := (canLambda22_def _ _ _ _ _).mp hcan
    rcases hb with hk₂ | hk₃
    · have := k2_pos_isoA hc.2.1 hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
      rw [Γ.2.2, hk₂] at this; omega
    · have hk3_pos : 1 ≤ Γ.1.combType.k₃ := by
        rw [combType_k₃]; have hbd := hc.2.2.2.2.2.2.2.2
        cases dir with
        | true => simp only [↓reduceIte] at hbd
                  exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hc.1, w, hc.2.2.2.1.symm, hbd.1, hbd.2⟩⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbd
                   exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hc.2.1, v, hc.2.2.2.1, hbd.1, hbd.2⟩⟩
      rw [Γ.2.2, hk₃] at hk3_pos; omega⟩

private noncomputable def aLoopsPartitionEquiv (τ : CombType) (hn : 3 ≤ τ.n) :
    (Σ Γ : LabeledCRGraph τ, { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v }) ≃
      (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) ⊕
      (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
          ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) := by
  classical
  exact ⟨fun ⟨Γ, ⟨v, hv, hav⟩⟩ ↦
      if h21 : ∃ w w', CanLambda21 Γ.1 v w w' then Sum.inl ⟨Γ, ⟨v, hv, hav, h21⟩⟩
      else Sum.inr ⟨Γ, ⟨v, hv, hav,
        (aLoop_partition_lambda2 (by rw [card_cr Γ]; exact hn) hv hav).1.resolve_left h21⟩⟩,
    fun | Sum.inl ⟨Γ, ⟨v, hv, hav, _⟩⟩ => ⟨Γ, ⟨v, hv, hav⟩⟩
        | Sum.inr ⟨Γ, ⟨v, hv, hav, _⟩⟩ => ⟨Γ, ⟨v, hv, hav⟩⟩,
    fun ⟨_, ⟨_, _, _⟩⟩ ↦ by dsimp only; split_ifs <;> rfl,
    fun | Sum.inl ⟨_, ⟨_, _, _, h21⟩⟩ => by dsimp only; simp [h21]
        | Sum.inr ⟨Γ, ⟨v, hv, hav, h22⟩⟩ => by
          have hnot : ¬ ∃ w w', CanLambda21 Γ.1 v w w' := fun h21 ↦
            (aLoop_partition_lambda2 (by rw [card_cr Γ]; exact hn) hv hav).2 ⟨h21, h22⟩
          simp [hnot]⟩

private lemma aLoops_partition_card (τ : CombType) (hn : 3 ≤ τ.n) :
    τ.l₂ * sCount τ =
      Nat.card (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' }) +
      Nat.card (Σ Γ : LabeledCRGraph τ,
        { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
          ∃ w w' dir, CanLambda22 Γ.1 v w w' dir }) := by
  have hfinF : ∀ Γ : LabeledCRGraph τ, Finite { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v } :=
    fun Γ ↦ Finite.of_equiv _ (aLoopsEquiv Γ).symm
  have hsum : ∀ {α β γ : Type} [Finite α], (α ≃ β ⊕ γ) → Nat.card α = Nat.card β + Nat.card γ :=
    fun {α β γ} _ e ↦ by
      have _ : Finite (β ⊕ γ) := Finite.of_equiv α e
      have _ : Finite β := Finite.of_injective (Sum.inl (β := γ)) Sum.inl_injective
      have _ : Finite γ := Finite.of_injective (Sum.inr (α := β)) Sum.inr_injective
      rw [Nat.card_congr e, Nat.card_sum]
  have hpart := hsum (aLoopsPartitionEquiv τ hn)
  rw [natCard_sigma_const hfinF τ.l₂ natCard_aLoops, natCard_labeledCR, mul_comm] at hpart
  exact hpart

/-- **Proposition 4.5 (multiplicative form, general case)**: for $n \ge 3$, $\ell_2 > 0$,
$k_2 \ge 1$, $k_3 \ge 1$, we have
$\ell_2\, s(\tau) = n(k_3 + 1)\, s(\tau + \lambda_{2,1}) +
2n(n-1)\ell_2\, s(\tau + \lambda_{2,2})$. -/
theorem prop_claim_5_mul (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) :
    τ.l₂ * sCount τ =
      τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) +
        2 * τ.n * (τ.n - 1) * τ.l₂ * sCount (tauAddLambda22 τ) := by
  classical
  have hpart := aLoops_partition_card τ hn
  have h21 := Nat.card_congr (lambda21Equiv τ hn hl₂)
  rw [Nat.card_prod, natCard_sigma_const (fun Δ ↦ Finite.of_equiv _ (isoBEquiv Δ).symm) (τ.k₃ + 1)
    (fun Δ ↦ by simpa using natCard_isoB Δ), natCard_Icc_one, natCard_labeledCR] at h21
  have h22 := Nat.card_congr (lambda22Equiv τ hn hk₂ hk₃)
  rw [Nat.card_prod, Nat.card_prod,
    natCard_sigma_const (fun Δ ↦ Finite.of_equiv _ (aLoopsEquiv Δ).symm) τ.l₂
      (fun Δ ↦ by simpa using natCard_aLoops Δ),
    natCard_offDiag_Icc_one, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    natCard_labeledCR] at h22
  rw [h21, h22] at hpart; linarith

/-- **Proposition 4.5 (boundary case, $k_2 = 0$ or $k_3 = 0$)**: no $\lambda_{2,2}$-move exists,
so $\ell_2\, s(\tau) = n(k_3 + 1)\, s(\tau + \lambda_{2,1})$. -/
theorem prop_claim_5_mul_boundary (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hb : τ.k₂ = 0 ∨ τ.k₃ = 0) :
    τ.l₂ * sCount τ = τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) := by
  classical
  have hpart := aLoops_partition_card τ hn
  have h21 := Nat.card_congr (lambda21Equiv τ hn hl₂)
  rw [Nat.card_prod, natCard_sigma_const (fun Δ ↦ Finite.of_equiv _ (isoBEquiv Δ).symm) (τ.k₃ + 1)
    (fun Δ ↦ by simpa using natCard_isoB Δ), natCard_Icc_one, natCard_labeledCR] at h21
  have h0 : ∀ {α : Type}, IsEmpty α → Nat.card α = 0 := fun hE ↦ by
    let _ := @Fintype.ofIsEmpty _ hE; rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  rw [h21, h0 (lambda22_empty_of_k₂_or_k₃_zero hb), add_zero] at hpart; linarith

/-- Unified multiplicative form of Proposition 4.5 for all $n \ge 3$ and $\ell_2 > 0$. -/
theorem prop_claim_5_mul_all (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂) :
    τ.l₂ * sCount τ = τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) +
      if 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃ then
        2 * τ.n * (τ.n - 1) * τ.l₂ * sCount (tauAddLambda22 τ)
      else 0 := by
  by_cases h : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
  · simp only [h, and_self, ↓reduceIte]; exact prop_claim_5_mul τ hn hl₂ h.1 h.2
  · simp only [h, ↓reduceIte, add_zero]; exact prop_claim_5_mul_boundary τ hn hl₂ (by omega)

/-- Divisibility form of Proposition 4.5: $\ell_2 \mid n(k_3 + 1)\, s(\tau + \lambda_{2,1})$. -/
theorem prop_claim_5_dvd (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂) :
    τ.l₂ ∣ τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) := by
  by_cases h : 1 ≤ τ.k₂ ∧ 1 ≤ τ.k₃
  · have h1 : τ.l₂ ∣ τ.l₂ * sCount τ := dvd_mul_right _ _
    have h2 : τ.l₂ ∣ 2 * τ.n * (τ.n - 1) * τ.l₂ * sCount (tauAddLambda22 τ) :=
      ⟨2 * τ.n * (τ.n - 1) * sCount (tauAddLambda22 τ), by ring⟩
    rw [prop_claim_5_mul τ hn hl₂ h.1 h.2] at h1; exact (Nat.dvd_add_left h2).mp h1
  · exact ⟨sCount τ, (prop_claim_5_mul_boundary τ hn hl₂ (by omega)).symm⟩

/-- **Proposition 4.5 (Equation (2))**: $s(\tau) = \frac{n(k_3 + 1)}{\ell_2}\, s(\tau +
\lambda_{2,1}) + 2n(n-1)\, s(\tau + \lambda_{2,2})$ in $\mathbb{N}$. -/
theorem prop_claim_5 (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) :
    sCount τ = τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) / τ.l₂ +
      2 * τ.n * (τ.n - 1) * sCount (tauAddLambda22 τ) := by
  have hmul := prop_claim_5_mul τ hn hl₂ hk₂ hk₃
  rcases prop_claim_5_dvd τ hn hl₂ with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right _ hl₂]
  exact Nat.eq_of_mul_eq_mul_left hl₂ (by rw [hmul, hq]; ring)

/-- **Proposition 4.5 (boundary division form)** when $k_2 = 0$ or $k_3 = 0$. -/
theorem prop_claim_5_boundary (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hb : τ.k₂ = 0 ∨ τ.k₃ = 0) :
    sCount τ = τ.n * (τ.k₃ + 1) * sCount (tauAddLambda21 τ) / τ.l₂ := by
  rw [← prop_claim_5_mul_boundary τ hn hl₂ hb, Nat.mul_div_right _ hl₂]

/-- **Proposition 4.5 (Equation (2), rational form)**. -/
theorem prop_claim_5_rat (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) :
    (sCount τ : ℚ) = (τ.n * (τ.k₃ + 1) : ℚ) / τ.l₂ * sCount (tauAddLambda21 τ) +
      2 * τ.n * ((τ.n - 1 : ℕ) : ℚ) * sCount (tauAddLambda22 τ) := by
  have h := congr_arg (Nat.cast (R := ℚ)) (prop_claim_5_mul τ hn hl₂ hk₂ hk₃)
  have hl2 : (τ.l₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl₂)
  push_cast at h; field_simp; linarith

/-- **Proposition 4.5 (repaired $\lambda_{2,1}$ pair-fiber count)**: for any fixed $\Delta$ of type
$\tau + \lambda_{2,1}$, there are exactly $n(k_3 + 1)$ pairs $(\Gamma, v)$ whose normalized
$\lambda_{2,1}$-move image is $\Delta$. -/
theorem prop_claim_5_lambda21_pair_fiber_card (τ : CombType) (hn : 3 ≤ τ.n) (hl₂ : 0 < τ.l₂)
    (Δ : LabeledCRGraph (tauAddLambda21 τ)) :
    Nat.card { p : LabeledCRGraph τ × ℕ //
      ∃ (w w' : ℕ) (hcan : CanLambda21 p.1.1 p.2 w w'),
        (applyLambda21 p.1.1 p.2 w w' hcan).norm = Δ.1 } = τ.n * (τ.k₃ + 1) := by
  let e := lambda21Equiv τ hn hl₂
  have e1 : { p : LabeledCRGraph τ × ℕ //
        ∃ (w w' : ℕ) (hcan : CanLambda21 p.1.1 p.2 w w'),
          (applyLambda21 p.1.1 p.2 w w' hcan).norm = Δ.1 } ≃
      { q : Σ Γ : LabeledCRGraph τ,
          { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' } //
        (e q).1.1 = Δ } :=
    ⟨fun ⟨⟨Γ, v⟩, hp⟩ ↦
        have hv : v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧ ∃ w w', CanLambda21 Γ.1 v w w' := by
          rcases hp with ⟨w, w', hcan, _⟩; have hc := (canLambda21_def _ _ _ _).mp hcan
          exact ⟨hc.1, hc.2.2.2.2.2.2.1, w, w', hcan⟩
        ⟨⟨Γ, ⟨v, hv⟩⟩, Subtype.ext <| by
          rcases hp with ⟨w, w', hcan, hnorm⟩
          rw [lambda21Equiv_apply_fst_val τ hn hl₂ ⟨Γ, ⟨v, hv⟩⟩ w w' hcan, hnorm]⟩,
      fun ⟨⟨Γ, ⟨v, hv, hav, hex⟩⟩, hq⟩ ↦
        ⟨(Γ, v), hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec, by
          rw [← lambda21Equiv_apply_fst_val τ hn hl₂ ⟨Γ, ⟨v, hv, hav, hex⟩⟩ hex.choose
            hex.choose_spec.choose hex.choose_spec.choose_spec]
          exact congr_arg Subtype.val hq⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, ⟨_, _, _, _⟩⟩, _⟩ ↦ rfl⟩
  rw [Nat.card_congr (e1.trans (sigmaFiberEquiv e Δ)), Nat.card_prod,
    show Nat.card { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 ≠ p.2 ∧
      Δ.1.bEdge p.1 = some p.2 ∧ Δ.1.bEdge p.2 = none } = τ.k₃ + 1 from by
      simpa using natCard_isoB Δ, natCard_Icc_one, mul_comm]

/-- **Proposition 4.5 (repaired $\lambda_{2,2}$ pair-fiber count)**: for any fixed $\Delta$ of type
$\tau + \lambda_{2,2}$ ($k_2 \ge 1$, $k_3 \ge 1$), there are exactly $2n(n-1)\ell_2$ pairs
$(\Gamma, v)$ whose normalized $\lambda_{2,2}$-move image is $\Delta$. -/
theorem prop_claim_5_lambda22_pair_fiber_card (τ : CombType) (hn : 3 ≤ τ.n)
    (hk₂ : 1 ≤ τ.k₂) (hk₃ : 1 ≤ τ.k₃) (Δ : LabeledCRGraph (tauAddLambda22 τ)) :
    Nat.card { p : LabeledCRGraph τ × ℕ //
      ∃ (w w' : ℕ) (dir : Bool) (hcan : CanLambda22 p.1.1 p.2 w w' dir),
        (applyLambda22 p.1.1 p.2 w w' dir hcan).norm = Δ.1 } = 2 * τ.n * (τ.n - 1) * τ.l₂ := by
  let e := lambda22Equiv τ hn hk₂ hk₃
  have e1 : { p : LabeledCRGraph τ × ℕ //
        ∃ (w w' : ℕ) (dir : Bool) (hcan : CanLambda22 p.1.1 p.2 w w' dir),
          (applyLambda22 p.1.1 p.2 w w' dir hcan).norm = Δ.1 } ≃
      { q : Σ Γ : LabeledCRGraph τ,
          { v : ℕ // v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
            ∃ w w' dir, CanLambda22 Γ.1 v w w' dir } //
        (e q).1.1 = Δ } :=
    ⟨fun ⟨⟨Γ, v⟩, hp⟩ ↦
        have hv : v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v ∧
            ∃ w w' dir, CanLambda22 Γ.1 v w w' dir := by
          rcases hp with ⟨w, w', dir, hcan, _⟩; have hc := (canLambda22_def _ _ _ _ _).mp hcan
          exact ⟨hc.1, hc.2.2.2.2.2.2.1, w, w', dir, hcan⟩
        ⟨⟨Γ, ⟨v, hv⟩⟩, Subtype.ext <| by
          rcases hp with ⟨w, w', dir, hcan, hnorm⟩
          rw [lambda22Equiv_apply_fst_val τ hn hk₂ hk₃ ⟨Γ, ⟨v, hv⟩⟩ w w' dir hcan, hnorm]⟩,
      fun ⟨⟨Γ, ⟨v, hv, hav, hex⟩⟩, hq⟩ ↦
        ⟨(Γ, v), hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
          hex.choose_spec.choose_spec.choose_spec, by
          rw [← lambda22Equiv_apply_fst_val τ hn hk₂ hk₃ ⟨Γ, ⟨v, hv, hav, hex⟩⟩ hex.choose
            hex.choose_spec.choose hex.choose_spec.choose_spec.choose
            hex.choose_spec.choose_spec.choose_spec]
          exact congr_arg Subtype.val hq⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, ⟨_, _, _, _⟩⟩, _⟩ ↦ rfl⟩
  rw [Nat.card_congr (e1.trans (sigmaFiberEquiv e Δ)), Nat.card_prod, Nat.card_prod,
    show Nat.card { w' : ℕ // w' ∈ Δ.1.verts ∧ Δ.1.aEdge w' = some w' } = τ.l₂ from by
      simpa using natCard_aLoops Δ,
    natCard_offDiag_Icc_one, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

private lemma card_aLoop_fiber_le {τ : CombType} {Q : LabeledCRGraph τ → ℕ → Prop}
    [Fintype { p : LabeledCRGraph τ × ℕ // Q p.1 p.2 }]
    (hQ : ∀ Γ v, Q Γ v → v ∈ Γ.1.verts ∧ Γ.1.aEdge v = some v)
    (g : { Γ : LabeledCRGraph τ // ∃ v, Q Γ v }) :
    (Finset.univ.filter fun p : { p : LabeledCRGraph τ × ℕ // Q p.1 p.2 } ↦
      (⟨p.1.1, p.1.2, p.2⟩ : { Γ : LabeledCRGraph τ // ∃ v, Q Γ v }) = g).card ≤ τ.l₂ := by
  have hle : (Finset.univ.filter fun p : { p : LabeledCRGraph τ × ℕ // Q p.1 p.2 } ↦
      (⟨p.1.1, p.1.2, p.2⟩ : { Γ : LabeledCRGraph τ // ∃ v, Q Γ v }) = g).card ≤
      (g.1.1.verts.filter fun v ↦ g.1.1.aEdge v = some v).card :=
    Finset.card_le_card_of_injOn (fun p ↦ p.1.2)
      (fun p hp ↦ by
        have hΓ : p.1.1 = g.1 := congr_arg Subtype.val (mem_filter.mp hp).2
        have := hQ p.1.1 p.1.2 p.2; rw [hΓ] at this; exact mem_filter.mpr this)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Subtype.ext <| Prod.ext
        (congr_arg Subtype.val ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)) heq)
  rw [← combType_l₂, g.1.2.2] at hle; exact hle

private def ce51Delta : WeakLabeledGraph :=
  mkGraph {1, 2, 3, 4} (fun | 1 => some 1 | 2 => some 3 | 3 => some 2 | 4 => some 4 | _ => none)
    (fun | 1 => some 2 | 3 => some 4 | _ => none) (by decide) ⟨1, by simp⟩
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl) (by decide)
    (conn_path4 (w := 1) (x := 2) (y := 3) (z := 4)
      (rtg_of_b rfl) (rtg_of_bi rfl) (rtg_of_a rfl) (rtg_of_a rfl) (rtg_of_b rfl) (rtg_of_bi rfl))
private lemma ce51Delta_prop : ce51Delta.IsProperlyLabeled := by rw [isProperlyLabeled_iff]; decide
private lemma ce51Delta_combType : ce51Delta.combType = ⟨4, 1, 2, 2, 0⟩ :=
  combType_eq_of_isoB_set ce51Delta ⟨4, 1, 2, 2, 0⟩ {1, 3} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Erratum counterexample for Proposition 4.5 ($\lambda_{2,1}$ graph-fiber)**: at
$\tau = (5, 1, 1, 3, 0)$, there exists $\Delta$ of type $\tau + \lambda_{2,1} = (4, 1, 2, 2, 0)$
for which $\ell_2 \nmid n(k_3 + 1)$ ($3 \nmid 10$), and the graph-fiber cardinality $G$ satisfies
$3 \cdot G \ne 10$ (and $G \ge 4 > \lfloor 10 / 3 \rfloor$). -/
theorem prop_claim_5_lambda21_graph_fiber_counterexample :
    let τ : CombType := ⟨5, 1, 1, 3, 0⟩
    ∃ Δ : LabeledCRGraph (tauAddLambda21 τ),
      ¬ (τ.l₂ ∣ τ.n * (τ.k₃ + 1)) ∧
      τ.l₂ * Nat.card { Γ : LabeledCRGraph τ //
        ∃ (v w w' : ℕ) (hcan : CanLambda21 Γ.1 v w w'),
          (applyLambda21 Γ.1 v w w' hcan).norm = Δ.1 } ≠ τ.n * (τ.k₃ + 1) ∧
      4 ≤ Nat.card { Γ : LabeledCRGraph τ //
        ∃ (v w w' : ℕ) (hcan : CanLambda21 Γ.1 v w w'),
          (applyLambda21 Γ.1 v w w' hcan).norm = Δ.1 } := by
  classical
  let τ : CombType := ⟨5, 1, 1, 3, 0⟩
  let Δ : LabeledCRGraph (tauAddLambda21 τ) :=
    ⟨ce51Delta, ce51Delta_prop, by rw [ce51Delta_combType, tauAddLambda21_def]; rfl⟩
  let Q : LabeledCRGraph τ → ℕ → Prop := fun Γ v ↦
    ∃ (w w' : ℕ) (hcan : CanLambda21 Γ.1 v w w'), (applyLambda21 Γ.1 v w w' hcan).norm = Δ.1
  let P := { p : LabeledCRGraph τ × ℕ // Q p.1 p.2 }
  let G := { Γ : LabeledCRGraph τ // ∃ v, Q Γ v }
  have hP : Nat.card P = 10 := prop_claim_5_lambda21_pair_fiber_card τ (by decide) (by decide) Δ
  have _ : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype P := Fintype.ofFinite P
  have hbound := card_le_mul_of_fiber_le (f := fun p : P ↦ (⟨p.1.1, p.1.2, p.2⟩ : G)) 3 fun g ↦
    card_aLoop_fiber_le (fun _ _ ⟨_, _, hcan, _⟩ ↦
      have hc := (canLambda21_def _ _ _ _).mp hcan; ⟨hc.1, hc.2.2.2.2.2.2.1⟩) g
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP] at hbound
  refine ⟨Δ, by decide, ?_, ?_⟩
  · change 3 * Nat.card G ≠ 10; omega
  · change 4 ≤ Nat.card G; change 10 ≤ 3 * Nat.card G at hbound; omega

private def ce52Gamma : WeakLabeledGraph :=
  mkGraph {1, 2, 3, 4} (fun | 1 => some 1 | 2 => some 3 | 3 => some 2 | 4 => some 4 | _ => none)
    (fun | 1 => some 2 | 4 => some 3 | _ => none) (by decide) ⟨1, by simp⟩
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl) (by decide)
    (conn_path4 (w := 1) (x := 2) (y := 3) (z := 4)
      (rtg_of_b rfl) (rtg_of_bi rfl) (rtg_of_a rfl) (rtg_of_a rfl) (rtg_of_bi rfl) (rtg_of_b rfl))
private lemma ce52Gamma_prop : ce52Gamma.IsProperlyLabeled := by rw [isProperlyLabeled_iff]; decide
private lemma ce52Gamma_combType : ce52Gamma.combType = ⟨4, 1, 2, 2, 0⟩ :=
  combType_eq_of_isoB_set ce52Gamma ⟨4, 1, 2, 2, 0⟩ {1, 4} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Erratum counterexample for Proposition 4.5 ($\lambda_{2,2}$ graph-fiber)**: at
$\tau = (4, 1, 2, 2, 0)$ and $\Delta = \Delta_3$ of type $\tau + \lambda_{2,2} = (2, 0, 1, 2, 0)$,
the set of labeled cyclically reduced graphs $\Gamma$ of type $\tau$ admitting a
$\lambda_{2,2}$-move to $\Delta_3$ has cardinality $\ge 25 > 24 = 2n(n-1)$. -/
theorem prop_claim_5_lambda22_graph_fiber_counterexample :
    let τ : CombType := ⟨4, 1, 2, 2, 0⟩
    let Δ : LabeledCRGraph (tauAddLambda22 τ) :=
      ⟨delta3, by rw [isProperlyLabeled_iff, delta3_verts]; decide,
        by rw [delta3_combType, tauAddLambda22_def]; rfl⟩
    25 ≤ Nat.card { Γ : LabeledCRGraph τ //
      ∃ (v w w' : ℕ) (dir : Bool) (hcan : CanLambda22 Γ.1 v w w' dir),
        (applyLambda22 Γ.1 v w w' dir hcan).norm = Δ.1 } ∧
    Nat.card { Γ : LabeledCRGraph τ //
      ∃ (v w w' : ℕ) (dir : Bool) (hcan : CanLambda22 Γ.1 v w w' dir),
        (applyLambda22 Γ.1 v w w' dir hcan).norm = Δ.1 } ≠ 2 * τ.n * (τ.n - 1) := by
  classical
  let τ : CombType := ⟨4, 1, 2, 2, 0⟩
  let Δ : LabeledCRGraph (tauAddLambda22 τ) :=
    ⟨delta3, by rw [isProperlyLabeled_iff, delta3_verts]; decide,
      by rw [delta3_combType, tauAddLambda22_def]; rfl⟩
  let Q : LabeledCRGraph τ → ℕ → Prop := fun Γ v ↦
    ∃ (w w' : ℕ) (dir : Bool) (hcan : CanLambda22 Γ.1 v w w' dir),
      (applyLambda22 Γ.1 v w w' dir hcan).norm = Δ.1
  let P := { p : LabeledCRGraph τ × ℕ // Q p.1 p.2 }
  let G := { Γ : LabeledCRGraph τ // ∃ v, Q Γ v }
  have hP : Nat.card P = 48 :=
    prop_claim_5_lambda22_pair_fiber_card τ (by decide) (by decide) (by decide) Δ
  have _ : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype P := Fintype.ofFinite P
  let Γ₀ : LabeledCRGraph τ := ⟨ce52Gamma, ce52Gamma_prop, ce52Gamma_combType⟩
  have hcan4 : CanLambda22 Γ₀.1 4 3 2 true :=
    (canLambda22_def _ _ _ _ _).mpr ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, rfl, rfl, ⟨rfl, rfl⟩⟩
  have h4_eq : (applyLambda22 Γ₀.1 4 3 2 true hcan4).norm = Δ.1 := by
    have hV : (applyLambda22 Γ₀.1 4 3 2 true hcan4).verts = {1, 2} := by
      rw [applyLambda22_verts]; decide
    rw [norm_eq_self_of_isProperlyLabeled (by rw [isProperlyLabeled_iff, hV]; decide)]
    apply ext_on_verts (by rw [hV, delta3_verts])
    · intro u hu; rw [hV] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [Γ₀, ce52Gamma, mkGraph, Δ]
    · intro u hu; rw [hV] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [Γ₀, ce52Gamma, mkGraph, Δ]
  have h1_ne : ¬ Q Γ₀ 1 := by
    rintro ⟨w, w', dir, hcan, hnorm⟩
    have hc := (canLambda22_def _ _ _ _ _).mp hcan; have hbd := hc.2.2.2.2.2.2.2.2
    have hdir : dir = true := by
      cases dir with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbd; simp [Γ₀, ce52Gamma, mkGraph] at hbd
    subst hdir; simp only [↓reduceIte] at hbd
    have hw : w = 2 := Option.some.inj ((rfl : Γ₀.1.bEdge 1 = some 2).symm.trans hbd.1).symm
    subst hw
    have hw' : w' = 3 :=
      Option.some.inj ((rfl : Γ₀.1.aEdge 2 = some 3).symm.trans hc.2.2.2.2.2.2.2.1).symm
    subst hw'
    set H := applyLambda22 Γ₀.1 1 2 3 true hcan
    have hV : H.verts = {3, 4} := by rw [applyLambda22_verts]; decide
    have hmap3 : normMap H.verts 3 = 1 := by rw [hV, normMap_def]; decide
    have hb_at3 := norm_bEdge H (v := 3) (by rw [hV]; decide); rw [hmap3] at hb_at3
    have hb1 := congr_arg (fun K ↦ K.bEdge 1) hnorm
    rw [hb_at3] at hb1; simp [H, Γ₀, ce52Gamma, mkGraph, Δ] at hb1
  let g₀ : G := ⟨Γ₀, 4, 3, 2, true, hcan4, h4_eq⟩
  let f : P → G := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
  have hle : ∀ g : G, (Finset.univ.filter fun p : P ↦ f p = g).card ≤ 2 := fun g ↦
    card_aLoop_fiber_le (fun _ _ ⟨_, _, _, hcan, _⟩ ↦
      have hc := (canLambda22_def _ _ _ _ _).mp hcan; ⟨hc.1, hc.2.2.2.2.2.2.1⟩) g
  have hlt : (Finset.univ.filter fun p : P ↦ f p = g₀).card < 2 := by
    have hsub : (Finset.univ.filter fun p : P ↦ f p = g₀).card ≤ ({4} : Finset ℕ).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2) ?_
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Subtype.ext <| Prod.ext
          (congr_arg Subtype.val ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)) heq)
      rintro ⟨⟨Γ, v⟩, ⟨w, w', dir, hcan, hnorm⟩⟩ hp
      have hΓ : Γ = Γ₀ := congr_arg Subtype.val (mem_filter.mp hp).2; subst hΓ
      have hc := (canLambda22_def _ _ _ _ _).mp hcan
      have hm : v ∈ ({1, 2, 3, 4} : Finset ℕ) := hc.1
      simp only [mem_insert, mem_singleton] at hm; have ha := hc.2.2.2.2.2.2.1
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd ⟨w, w', dir, hcan, hnorm⟩ h1_ne
      · simp [Γ₀, ce52Gamma, mkGraph] at ha
      · simp [Γ₀, ce52Gamma, mkGraph] at ha
      · simp
    simp at hsub; omega
  have hgt := card_fiber_gt_of_strict_fiber f 2 g₀ hle hlt
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP] at hgt
  change 25 ≤ Nat.card G ∧ Nat.card G ≠ 2 * τ.n * (τ.n - 1)
  have h25 : 25 ≤ Nat.card G := by omega
  exact ⟨h25, by dsimp [τ]; omega⟩

/-! ### 4. Proposition 4.6 ($\kappa_3$-Recurrence, Repaired Fiber, and Counterexample) -/

/-- **Proposition 4.6 (multiplicative form)**: for $n \ge 4$, $\ell_2 = 0$, $k_3 > 0$,
$k_3\, s(\tau) = 2n(n-1)(k_2 - 1)\, s(\tau + \kappa_3)$. -/
theorem prop_claim_6_mul (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃) :
    τ.k₃ * sCount τ = 2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) * sCount (tauAddKappa3 τ) := by
  classical
  have hcard := Nat.card_congr (kappa3Equiv τ hn hl₂ hk₃)
  rw [natCard_sigma_const (fun Γ ↦ Finite.of_equiv _ (isoBEquiv Γ).symm) τ.k₃ natCard_isoB,
    Nat.card_prod, Nat.card_prod,
    natCard_sigma_const (fun Δ ↦ Finite.of_equiv _ (isoALtEquiv Δ).symm) (τ.k₂ - 1)
      (fun Δ ↦ by simpa using natCard_isoA_lt Δ),
    natCard_offDiag_Icc_one, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    natCard_labeledCR, natCard_labeledCR] at hcard; linarith

/-- Divisibility form of Proposition 4.6: $k_3 \mid 2n(n-1)(k_2 - 1)\, s(\tau + \kappa_3)$. -/
theorem prop_claim_6_dvd (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃) :
    τ.k₃ ∣ 2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) * sCount (tauAddKappa3 τ) :=
  ⟨sCount τ, (prop_claim_6_mul τ hn hl₂ hk₃).symm⟩

/-- **Proposition 4.6 (Equation (3))**: $s(\tau) = \frac{2n(n-1)(k_2 - 1)}{k_3}\, s(\tau +
\kappa_3)$ in $\mathbb{N}$. -/
theorem prop_claim_6 (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃) :
    sCount τ = 2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) * sCount (tauAddKappa3 τ) / τ.k₃ := by
  rw [← prop_claim_6_mul τ hn hl₂ hk₃, Nat.mul_div_right _ hk₃]

/-- **Proposition 4.6 (Equation (3), rational form)**. -/
theorem prop_claim_6_rat (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0) (hk₃ : 0 < τ.k₃) :
    (sCount τ : ℚ) =
      2 * (τ.n * ((τ.n - 1 : ℕ) : ℚ) * ((τ.k₂ - 1 : ℕ) : ℚ)) / τ.k₃ *
        sCount (tauAddKappa3 τ) := by
  have h := congr_arg (Nat.cast (R := ℚ)) (prop_claim_6_mul τ hn hl₂ hk₃)
  have hk3 : (τ.k₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk₃)
  push_cast at h; field_simp; linarith

/-- **Proposition 4.6 (repaired pair-fiber count)**: for any fixed $\Delta$ of type
$\tau + \kappa_3$, there are exactly $2n(n-1)(k_2 - 1)$ pairs $(\Gamma, e)$ whose normalized
$\kappa_3$-move image is $\Delta$. -/
theorem prop_claim_6_pair_fiber_card (τ : CombType) (hn : 4 ≤ τ.n) (hl₂ : τ.l₂ = 0)
    (hk₃ : 0 < τ.k₃) (Δ : LabeledCRGraph (tauAddKappa3 τ)) :
    Nat.card { p : LabeledCRGraph τ × (ℕ × ℕ) //
      ∃ (v' w' : ℕ) (hcan : CanKappa3 p.1.1 p.2.1 p.2.2 v' w'),
        (applyKappa3 p.1.1 p.2.1 p.2.2 v' w' hcan).norm = Δ.1 } =
      2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) := by
  let e := kappa3Equiv τ hn hl₂ hk₃
  have e1 : { p : LabeledCRGraph τ × (ℕ × ℕ) //
        ∃ (v' w' : ℕ) (hcan : CanKappa3 p.1.1 p.2.1 p.2.2 v' w'),
          (applyKappa3 p.1.1 p.2.1 p.2.2 v' w' hcan).norm = Δ.1 } ≃
      { q : Σ Γ : LabeledCRGraph τ,
          { p : ℕ × ℕ // p.1 ∈ Γ.1.verts ∧ p.2 ∈ Γ.1.verts ∧ p.1 ≠ p.2 ∧
            Γ.1.bEdge p.1 = some p.2 ∧ Γ.1.bEdge p.2 = none } //
        (e q).1.1 = Δ } :=
    { toFun := fun ⟨⟨Γ, ⟨v, w⟩⟩, hp⟩ ↦
        have hv : v ∈ Γ.1.verts ∧ w ∈ Γ.1.verts ∧ v ≠ w ∧
            Γ.1.bEdge v = some w ∧ Γ.1.bEdge w = none := by
          rcases hp with ⟨v', w', hcan, _⟩; have hc := (canKappa3_def _ _ _ _ _).mp hcan
          exact ⟨hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ⟨⟨Γ, ⟨(v, w), hv⟩⟩, Subtype.ext <| by
          rcases hp with ⟨v', w', hcan, hnorm⟩
          rw [kappa3Equiv_apply_fst_val τ hn hl₂ hk₃ ⟨Γ, ⟨(v, w), hv⟩⟩ v' w' hcan, hnorm]⟩
      invFun := fun ⟨⟨Γ, ⟨⟨v, w⟩, hv, hw, hvw, hbv, hbw⟩⟩, hq⟩ ↦
        have hex := canKappa3_of_isolatedB (by rw [card_cr Γ]; exact hn)
          (by rw [Γ.2.2]; exact hl₂) hv hw hvw hbv hbw
        ⟨(Γ, (v, w)), hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec, by
          rw [← kappa3Equiv_apply_fst_val τ hn hl₂ hk₃ ⟨Γ, ⟨(v, w), hv, hw, hvw, hbv, hbw⟩⟩
            hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec]
          exact congr_arg Subtype.val hq⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _, _, _, _, _⟩⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr (e1.trans (sigmaFiberEquiv e Δ)), Nat.card_prod, Nat.card_prod,
    show Nat.card { p : ℕ × ℕ // p.1 ∈ Δ.1.verts ∧ p.2 ∈ Δ.1.verts ∧ p.1 < p.2 ∧
      Δ.1.aEdge p.1 = some p.2 } = τ.k₂ - 1 from by simpa using natCard_isoA_lt Δ,
    natCard_offDiag_Icc_one, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

private def ce6Gamma : WeakLabeledGraph :=
  mkGraph {1, 2, 3, 4} (fun | 1 => some 2 | 2 => some 1 | 3 => some 4 | 4 => some 3 | _ => none)
    (fun | 1 => some 3 | 4 => some 2 | _ => none) (by decide) ⟨1, by simp⟩
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl)
    (fun u hu ↦ by rcases u with _ | _ | _ | _ | _ | u <;> simp at hu <;> rfl) (by decide)
    (fun u hu v hv ↦ by
      have h4 := conn_path4
        (a := fun | 1 => some 2 | 2 => some 1 | 3 => some 4 | 4 => some 3 | _ => none)
        (b := fun | 1 => some 3 | 4 => some 2 | _ => none) (w := 2) (x := 1) (y := 3) (z := 4)
        (rtg_of_a rfl) (rtg_of_a rfl) (rtg_of_b rfl) (rtg_of_bi rfl) (rtg_of_a rfl) (rtg_of_a rfl)
      have heq : ({1, 2, 3, 4} : Finset ℕ) = {2, 1, 3, 4} := by decide
      exact h4 u (heq ▸ hu) v (heq ▸ hv))
private lemma ce6Gamma_prop : ce6Gamma.IsProperlyLabeled := by rw [isProperlyLabeled_iff]; decide
private lemma ce6Gamma_combType : ce6Gamma.combType = ⟨4, 2, 2, 0, 0⟩ :=
  combType_eq_of_isoB_set ce6Gamma ⟨4, 2, 2, 0, 0⟩ {1, 4} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Erratum counterexample for Proposition 4.6 ($\kappa_3$ graph-fiber)**: at
$\tau = (4, 2, 2, 0, 0)$ and $\Delta = \Delta_2$ of type $\tau + \kappa_3 = (2, 1, 1, 0, 0)$,
the set of labeled cyclically reduced graphs $\Gamma$ of type $\tau$ admitting a $\kappa_3$-move
to $\Delta_2$ has cardinality $\ge 13 > 12 = \frac{2n(n-1)(k_2 - 1)}{k_3}$. -/
theorem prop_claim_6_graph_fiber_counterexample :
    let τ : CombType := ⟨4, 2, 2, 0, 0⟩
    let Δ : LabeledCRGraph (tauAddKappa3 τ) :=
      ⟨delta2, by rw [isProperlyLabeled_iff, delta2_verts]; decide,
        by rw [delta2_combType, tauAddKappa3_def]; rfl⟩
    13 ≤ Nat.card { Γ : LabeledCRGraph τ //
      ∃ (v w v' w' : ℕ) (hcan : CanKappa3 Γ.1 v w v' w'),
        (applyKappa3 Γ.1 v w v' w' hcan).norm = Δ.1 } ∧
    Nat.card { Γ : LabeledCRGraph τ //
      ∃ (v w v' w' : ℕ) (hcan : CanKappa3 Γ.1 v w v' w'),
        (applyKappa3 Γ.1 v w v' w' hcan).norm = Δ.1 } ≠
      2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) / τ.k₃ := by
  classical
  let τ : CombType := ⟨4, 2, 2, 0, 0⟩
  let Δ : LabeledCRGraph (tauAddKappa3 τ) :=
    ⟨delta2, by rw [isProperlyLabeled_iff, delta2_verts]; decide,
      by rw [delta2_combType, tauAddKappa3_def]; rfl⟩
  let P := { p : LabeledCRGraph τ × (ℕ × ℕ) //
    ∃ (v' w' : ℕ) (hcan : CanKappa3 p.1.1 p.2.1 p.2.2 v' w'),
      (applyKappa3 p.1.1 p.2.1 p.2.2 v' w' hcan).norm = Δ.1 }
  let G := { Γ : LabeledCRGraph τ //
    ∃ (v w v' w' : ℕ) (hcan : CanKappa3 Γ.1 v w v' w'),
      (applyKappa3 Γ.1 v w v' w' hcan).norm = Δ.1 }
  have hP : Nat.card P = 24 := prop_claim_6_pair_fiber_card τ (by decide) rfl (by decide) Δ
  have _ : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype P := Fintype.ofFinite P
  let Γ₀ : LabeledCRGraph τ := ⟨ce6Gamma, ce6Gamma_prop, ce6Gamma_combType⟩
  have hcan42 : CanKappa3 Γ₀.1 4 2 3 1 :=
    (canKappa3_def _ _ _ _ _).mpr ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩
  have h42_eq : (applyKappa3 Γ₀.1 4 2 3 1 hcan42).norm = Δ.1 := by
    set H := applyKappa3 Γ₀.1 4 2 3 1 hcan42
    have hV : H.verts = {1, 3} := by rw [applyKappa3_verts]; decide
    have hm1 : normMap H.verts 1 = 1 := by rw [hV, normMap_def]; decide
    have hm3 : normMap H.verts 3 = 2 := by rw [hV, normMap_def]; decide
    have hNV : H.norm.verts = {1, 2} := by rw [norm_verts, hV]; decide
    apply ext_on_verts (by rw [hNV, delta2_verts])
    · intro u hu; rw [hNV] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · have h := norm_aEdge H (v := 1) (by rw [hV]; decide)
        rw [hm1, show H.aEdge 1 = some 3 by simp [H, Γ₀, ce6Gamma, mkGraph], Option.map_some,
          hm3] at h; simp [h, Δ]
      · have h := norm_aEdge H (v := 3) (by rw [hV]; decide)
        rw [hm3, show H.aEdge 3 = some 1 by simp [H, Γ₀, ce6Gamma, mkGraph], Option.map_some,
          hm1] at h; simp [h, Δ]
    · intro u hu; rw [hNV] at hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · have h := norm_bEdge H (v := 1) (by rw [hV]; decide)
        rw [hm1, show H.bEdge 1 = some 3 by simp [H, Γ₀, ce6Gamma, mkGraph], Option.map_some,
          hm3] at h; simp [h, Δ]
      · have h := norm_bEdge H (v := 3) (by rw [hV]; decide)
        rw [hm3, show H.bEdge 3 = none by simp [H, Γ₀, ce6Gamma, mkGraph], Option.map_none] at h
        simp [h, Δ]
  have h13_ne : ¬ ∃ (v' w' : ℕ) (hcan : CanKappa3 Γ₀.1 1 3 v' w'),
      (applyKappa3 Γ₀.1 1 3 v' w' hcan).norm = Δ.1 := by
    rintro ⟨v', w', hcan, hnorm⟩
    have hc := (canKappa3_def _ _ _ _ _).mp hcan
    have hv' : v' = 2 :=
      Option.some.inj ((rfl : Γ₀.1.aEdge 1 = some 2).symm.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.1).symm
    have hw' : w' = 4 :=
      Option.some.inj ((rfl : Γ₀.1.aEdge 3 = some 4).symm.trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2).symm
    subst hv'; subst hw'
    set H := applyKappa3 Γ₀.1 1 3 2 4 hcan
    have hV : H.verts = {2, 4} := by rw [applyKappa3_verts]; decide
    have hmap2 : normMap H.verts 2 = 1 := by rw [hV, normMap_def]; decide
    have hb_at2 := norm_bEdge H (v := 2) (by rw [hV]; decide); rw [hmap2] at hb_at2
    have hb1 := congr_arg (fun K ↦ K.bEdge 1) hnorm
    rw [hb_at2] at hb1; simp [H, Γ₀, ce6Gamma, mkGraph, Δ] at hb1
  let g₀ : G := ⟨Γ₀, 4, 2, 3, 1, hcan42, h42_eq⟩
  let f : P → G := fun ⟨⟨Γ, ⟨v, w⟩⟩, h⟩ ↦ ⟨Γ, v, w, h⟩
  have hinj_fib : ∀ (g : G) {p₁ p₂ : P}, f p₁ = g → f p₂ = g → p₁.1.2.1 = p₂.1.2.1 → p₁ = p₂ := by
    intro g p₁ p₂ h1 h2 heq
    have hΓ : p₁.1.1 = p₂.1.1 := congr_arg Subtype.val (h1.trans h2.symm)
    rcases p₁.2 with ⟨_, _, hcan1, _⟩; rcases p₂.2 with ⟨_, _, hcan2, _⟩
    have hb1 := ((canKappa3_def _ _ _ _ _).mp hcan1).2.2.2.2.2.2.2.2.2.2.1
    have hb2 := ((canKappa3_def _ _ _ _ _).mp hcan2).2.2.2.2.2.2.2.2.2.2.1
    rw [hΓ, heq] at hb1
    exact Subtype.ext (Prod.ext hΓ (Prod.ext heq (Option.some.inj (hb1.symm.trans hb2))))
  have hle : ∀ g : G, (Finset.univ.filter fun p : P ↦ f p = g).card ≤ 2 := fun g ↦ by
    have hcard_le : (Finset.univ.filter fun p : P ↦ f p = g).card ≤
        (g.1.1.verts.filter fun v ↦
          ∃ w, w ≠ v ∧ g.1.1.bEdge v = some w ∧ g.1.1.bEdge w = none).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2.1) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ hinj_fib g (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2 heq)
      have hΓ : p.1.1 = g.1 := congr_arg Subtype.val (mem_filter.mp hp).2
      rcases p.2 with ⟨_, _, hcan, _⟩; have hc := (canKappa3_def _ _ _ _ _).mp hcan; rw [hΓ] at hc
      exact mem_filter.mpr ⟨hc.1, p.1.2.2, hc.2.2.2.2.1.symm,
        hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [← combType_k₃, g.1.2.2] at hcard_le; exact hcard_le
  have hlt : (Finset.univ.filter fun p : P ↦ f p = g₀).card < 2 := by
    have hsub : (Finset.univ.filter fun p : P ↦ f p = g₀).card ≤ ({4} : Finset ℕ).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2.1) ?_
        (fun p₁ hp₁ p₂ hp₂ heq ↦ hinj_fib g₀ (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2 heq)
      rintro ⟨⟨Γ, ⟨v, w⟩⟩, ⟨v', w', hcan, hnorm⟩⟩ hp
      have hΓ : Γ = Γ₀ := congr_arg Subtype.val (mem_filter.mp hp).2; subst hΓ
      have hc := (canKappa3_def _ _ _ _ _).mp hcan; have hm : v ∈ ({1, 2, 3, 4} : Finset ℕ) := hc.1
      simp only [mem_insert, mem_singleton] at hm; have hb := hc.2.2.2.2.2.2.2.2.2.2.1
      rcases hm with rfl | rfl | rfl | rfl
      · have hw : w = 3 := by simp [Γ₀, ce6Gamma, mkGraph] at hb; exact hb.symm
        subst hw; exact absurd ⟨v', w', hcan, hnorm⟩ h13_ne
      · simp [Γ₀, ce6Gamma, mkGraph] at hb
      · simp [Γ₀, ce6Gamma, mkGraph] at hb
      · simp
    simp at hsub; omega
  have hgt := card_fiber_gt_of_strict_fiber f 2 g₀ hle hlt
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP] at hgt
  change 13 ≤ Nat.card G ∧ Nat.card G ≠ 2 * τ.n * (τ.n - 1) * (τ.k₂ - 1) / τ.k₃
  have h13 : 13 ≤ Nat.card G := by omega
  exact ⟨h13, by dsimp [τ]; omega⟩

/-! ### 5. Section 5.4 Precomputation Bound -/

private lemma two_mul_k₃_add_l₃_le (Γ : WeakLabeledGraph) :
    2 * Γ.combType.k₃ + Γ.combType.l₃ ≤ Γ.verts.card := by
  classical
  let T := Γ.verts.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none
  let H := T.image fun v ↦ (Γ.bEdge v).getD 0
  let L := Γ.verts.filter fun v ↦ Γ.bEdge v = some v
  have hH_card : H.card = T.card := Finset.card_image_of_injOn fun u hu v hv heq ↦ by
    rcases mem_filter.mp hu with ⟨_, _, _, hbu, _⟩; rcases mem_filter.mp hv with ⟨_, _, _, hbv, _⟩
    rw [hbu, hbv] at heq; dsimp only [Option.getD_some] at heq; subst heq; exact Γ.bEdge_inj hbu hbv
  have hH_sub : H ⊆ Γ.verts := fun w hw ↦ by
    rcases mem_image.mp hw with ⟨v, hv, rfl⟩
    rcases mem_filter.mp hv with ⟨_, _, _, hbv, _⟩; rw [hbv]; exact (Γ.bEdge_mem hbv).2
  have hH_none : ∀ w ∈ H, Γ.bEdge w = none := fun w hw ↦ by
    rcases mem_image.mp hw with ⟨v, hv, rfl⟩
    rcases mem_filter.mp hv with ⟨_, _, _, hbv, hbz⟩; rw [hbv]; exact hbz
  have hTH : Disjoint T H := disjoint_left.mpr fun v hvT hvH ↦ by
    rcases mem_filter.mp hvT with ⟨_, _, _, hbv, _⟩; rw [hH_none v hvH] at hbv; simp at hbv
  have hTL : Disjoint T L := disjoint_left.mpr fun v hvT hvL ↦ by
    rcases mem_filter.mp hvT with ⟨_, _, hne, hbv, _⟩
    exact hne (Option.some.inj (hbv.symm.trans (mem_filter.mp hvL).2))
  have hHL : Disjoint H L := disjoint_left.mpr fun v hvH hvL ↦ by
    have hbv' := (mem_filter.mp hvL).2; rw [hH_none v hvH] at hbv'; simp at hbv'
  have hle := card_le_card (union_subset (union_subset (filter_subset _ _) hH_sub)
    (filter_subset _ _) : (T ∪ H) ∪ L ⊆ Γ.verts)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hTL, hHL⟩),
    card_union_of_disjoint hTH, hH_card, ← combType_k₃, ← combType_l₃] at hle; omega

/-- **Section 5.4 precomputation bound**: for every $n \ge 1$, there are at most $n^4$ combinatorial
types $\tau = (n, k_2, k_3, \ell_2, \ell_3)$ of size $n$ with $s(\tau) > 0$. -/
theorem card_nonzero_sCount_le (n : ℕ) (hn : 1 ≤ n) :
    Nat.card { τ : CombType // τ.n = n ∧ 0 < sCount τ } ≤ n ^ 4 := by
  by_cases h1 : n = 1
  · subst h1
    have hsub : Subsingleton { τ : CombType // τ.n = 1 ∧ 0 < sCount τ } :=
      ⟨fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ Subtype.ext <| by
        have h : ∀ τ : CombType, τ.n = 1 → 0 < sCount τ → τ = ⟨1, 0, 0, 1, 1⟩ := fun τ hn1 hp ↦ by
          by_contra hne; have := sCount_eq_zero_of_n_eq_one hn1 hne; omega
        exact (h τ₁ h₁.1 h₁.2).trans (h τ₂ h₂.1 h₂.2).symm⟩
    simpa using Nat.card_le_card_of_injective
      (f := fun (_ : { τ : CombType // τ.n = 1 ∧ 0 < sCount τ }) ↦ (0 : Fin 1))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  · have hn2 : 2 ≤ n := by omega
    have hrel : ∀ τ : { τ : CombType // τ.n = n ∧ 0 < sCount τ },
        2 * τ.1.k₂ + τ.1.l₂ = n ∧ 2 * τ.1.k₃ + τ.1.l₃ ≤ n := fun ⟨τ, hτn, hpos⟩ ↦ by
      rw [sCount_def, Fintype.card_pos_iff] at hpos; rcases hpos with ⟨Γ⟩
      have hA := Γ.1.two_mul_k₂_add_l₂; have hB := two_mul_k₃_add_l₃_le Γ.1
      rw [← combType_n, Γ.2.2, hτn] at hA hB; exact ⟨hA, hB⟩
    let emb : { τ : CombType // τ.n = n ∧ 0 < sCount τ } →
        Fin (n / 2 + 1) × Fin (n / 2 + 1) × Fin (n + 1) := fun τ ↦
      have hr := hrel τ; (⟨τ.1.k₂, by omega⟩, ⟨τ.1.k₃, by omega⟩, ⟨τ.1.l₃, by omega⟩)
    have hinj : Function.Injective emb := fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq ↦ by
      have hr₁ := hrel ⟨τ₁, h₁⟩; have hr₂ := hrel ⟨τ₂, h₂⟩
      have hk2 : τ₁.k₂ = τ₂.k₂ := congr_arg (fun p ↦ p.1.1) heq
      have hk3 : τ₁.k₃ = τ₂.k₃ := congr_arg (fun p ↦ p.2.1.1) heq
      have hl3 : τ₁.l₃ = τ₂.l₃ := congr_arg (fun p ↦ p.2.2.1) heq
      apply Subtype.ext; rcases τ₁ with ⟨_, _, _, _, _⟩; rcases τ₂ with ⟨_, _, _, _, _⟩
      dsimp only at h₁ h₂ hr₁ hr₂ hk2 hk3 hl3; congr <;> omega
    have hcard := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
    have hpoly : (n / 2 + 1) * ((n / 2 + 1) * (n + 1)) ≤ n ^ 4 := by
      have hm : 2 * (n / 2 + 1) ≤ n + 2 := by omega
      have h4 := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul hm hm)
      have hsq : 2 * n ≤ n * n := by nlinarith
      have hcu : 4 * n ≤ n * n * n := by nlinarith
      have hstep : (n + 2) * (n + 2) * (n + 1) ≤ 4 * n ^ 4 := by nlinarith
      nlinarith
    exact hcard.trans hpoly

end

end Papers.arxiv_2310_18923
