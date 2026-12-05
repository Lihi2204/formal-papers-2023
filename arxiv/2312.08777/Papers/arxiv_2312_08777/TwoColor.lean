module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08777.Defs
public import Papers.arxiv_2312_08777.TwoColorWitnesses
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence and Order Bounds for $(b, r)$-Flip Graphs

Formalizes the complete classification of `2`-colour flip sequences $(b, r)$, the rooted triangle
double-counting identities, the upper bounds on the minimum vertex order $h(b, r)$ via the
coloured Cartesian product $K_{r+x, r+x} \ \square \ K_{b+1-x}$, the closed-form optimal parameter
$x_0$, and the non-existence of $(1, r)$-weak-flip graphs from Caro, Lauri, Mifsud, Yuster, and
Zarb, *Flip colouring of graphs* (`arXiv:2312.08777v1`).

## Main declarations

- **Rooted triangle types and double counting (`rbLemma1`)**:
  - `Papers.arxiv_2312_08777.RootedTriangleType`,
  - `Papers.arxiv_2312_08777.hasRootedTriangleType`,
  - `Papers.arxiv_2312_08777.rootedTriangleCount`,
  - `Papers.arxiv_2312_08777.colorOpenNeighEdges_zero_eq_sum_rootedTriangleCount`,
  - `Papers.arxiv_2312_08777.colorOpenNeighEdges_one_eq_sum_rootedTriangleCount`,
  - `Papers.arxiv_2312_08777.rootedTriangleCount_BBB_add_BBR_le_choose`,
  - `Papers.arxiv_2312_08777.sum_rootedTriangleCount_RRB_and_BBR`.
- **Upper bound on $r$, classification, and sharpness (`rb_upperBoundThm`, `RBClassification`)**:
  - `Papers.arxiv_2312_08777.lt_choose_succ_two_of_isFlipSequence`,
  - `Papers.arxiv_2312_08777.bounds_of_isFlipSequence`,
  - `Papers.arxiv_2312_08777.not_isFlipSequence_of_lt_three`,
  - `Papers.arxiv_2312_08777.not_isFlipSequence_two`,
  - `Papers.arxiv_2312_08777.not_isFlipSequence_choose_succ_two`,
  - `Papers.arxiv_2312_08777.isFlipSequence_two_color_iff`.
- **Order bounds on $h(b, r)$ (`upperbound_hrb`, `minima_hrb`, `hrb_best_bound`)**:
  - `Papers.arxiv_2312_08777.minFlipOrder_le_two_mul_of_choose_gt`,
  - `Papers.arxiv_2312_08777.minFlipOrder_le_sInf_two_mul`,
  - `Papers.arxiv_2312_08777.optimalFactorParam`,
  - `Papers.arxiv_2312_08777.optimalFactorParam_spec`,
  - `Papers.arxiv_2312_08777.minFlipOrder_le_floor_bound`,
  - `Papers.arxiv_2312_08777.minFlipOrder_pred_le`.
- **Non-existence of $(1, r)$-weak-flip graphs (`sec` 3.2)**:
  - `Papers.arxiv_2312_08777.not_isWeakFlipGraph_one`.

## Source correspondence

Corresponds to `arXiv:2312.08777v1`, Section 3 (`sections/section3.tex`):
- Lines 14–36: `RootedTriangleType`, `hasRootedTriangleType`,
  `rootedTriangleCount`, `sum_rootedTriangleCount_RRB_and_BBR`.
- Lines 38–65: `colorOpenNeighEdges_zero_eq_sum_rootedTriangleCount`,
  `colorOpenNeighEdges_one_eq_sum_rootedTriangleCount`, `rootedTriangleCount_BBB_add_BBR_le_choose`,
  `lt_choose_succ_two_of_isFlipSequence`, `bounds_of_isFlipSequence`.
- Lines 6–8, 67–73: `isFlipSequence_two_color_iff`,
  `not_isFlipSequence_of_lt_three`, `not_isFlipSequence_two`,
  `not_isFlipSequence_choose_succ_two`.
- Lines 80–89: `minFlipOrder_le_two_mul_of_choose_gt`,
  `minFlipOrder_le_sInf_two_mul`.
- Lines 92–128: `optimalFactorParam`,
  `optimalFactorParam_spec`, `minFlipOrder_le_floor_bound`, `minFlipOrder_pred_le`.
- Lines 147–155: `not_isWeakFlipGraph_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08777

open SimpleGraph Finset

section RootedTriangles

variable {V : Type*}

/-- The six colour types `BBB, BBR, BRB, BRR, RRB, RRR` of a triangle rooted at a vertex `v` in a
`2`-edge-coloured graph (`0` = blue, `1` = red). -/
inductive RootedTriangleType : Type
  | BBB | BBR | BRB | BRR | RRB | RRR
  deriving DecidableEq, Repr

/-- Predicate stating that `e = {u, w}` is the opposite edge of a triangle `{v, u, w}` rooted at
`v` of colour type `t` under `C : G.EdgeLabeling (Fin 2)`. -/
def hasRootedTriangleType {G : SimpleGraph V} (C : G.EdgeLabeling (Fin 2))
    (t : RootedTriangleType) (v : V) (e : Sym2 V) : Prop :=
  match t with
  | .BBB => e ∈ (C.labelGraph 0).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 0).Adj v x
  | .BBR => e ∈ (C.labelGraph 1).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 0).Adj v x
  | .BRB => e ∈ (C.labelGraph 0).edgeSet ∧
      (∃ x ∈ e, (C.labelGraph 0).Adj v x) ∧ (∃ x ∈ e, (C.labelGraph 1).Adj v x)
  | .BRR => e ∈ (C.labelGraph 1).edgeSet ∧
      (∃ x ∈ e, (C.labelGraph 0).Adj v x) ∧ (∃ x ∈ e, (C.labelGraph 1).Adj v x)
  | .RRB => e ∈ (C.labelGraph 0).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 1).Adj v x
  | .RRR => e ∈ (C.labelGraph 1).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 1).Adj v x

/-- Number `T_{XYZ}(v)` of triangles of type `t` rooted at vertex `v`. -/
noncomputable def rootedTriangleCount [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (t : RootedTriangleType) (v : V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun e : Sym2 V ↦ hasRootedTriangleType C t v e)

private lemma adj_labelGraph_zero_or_one {G : SimpleGraph V} (C : G.EdgeLabeling (Fin 2))
    {v w : V} (h : G.Adj v w) :
    (C.labelGraph 0).Adj v w ∨ (C.labelGraph 1).Adj v w := by
  have hc : C.get v w h = 0 ∨ C.get v w h = 1 := by
    generalize C.get v w h = c; fin_cases c <;> simp
  rcases hc with hc0 | hc1
  · exact Or.inl ((EdgeLabeling.labelGraph_adj v w).mpr ⟨h, hc0⟩)
  · exact Or.inr ((EdgeLabeling.labelGraph_adj v w).mpr ⟨h, hc1⟩)

private lemma not_adj_labelGraph_zero_and_one {G : SimpleGraph V} (C : G.EdgeLabeling (Fin 2))
    {v w : V} : ¬ ((C.labelGraph 0).Adj v w ∧ (C.labelGraph 1).Adj v w) := by
  rintro ⟨h0, h1⟩; rw [EdgeLabeling.labelGraph_adj] at h0 h1
  obtain ⟨_, hc0⟩ := h0; obtain ⟨_, hc1⟩ := h1; rw [hc0] at hc1; exact absurd hc1 (by decide)

private lemma colorOpenNeighEdges_decomp_aux [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (z : Fin 2) (v : V) :
    colorOpenNeighEdges C z v =
      (by classical exact #(Finset.univ.filter fun e : Sym2 V ↦
        e ∈ (C.labelGraph z).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 0).Adj v x)) +
      (by classical exact #(Finset.univ.filter fun e : Sym2 V ↦
        e ∈ (C.labelGraph z).edgeSet ∧
          (∃ x ∈ e, (C.labelGraph 0).Adj v x) ∧ (∃ x ∈ e, (C.labelGraph 1).Adj v x))) +
      (by classical exact #(Finset.univ.filter fun e : Sym2 V ↦
        e ∈ (C.labelGraph z).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 1).Adj v x)) := by
  classical
  let A := (C.labelGraph z).edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w
  let S0 := Finset.univ.filter fun e : Sym2 V ↦
    e ∈ (C.labelGraph z).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 0).Adj v x
  let S01 := Finset.univ.filter fun e : Sym2 V ↦
    e ∈ (C.labelGraph z).edgeSet ∧
      (∃ x ∈ e, (C.labelGraph 0).Adj v x) ∧ (∃ x ∈ e, (C.labelGraph 1).Adj v x)
  let S1 := Finset.univ.filter fun e : Sym2 V ↦
    e ∈ (C.labelGraph z).edgeSet ∧ ∀ x ∈ e, (C.labelGraph 1).Adj v x
  have hpart : A = (S0 ∪ S01) ∪ S1 := by
    ext e; induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [A, S0, S01, S1, mem_filter, mem_edgeFinset, mem_univ, true_and, mem_union,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp]
      constructor
      · rintro ⟨hez, ha, hb⟩
        rcases adj_labelGraph_zero_or_one C ha with ha0 | ha1 <;>
          rcases adj_labelGraph_zero_or_one C hb with hb0 | hb1
        · exact Or.inl (Or.inl ⟨hez, ha0, hb0⟩)
        · exact Or.inl (Or.inr ⟨hez, Or.inl ha0, Or.inr ⟨b, rfl, hb1⟩⟩)
        · exact Or.inl (Or.inr ⟨hez, Or.inr ⟨b, rfl, hb0⟩, Or.inl ha1⟩)
        · exact Or.inr ⟨hez, ha1, hb1⟩
      · rintro ((⟨hez, ha0, hb0⟩ | ⟨hez, ha0 | ⟨_, rfl, hb0⟩, ha1 | ⟨_, rfl, hb1⟩⟩) |
            ⟨hez, ha1, hb1⟩)
        · exact ⟨hez, C.labelGraph_le ha0, C.labelGraph_le hb0⟩
        · exact absurd ⟨ha0, ha1⟩ (not_adj_labelGraph_zero_and_one C)
        · exact ⟨hez, C.labelGraph_le ha0, C.labelGraph_le hb1⟩
        · exact ⟨hez, C.labelGraph_le ha1, C.labelGraph_le hb0⟩
        · exact absurd ⟨hb0, hb1⟩ (not_adj_labelGraph_zero_and_one C)
        · exact ⟨hez, C.labelGraph_le ha1, C.labelGraph_le hb1⟩
  have hd01 : Disjoint S0 S01 := by
    rw [Finset.disjoint_left]; intro e he0 he01
    simp only [S0, S01, mem_filter, mem_univ, true_and] at he0 he01
    rcases he01.2.2 with ⟨x, hx, hx1⟩; exact not_adj_labelGraph_zero_and_one C ⟨he0.2 x hx, hx1⟩
  have hd01_1 : Disjoint (S0 ∪ S01) S1 := by
    rw [Finset.disjoint_left]; intro e he01 he1
    simp only [S0, S01, S1, mem_filter, mem_univ, true_and, mem_union] at he01 he1
    rcases he01 with ⟨_, h0⟩ | ⟨_, ⟨x, hx, hx0⟩, _⟩
    · induction e using Sym2.inductionOn with
      | hf a _ =>
        exact not_adj_labelGraph_zero_and_one C
          ⟨h0 a (Sym2.mem_mk_left a _), he1.2 a (Sym2.mem_mk_left a _)⟩
    · exact not_adj_labelGraph_zero_and_one C ⟨hx0, he1.2 x hx⟩
  have hA : colorOpenNeighEdges C z v = A.card := by
    convert colorOpenNeighEdges_eq_card_filter C z v
  rw [hA, hpart, Finset.card_union_of_disjoint hd01_1, Finset.card_union_of_disjoint hd01]

private lemma card_filter_univ_congr {α : Type*} [Fintype α] (P Q : α → Prop)
    {_ : DecidablePred P} {_ : DecidablePred Q} (h : ∀ x, P x ↔ Q x) :
    #(Finset.univ.filter P) = #(Finset.univ.filter Q) :=
  Finset.card_bij (fun x _ ↦ x)
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (h x).mp (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ hxy ↦ hxy)
    (fun x hx ↦ ⟨x, mem_filter.mpr ⟨mem_univ _, (h x).mpr (mem_filter.mp hx).2⟩, rfl⟩)

/-- Decomposition of open-neighbourhood blue edge count
`e_B(v) = T_BBB(v) + T_BRB(v) + T_RRB(v)`. -/
theorem colorOpenNeighEdges_zero_eq_sum_rootedTriangleCount [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (v : V) :
    colorOpenNeighEdges C 0 v =
      rootedTriangleCount C .BBB v + rootedTriangleCount C .BRB v +
        rootedTriangleCount C .RRB v := by
  rw [colorOpenNeighEdges_decomp_aux C 0 v]; dsimp only [rootedTriangleCount, hasRootedTriangleType]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact card_filter_univ_congr _ _ fun _ ↦ Iff.rfl

/-- Decomposition of open-neighbourhood red edge count `e_R(v) = T_RRR(v) + T_BBR(v) + T_BRR(v)`. -/
theorem colorOpenNeighEdges_one_eq_sum_rootedTriangleCount [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (v : V) :
    colorOpenNeighEdges C 1 v =
      rootedTriangleCount C .RRR v + rootedTriangleCount C .BBR v +
        rootedTriangleCount C .BRR v := by
  rw [colorOpenNeighEdges_decomp_aux C 1 v, add_comm, ← add_assoc]
  dsimp only [rootedTriangleCount, hasRootedTriangleType]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact card_filter_univ_congr _ _ fun _ ↦ Iff.rfl

/-- Triangles of type `BBB` or `BBR` rooted at `v` correspond to edges inside the blue
neighbourhood of `v`, hence `T_BBB(v) + T_BBR(v) ≤ choose (deg_B(v)) 2`. -/
theorem rootedTriangleCount_BBB_add_BBR_le_choose [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (v : V) :
    rootedTriangleCount C .BBB v + rootedTriangleCount C .BBR v ≤
      Nat.choose (colorDeg C 0 v) 2 := by
  classical
  let S0 := Finset.univ.filter fun e : Sym2 V ↦ hasRootedTriangleType C .BBB v e
  let S1 := Finset.univ.filter fun e : Sym2 V ↦ hasRootedTriangleType C .BBR v e
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro e h0 h1; rw [Finset.mem_filter] at h0 h1
    induction e using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨he0, _⟩ := h0.2; obtain ⟨he1, _⟩ := h1.2
      exact not_adj_labelGraph_zero_and_one C ⟨he0, he1⟩
  let NB : Finset V := (C.labelGraph 0).neighborFinset v
  have hle : (S0 ∪ S1).card ≤ (NB.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ e.toFinset) ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
      induction e using Sym2.inductionOn with
      | hf a b =>
        have hab : a ≠ b := by
          rcases he with ⟨_, he0, _⟩ | ⟨_, he1, _⟩
          · exact (C.labelGraph 0).ne_of_adj he0
          · exact (C.labelGraph 1).ne_of_adj he1
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        dsimp only; rw [Sym2.toFinset_mk_eq]
        refine ⟨fun x hx ↦ ?_, Finset.card_pair hab⟩
        simp only [NB, mem_neighborFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> (rcases he with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h _ (by simp))
    · intro e₁ _ e₂ _ h
      induction e₁ using Sym2.inductionOn with
      | hf a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf a₂ b₂ =>
          simp only [Sym2.toFinset_mk_eq] at h
          have h1 := (Finset.ext_iff.mp h) a₁; have h2 := (Finset.ext_iff.mp h) b₁
          have h3 := (Finset.ext_iff.mp h) a₂; have h4 := (Finset.ext_iff.mp h) b₂
          simp only [mem_insert, mem_singleton, true_or, or_true, true_iff, iff_true]
            at h1 h2 h3 h4
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> subst_vars <;> simp
  calc rootedTriangleCount C .BBB v + rootedTriangleCount C .BBR v
      = (S0 ∪ S1).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (NB.powersetCard 2).card := hle
    _ = Nat.choose (colorDeg C 0 v) 2 := by
        rw [Finset.card_powersetCard, card_neighborFinset_eq_degree, ← colorDeg_eq_degree]

private lemma card_filter_prod_fst {α β : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) {a : α}
    [DecidablePred fun p : α × β ↦ P p.1 p.2] [DecidablePred fun b ↦ P a b] (ha : a ∈ A) :
    (((A ×ˢ B).filter fun p : α × β ↦ P p.1 p.2).filter fun p ↦ p.1 = a).card =
      (B.filter fun b ↦ P a b).card := by
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_product] at hp ⊢
    rcases hp with ⟨⟨⟨_, hb⟩, hP⟩, rfl⟩; exact ⟨hb, hP⟩
  · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
  · intro b hb; simp only [mem_filter] at hb; exact ⟨(a, b), by simp [ha, hb.1, hb.2], rfl⟩

private lemma card_filter_prod_snd {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) {b : β}
    [DecidablePred fun p : α × β ↦ P p.1 p.2] [DecidablePred fun a ↦ P a b] (hb : b ∈ B) :
    (((A ×ˢ B).filter fun p : α × β ↦ P p.1 p.2).filter fun p ↦ p.2 = b).card =
      (A.filter fun a ↦ P a b).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_product] at hp ⊢
    rcases hp with ⟨⟨⟨ha, _⟩, hP⟩, rfl⟩; exact ⟨ha, hP⟩
  · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · intro a ha; simp only [mem_filter] at ha; exact ⟨(a, b), by simp [ha.1, hb, ha.2], rfl⟩

private lemma two_mul_sum_rootedTriangleCount_RRB [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) :
    2 * ∑ v : V, rootedTriangleCount C .RRB v = ∑ v : V, rootedTriangleCount C .BRR v := by
  classical
  let P : V → V × V → Prop := fun v p ↦
    s(p.1, p.2) ∈ (C.labelGraph 0).edgeSet ∧
      (C.labelGraph 1).Adj v p.1 ∧ (C.labelGraph 1).Adj v p.2
  let T : Finset (V × V × V) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦ P t.1 t.2
  have hway1 : T.card = 2 * ∑ v : V, rootedTriangleCount C .RRB v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ ↦ mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [card_filter_prod_fst Finset.univ (Finset.univ ×ˢ Finset.univ) P (mem_univ v)]
    let E_v := Finset.univ.filter fun e : Sym2 V ↦ hasRootedTriangleType C .RRB v e
    let P_v := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ P v p
    have hpfib : P_v.card = ∑ e ∈ E_v, (P_v.filter fun p ↦ s(p.1, p.2) = e).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2)) fun p hp ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      simpa only [E_v, hasRootedTriangleType, mem_univ, true_and, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq] using hp.2
    have heach : ∀ e ∈ E_v, (P_v.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he; rw [Finset.mem_filter] at he; simp only [hasRootedTriangleType] at he
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        have hab : a ≠ b := (C.labelGraph 0).ne_of_adj he.2.1
        have hset : (P_v.filter fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [P_v, P, mem_filter, mem_product, mem_univ, true_and, Sym2.eq_iff, mem_insert,
            mem_singleton, Prod.mk.injEq]
          exact ⟨fun h ↦ h.2, by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨he.2.1, he.2.2.1, he.2.2.2⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨Sym2.eq_swap ▸ he.2.1, he.2.2.2, he.2.2.1⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hset, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
    rw [hpfib, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hway2 : T.card = ∑ u : V, rootedTriangleCount C .BRR u := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V ↦ t.2.1) (t := Finset.univ)
      (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [rootedTriangleCount]
    refine Finset.card_bij (fun t _ ↦ s(t.1, t.2.2)) ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter] at ht ⊢; rcases ht with ⟨htT, ht_u⟩
      rw [Finset.mem_filter] at htT
      simp only [hasRootedTriangleType, mem_univ, true_and, Sym2.mem_iff, exists_eq_or_imp]
      exact ⟨htT.2.2.2, Or.inr ⟨t.2.2, rfl, ht_u ▸ htT.2.1⟩, Or.inl (ht_u ▸ htT.2.2.1).symm⟩
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_filter] at ht₁ ht₂
      rcases ht₁ with ⟨ht₁T, ht₁_u⟩; rcases ht₂ with ⟨ht₂T, ht₂_u⟩
      rw [Finset.mem_filter] at ht₁T ht₂T
      rcases ht₁T.2 with ⟨h0₁, _, _⟩; rcases ht₂T.2 with ⟨_, h1₂, _⟩
      have hu12 : t₁.2.1 = t₂.2.1 := ht₁_u.trans ht₂_u.symm
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (Prod.ext hu12 h2)
      · rw [← hu12, ← h2] at h1₂; exact absurd ⟨h0₁, h1₂.symm⟩ (not_adj_labelGraph_zero_and_one C)
    · intro e he; rw [Finset.mem_filter] at he; simp only [hasRootedTriangleType] at he
      induction e using Sym2.inductionOn with
      | hf x y =>
        simp only [Sym2.mem_iff] at he
        rcases he with ⟨_, he1, ⟨z₁, hz1_eq, hz1⟩, ⟨z₂, hz2_eq, hz2⟩⟩
        rcases hz1_eq with hz1_eq | hz1_eq <;> rcases hz2_eq with hz2_eq | hz2_eq <;>
          subst z₁ <;> subst z₂
        · exact absurd ⟨hz1, hz2⟩ (not_adj_labelGraph_zero_and_one C)
        · exact ⟨(y, u, x), by simpa [T, P] using ⟨hz1, hz2.symm, he1.symm⟩, Sym2.eq_swap⟩
        · exact ⟨(x, u, y), by simpa [T, P] using ⟨hz1, hz2.symm, he1⟩, rfl⟩
        · exact absurd ⟨hz1, hz2⟩ (not_adj_labelGraph_zero_and_one C)
  exact hway1.symm.trans hway2

/-- Rooted triangle double-counting identities: `2 ∑_v T_RRB(v) = ∑_v T_BRR(v)` and
`2 ∑_v T_BBR(v) = ∑_v T_BRB(v)`. -/
theorem sum_rootedTriangleCount_RRB_and_BBR [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) :
    (2 * ∑ v : V, rootedTriangleCount C .RRB v = ∑ v : V, rootedTriangleCount C .BRR v) ∧
      (2 * ∑ v : V, rootedTriangleCount C .BBR v = ∑ v : V, rootedTriangleCount C .BRB v) := by
  refine ⟨two_mul_sum_rootedTriangleCount_RRB C, ?_⟩
  let C' : G.EdgeLabeling (Fin 2) := C.compRight (fun c : Fin 2 ↦ 1 - c)
  have hlg0 : C'.labelGraph 0 = C.labelGraph 1 := by
    ext u v; simp only [C', EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply]
    refine ⟨fun ⟨h, hc⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hc⟩ ↦ ⟨h, by simp [hc]⟩⟩
    revert hc; generalize C ⟨s(u, v), h⟩ = c; intro hc; fin_cases c <;> simp_all
  have hlg1 : C'.labelGraph 1 = C.labelGraph 0 := by
    ext u v; simp only [C', EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply]
    refine ⟨fun ⟨h, hc⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hc⟩ ↦ ⟨h, by simp [hc]⟩⟩
    revert hc; generalize C ⟨s(u, v), h⟩ = c; intro hc; fin_cases c <;> simp_all
  have hrrb : ∀ v : V, rootedTriangleCount C' .RRB v = rootedTriangleCount C .BBR v := fun _ ↦
    card_filter_univ_congr _ _ fun _ ↦ by
      rw [hasRootedTriangleType.eq_def, hasRootedTriangleType.eq_def, hlg0, hlg1]
  have hbrr : ∀ v : V, rootedTriangleCount C' .BRR v = rootedTriangleCount C .BRB v := fun _ ↦
    card_filter_univ_congr _ _ fun _ ↦ by
      rw [hasRootedTriangleType.eq_def, hasRootedTriangleType.eq_def, hlg0, hlg1]
      exact and_congr_right fun _ ↦ and_comm
  simpa only [hrrb, hbrr] using two_mul_sum_rootedTriangleCount_RRB C'

end RootedTriangles

section NecessityAndClassification

/-- If `(b, r)` is a `2`-colour flip sequence, then `r < Nat.choose (b + 1) 2`. -/
theorem lt_choose_succ_two_of_isFlipSequence {b r : ℕ} (h : IsFlipSequence ![b, r]) :
    r < Nat.choose (b + 1) 2 := by
  rcases h with ⟨n, G, C, _, hne, hmono, _, hdeg, hclosed⟩
  have hn : 0 < n := by simpa using Fintype.card_pos_iff.mpr hne
  have hbr : b < r := by simpa using hmono (show (0 : Fin 2) < 1 by decide)
  have hstep : ∀ v : Fin n,
      (colorOpenNeighEdges C 1 v : ℤ) + (r - b) < (colorOpenNeighEdges C 0 v : ℤ) := by
    intro v; have hlt := hclosed v (show (0 : Fin 2) < 1 by decide)
    rw [colorClosedNeighEdges_eq_open_add_colorDeg, colorClosedNeighEdges_eq_open_add_colorDeg,
      hdeg v 0, hdeg v 1] at hlt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlt; omega
  have hsum_lt :
      ∑ v : Fin n, ((colorOpenNeighEdges C 1 v : ℤ) + (r - b)) <
        ∑ v : Fin n, (colorOpenNeighEdges C 0 v : ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hstep v
  obtain ⟨hrrb_brr, hbbr_brb⟩ := sum_rootedTriangleCount_RRB_and_BBR C
  have hrel1 : (2 : ℤ) * ∑ v : Fin n, (rootedTriangleCount C .RRB v : ℤ) =
      ∑ v : Fin n, (rootedTriangleCount C .BRR v : ℤ) := by exact_mod_cast hrrb_brr
  have hrel2 : (2 : ℤ) * ∑ v : Fin n, (rootedTriangleCount C .BBR v : ℤ) =
      ∑ v : Fin n, (rootedTriangleCount C .BRB v : ℤ) := by exact_mod_cast hbbr_brb
  have hdiff_le :
      ∑ v : Fin n, (colorOpenNeighEdges C 0 v : ℤ) -
        ∑ v : Fin n, (colorOpenNeighEdges C 1 v : ℤ) ≤
      ∑ v : Fin n, ((rootedTriangleCount C .BBB v : ℤ) + rootedTriangleCount C .BBR v) := by
    simp only [colorOpenNeighEdges_zero_eq_sum_rootedTriangleCount,
      colorOpenNeighEdges_one_eq_sum_rootedTriangleCount, Nat.cast_add, Finset.sum_add_distrib]
    rw [← hrel1, ← hrel2]
    have hnonneg_rrb : (0 : ℤ) ≤ ∑ v : Fin n, (rootedTriangleCount C .RRB v : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnonneg_rrr : (0 : ℤ) ≤ ∑ v : Fin n, (rootedTriangleCount C .RRR v : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hchoose_sum :
      ∑ v : Fin n, ((rootedTriangleCount C .BBB v : ℤ) + rootedTriangleCount C .BBR v) ≤
        (n : ℤ) * (Nat.choose b 2 : ℤ) := by
    calc ∑ v : Fin n, ((rootedTriangleCount C .BBB v : ℤ) + rootedTriangleCount C .BBR v)
        ≤ ∑ _v : Fin n, (Nat.choose b 2 : ℤ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hle := rootedTriangleCount_BBB_add_BBR_le_choose C v
            rw [hdeg v 0] at hle; simp only [Matrix.cons_val_zero] at hle; exact_mod_cast hle
      _ = (n : ℤ) * (Nat.choose b 2 : ℤ) := by simp
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_lt
  have hmul : (n : ℤ) * ((r : ℤ) - b) < (n : ℤ) * (Nat.choose b 2 : ℤ) := by linarith
  have hrb_lt : (r : ℤ) - b < (Nat.choose b 2 : ℤ) :=
    lt_of_mul_lt_mul_left hmul (Nat.cast_nonneg n)
  have hch : Nat.choose (b + 1) 2 = Nat.choose b 2 + b := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  omega

/-- Every `2`-colour flip sequence `(b, r)` satisfies `3 ≤ b < r ≤ Nat.choose (b + 1) 2 - 1`. -/
theorem bounds_of_isFlipSequence {b r : ℕ} (h : IsFlipSequence ![b, r]) :
    3 ≤ b ∧ b < r ∧ r ≤ Nat.choose (b + 1) 2 - 1 := by
  have hlt := lt_choose_succ_two_of_isFlipSequence h
  rcases h with ⟨_, _, _, _, _, hmono, _, _, _⟩
  have hbr : b < r := by simpa using hmono (show (0 : Fin 2) < 1 by decide)
  have hb3 : 3 ≤ b := by by_contra hb; interval_cases b <;> simp at hlt <;> omega
  exact ⟨hb3, hbr, by omega⟩

/-- No `(b, r)` with `b < 3` is a flip sequence. -/
theorem not_isFlipSequence_of_lt_three {b r : ℕ} (hb : b < 3) : ¬ IsFlipSequence ![b, r] :=
  fun h ↦ absurd (bounds_of_isFlipSequence h).1 (by omega)

/-- Sharpness of the lower bound: `(2, r)` is never a flip sequence. -/
theorem not_isFlipSequence_two (r : ℕ) : ¬ IsFlipSequence ![2, r] :=
  not_isFlipSequence_of_lt_three (by decide)

/-- Sharpness of the upper bound: `(b, Nat.choose (b + 1) 2)` is never a flip sequence. -/
theorem not_isFlipSequence_choose_succ_two (b : ℕ) : ¬ IsFlipSequence ![b, Nat.choose (b + 1) 2] :=
  fun h ↦ absurd (lt_choose_succ_two_of_isFlipSequence h) (lt_irrefl _)

/-- Upper bound `h(b, r) ≤ 2 * (r + x) * (b + 1 - x)` for every `x ≤ b` satisfying
`r < x + choose (b + 1 - x) 2`. -/
theorem minFlipOrder_le_two_mul_of_choose_gt {b r x : ℕ} (hb : 3 ≤ b) (hbr : b < r) (hx : x ≤ b)
    (hgt : r < x + Nat.choose (b + 1 - x) 2) :
    minFlipOrder b r ≤ 2 * (r + x) * (b + 1 - x) := by
  have hG := isSeqFlipGraph_twoColorProduct hb hbr hx hgt
  let e : ((Bool × Fin (r + x)) × Fin (b + 1 - x)) ≃ Fin (2 * (r + x) * (b + 1 - x)) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_prod]))
  exact Nat.sInf_le ⟨(twoColorProductGraph b r x).map e.toEmbedding, hG.of_iso (Iso.map e _)⟩

/-- Infimum form of the upper bound on `h(b, r)`. -/
theorem minFlipOrder_le_sInf_two_mul {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ Nat.choose (b + 1) 2 - 1) :
    minFlipOrder b r ≤
      sInf {m : ℕ | ∃ x : ℕ, x ≤ b ∧ r < x + Nat.choose (b + 1 - x) 2 ∧
        m = 2 * (r + x) * (b + 1 - x)} := by
  refine le_csInf ⟨2 * r * (b + 1), 0, Nat.zero_le b,
    by simp only [Nat.sub_zero, Nat.zero_add]; omega, by simp⟩ ?_
  rintro m ⟨x, hx, hgt, rfl⟩; exact minFlipOrder_le_two_mul_of_choose_gt hb hbr hx hgt

/-- Complete classification of `2`-colour flip sequences: `(b, r)` is a flip sequence if and
only if `3 ≤ b < r ≤ Nat.choose (b + 1) 2 - 1`. -/
theorem isFlipSequence_two_color_iff {b r : ℕ} :
    IsFlipSequence ![b, r] ↔ 3 ≤ b ∧ b < r ∧ r ≤ Nat.choose (b + 1) 2 - 1 := by
  refine ⟨bounds_of_isFlipSequence, ?_⟩
  rintro ⟨hb, hbr, hr⟩
  have hgt : r < 0 + Nat.choose (b + 1 - 0) 2 := by simp only [Nat.sub_zero, Nat.zero_add]; omega
  exact (isSeqFlipGraph_twoColorProduct hb hbr (Nat.zero_le b) hgt).isFlipSequence

end NecessityAndClassification

section OptimalBound

/-- Optimal integer parameter `x₀ = ⌈b - (1 + √(1 + 8(r - b))) / 2⌉ - 1` minimizing
`2 * (r + x) * (b + 1 - x)` subject to `0 ≤ x ≤ b` and `x + choose (b + 1 - x) 2 > r`. -/
noncomputable def optimalFactorParam (b r : ℕ) : ℕ :=
  (⌈(b : ℝ) - (1 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2⌉ - 1).toNat

private lemma sqrt_disc_bounds {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ Nat.choose (b + 1) 2 - 1) :
    let s := Real.sqrt (1 + 8 * ((r : ℝ) - b))
    3 ≤ s ∧ s < 2 * (b : ℝ) - 1 ∧ s ^ 2 = 1 + 8 * ((r : ℝ) - b) := by
  intro s
  have hD_ge : (9 : ℝ) ≤ 1 + 8 * ((r : ℝ) - b) := by
    have : (b + 1 : ℝ) ≤ r := by exact_mod_cast hbr
    linarith
  have hsq : s ^ 2 = 1 + 8 * ((r : ℝ) - b) := Real.sq_sqrt (by linarith)
  have hs3 : (3 : ℝ) ≤ s := by nlinarith [Real.sqrt_nonneg (1 + 8 * ((r : ℝ) - b))]
  have hch_le : 2 * r + 2 ≤ (b + 1) * b := by
    have hch : Nat.choose (b + 1) 2 = (b + 1) * b / 2 := Nat.choose_two_right (b + 1)
    omega
  have hD_lt : 1 + 8 * ((r : ℝ) - b) < (2 * (b : ℝ) - 1) ^ 2 := by
    have hch_r : 2 * (r : ℝ) + 2 ≤ ((b : ℝ) + 1) * b := by exact_mod_cast hch_le
    nlinarith
  have hs_lt : s < 2 * (b : ℝ) - 1 := by
    have hb5 : (0 : ℝ) < 2 * (b : ℝ) - 1 := by
      have : (3 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    nlinarith [Real.sqrt_nonneg (1 + 8 * ((r : ℝ) - b))]
  exact ⟨hs3, hs_lt, hsq⟩

private lemma choose_gt_iff_lt_root {b r x : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ Nat.choose (b + 1) 2 - 1) (hx : x ≤ b) :
    r < x + Nat.choose (b + 1 - x) 2 ↔
      (x : ℝ) < (b : ℝ) - (1 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2 := by
  obtain ⟨_, _, hsq⟩ := sqrt_disc_bounds hb hbr hr
  set s := Real.sqrt (1 + 8 * ((r : ℝ) - b))
  have hch : 2 * Nat.choose (b + 1 - x) 2 = (b + 1 - x) * (b - x) := by
    rw [Nat.choose_two_right, show b - x = b + 1 - x - 1 by omega]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (b + 1 - x))
  have hnat_iff : r < x + Nat.choose (b + 1 - x) 2 ↔
      (0 : ℝ) < ((b : ℝ) + 1 - x) * ((b : ℝ) - x) - 2 * ((r : ℝ) - x) := by
    have h1 : r < x + Nat.choose (b + 1 - x) 2 ↔ 2 * r < 2 * x + (b + 1 - x) * (b - x) := by omega
    have hlt_r : ((2 * r : ℕ) : ℝ) < ((2 * x + (b + 1 - x) * (b - x) : ℕ) : ℝ) ↔
        2 * r < 2 * x + (b + 1 - x) * (b - x) := Nat.cast_lt
    rw [h1, ← hlt_r]
    have hx_le1 : x ≤ b + 1 := by omega
    push_cast [hx, hx_le1]; constructor <;> intro h <;> linarith
  rw [hnat_iff]
  have hfactor : 4 * (((b : ℝ) + 1 - x) * ((b : ℝ) - x) - 2 * ((r : ℝ) - x)) =
      (2 * (b : ℝ) - 1 - 2 * x - s) * (2 * (b : ℝ) - 1 - 2 * x + s) := by linear_combination hsq
  have hpos2 : (0 : ℝ) < 2 * (b : ℝ) - 1 - 2 * x + s := by
    have hx_r : (x : ℝ) ≤ b := by exact_mod_cast hx
    linarith
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · have hfac1 : (0 : ℝ) < 2 * (b : ℝ) - 1 - 2 * x - s :=
      pos_of_mul_pos_left (by linarith) hpos2.le
    linarith
  · have hprod := mul_pos (show (0 : ℝ) < 2 * (b : ℝ) - 1 - 2 * x - s by linarith) hpos2
    linarith

/-- `x₀ = optimalFactorParam b r` is feasible and attains the minimum of `2 * (r + x) * (b + 1 - x)`
over all `0 ≤ x ≤ b` with `x + choose (b + 1 - x) 2 > r`. -/
theorem optimalFactorParam_spec {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ Nat.choose (b + 1) 2 - 1) :
    optimalFactorParam b r ≤ b ∧
      r < optimalFactorParam b r + Nat.choose (b + 1 - optimalFactorParam b r) 2 ∧
      sInf {m : ℕ | ∃ x : ℕ, x ≤ b ∧ r < x + Nat.choose (b + 1 - x) 2 ∧
        m = 2 * (r + x) * (b + 1 - x)} =
        2 * (r + optimalFactorParam b r) * (b + 1 - optimalFactorParam b r) := by
  obtain ⟨_, hs_lt, _⟩ := sqrt_disc_bounds hb hbr hr
  set y : ℝ := (b : ℝ) - (1 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_lt_b : y < b := by dsimp [y]; linarith
  have hceil_ge : (1 : ℤ) ≤ ⌈y⌉ := Int.one_le_ceil_iff.mpr hy_pos
  have hx0_cast : (optimalFactorParam b r : ℤ) = ⌈y⌉ - 1 := by
    simp only [optimalFactorParam, y, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ⌈y⌉ - 1)]
  have hx0_lt_y : (optimalFactorParam b r : ℝ) < y := Int.lt_ceil.mp (by omega)
  have hx0_le_b : optimalFactorParam b r ≤ b := by
    have : (optimalFactorParam b r : ℝ) < b := lt_trans hx0_lt_y hy_lt_b
    exact_mod_cast this.le
  have hx0_feas : r < optimalFactorParam b r + Nat.choose (b + 1 - optimalFactorParam b r) 2 :=
    (choose_gt_iff_lt_root hb hbr hr hx0_le_b).mpr hx0_lt_y
  have hmin : ∀ x : ℕ, x ≤ b → r < x + Nat.choose (b + 1 - x) 2 →
      2 * (r + optimalFactorParam b r) * (b + 1 - optimalFactorParam b r) ≤
        2 * (r + x) * (b + 1 - x) := by
    intro x hx hgt
    have hx_lt_ceil : (x : ℤ) < ⌈y⌉ := Int.lt_ceil.mpr ((choose_gt_iff_lt_root hb hbr hr hx).mp hgt)
    have hx_le_x0 : x ≤ optimalFactorParam b r := by omega
    set x₀ := optimalFactorParam b r
    have hid : (r + x : ℤ) * (b + 1 - x) - (r + x₀) * (b + 1 - x₀) =
        (x₀ - x) * (r - b - 1 + x + x₀) := by ring
    have hnonneg : (0 : ℤ) ≤ (x₀ - x) * (r - b - 1 + x + x₀) := mul_nonneg (by omega) (by omega)
    have hle_n : (r + x₀) * (b + 1 - x₀) ≤ (r + x) * (b + 1 - x) := by
      zify [show x ≤ b + 1 by omega, show x₀ ≤ b + 1 by omega]; linarith
    calc 2 * (r + x₀) * (b + 1 - x₀) = 2 * ((r + x₀) * (b + 1 - x₀)) := by ring
      _ ≤ 2 * ((r + x) * (b + 1 - x)) := Nat.mul_le_mul_left 2 hle_n
      _ = 2 * (r + x) * (b + 1 - x) := by ring
  refine ⟨hx0_le_b, hx0_feas, le_antisymm
    (Nat.sInf_le ⟨optimalFactorParam b r, hx0_le_b, hx0_feas, rfl⟩)
    (le_csInf ⟨2 * (r + optimalFactorParam b r) * (b + 1 - optimalFactorParam b r),
      optimalFactorParam b r, hx0_le_b, hx0_feas, rfl⟩ ?_)⟩
  rintro m ⟨x, hx, hgt, rfl⟩; exact hmin x hx hgt

/-- Closed-form floor upper bound on `h(b, r)`:
`h(b, r) ≤ 2 * (r + b + 1 - ⌊(5 + √(1 + 8(r - b))) / 2⌋) * ⌊(5 + √(1 + 8(r - b))) / 2⌋`. -/
theorem minFlipOrder_le_floor_bound {b r : ℕ} (hb : 3 ≤ b) (hbr : b < r)
    (hr : r ≤ Nat.choose (b + 1) 2 - 1) :
    let k := Nat.floor ((5 + Real.sqrt (1 + 8 * ((r : ℝ) - b))) / 2)
    k ≤ b + 1 ∧ minFlipOrder b r ≤ 2 * (r + b + 1 - k) * k := by
  intro k; obtain ⟨hx0_le, hx0_gt, _⟩ := optimalFactorParam_spec hb hbr hr
  obtain ⟨_, hs_lt, _⟩ := sqrt_disc_bounds hb hbr hr
  set s := Real.sqrt (1 + 8 * ((r : ℝ) - b))
  have hk_pos : (0 : ℝ) ≤ (5 + s) / 2 := by linarith
  have hk_le_b1 : k ≤ b + 1 := by
    have hlt_b2 : k < b + 2 := by rw [Nat.floor_lt hk_pos]; push_cast; linarith
    omega
  have hx0_eq : optimalFactorParam b r = b + 1 - k := by
    have hk_int : (k : ℤ) = ⌊(5 + s) / 2⌋ := (Int.floor_eq_iff.mpr
      ⟨Nat.floor_le hk_pos, by exact_mod_cast Nat.lt_floor_add_one ((5 + s) / 2)⟩).symm
    have hshift : ⌊(5 + s) / 2⌋ = ⌊(1 + s) / 2⌋ + 2 := by
      have : (5 + s) / 2 = (1 + s) / 2 + (2 : ℤ) := by norm_num; ring
      rw [this, Int.floor_add_intCast]
    have hceil : ⌈(b : ℝ) - (1 + s) / 2⌉ = (b : ℤ) - ⌊(1 + s) / 2⌋ := by
      have hrew : (b : ℝ) - (1 + s) / 2 = -((1 + s) / 2) + ((b : ℤ) : ℝ) := by push_cast; ring
      rw [hrew, Int.ceil_add_intCast, Int.ceil_neg]; ring
    have hx0_nonneg : (0 : ℤ) ≤ ⌈(b : ℝ) - (1 + s) / 2⌉ - 1 := by omega
    have h0 : optimalFactorParam b r = (⌈(b : ℝ) - (1 + s) / 2⌉ - 1).toNat := rfl
    have hx0_z : (optimalFactorParam b r : ℤ) = (b : ℤ) + 1 - k := by
      rw [h0, Int.toNat_of_nonneg hx0_nonneg, hceil, hk_int, hshift]; ring
    omega
  have hub := minFlipOrder_le_two_mul_of_choose_gt hb hbr hx0_le hx0_gt
  rw [hx0_eq, show r + (b + 1 - k) = r + b + 1 - k by omega,
    show b + 1 - (b + 1 - k) = k by omega] at hub
  exact ⟨hk_le_b1, hub⟩

/-- For `r ≥ 4` and `b = r - 1`, `h(r - 1, r) ≤ 16 * r - 32`. -/
theorem minFlipOrder_pred_le {r : ℕ} (hr : 4 ≤ r) :
    minFlipOrder (r - 1) r ≤ 16 * r - 32 := by
  have hx : r - 4 ≤ r - 1 := by omega
  have hsub : r - 1 + 1 - (r - 4) = 4 := by omega
  have hgt : r < (r - 4) + Nat.choose (r - 1 + 1 - (r - 4)) 2 := by
    rw [hsub]; have : Nat.choose 4 2 = 6 := by decide
    omega
  have hub :=
    minFlipOrder_le_two_mul_of_choose_gt (by omega : 3 ≤ r - 1) (by omega : r - 1 < r) hx hgt
  rw [hsub] at hub; omega

end OptimalBound

section WeakFlipNonexistence

variable {V : Type*}

private lemma adj_one_of_blue_open_edge [Finite V] {G : SimpleGraph V}
    {C : G.EdgeLabeling (Fin 2)} (hd0 : ∀ z : V, colorDeg C 0 z = 1)
    {v a b : V} (hab : (C.labelGraph 0).Adj a b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    (C.labelGraph 1).Adj v a := by
  have := Fintype.ofFinite V
  classical
  rcases adj_labelGraph_zero_or_one C hva with ha0 | ha1
  · have hdega : ((C.labelGraph 0).neighborFinset a).card = 1 := by
      rw [card_neighborFinset_eq_degree, ← colorDeg_eq_degree, hd0 a]
    have hsub : ({v, b} : Finset V) ⊆ (C.labelGraph 0).neighborFinset a := by
      intro z hz; rw [mem_neighborFinset]; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha0.symm
      · exact hab
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair (G.ne_of_adj hvb), hdega] at hcard2; omega
  · exact ha1

private lemma two_mul_colorOpenNeighEdges_zero_le_of_weak_one [Fintype V] {G : SimpleGraph V}
    {C : G.EdgeLabeling (Fin 2)} {r : ℕ}
    (hd0 : ∀ v : V, colorDeg C 0 v = 1) (hd1 : ∀ v : V, colorDeg C 1 v = r) (v : V) :
    2 * colorOpenNeighEdges C 0 v ≤ r := by
  classical
  let E0 := (C.labelGraph 0).edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w
  let N1 := (C.labelGraph 1).neighborFinset v
  let Inc := (N1 ×ˢ E0).filter fun p : V × Sym2 V ↦ p.1 ∈ p.2
  have hcard1 : Inc.card = 2 * colorOpenNeighEdges C 0 v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := E0) (fun p hp ↦ by
      simp only [Inc, Finset.mem_coe, mem_filter, mem_product] at hp; exact hp.1.2)]
    have heach : ∀ e ∈ E0, (Inc.filter fun p ↦ p.2 = e).card = 2 := by
      intro e he; rw [card_filter_prod_snd N1 E0 (fun u e' ↦ u ∈ e') he]
      simp only [E0, mem_filter, mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        have hab : a ≠ b := (C.labelGraph 0).ne_of_adj he.1
        have ha1 : a ∈ N1 := by
          rw [mem_neighborFinset]; exact adj_one_of_blue_open_edge hd0 he.1 he.2.1 he.2.2
        have hb1 : b ∈ N1 := by
          rw [mem_neighborFinset]; exact adj_one_of_blue_open_edge hd0 he.1.symm he.2.2 he.2.1
        have hset : (N1.filter fun u ↦ u ∈ s(a, b)) = {a, b} := by
          ext u; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hset, Finset.card_pair hab]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    convert (colorOpenNeighEdges_eq_card_filter C 0 v).symm
  have hcard2 : Inc.card ≤ r := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := N1) (fun p hp ↦ by
      simp only [Inc, Finset.mem_coe, mem_filter, mem_product] at hp; exact hp.1.1)]
    have heach : ∀ u ∈ N1, (Inc.filter fun p ↦ p.1 = u).card ≤ 1 := by
      intro u hu; rw [card_filter_prod_fst N1 E0 (fun u' e ↦ u' ∈ e) hu, Finset.card_le_one]
      intro e₁ he₁ e₂ he₂; simp only [E0, mem_filter, mem_edgeFinset] at he₁ he₂
      have hdegu : ((C.labelGraph 0).neighborFinset u).card = 1 := by
        rw [card_neighborFinset_eq_degree, ← colorDeg_eq_degree, hd0 u]
      have hw1 : Sym2.Mem.other he₁.2 ∈ (C.labelGraph 0).neighborFinset u := by
        rw [mem_neighborFinset]; have hadj := he₁.1.1
        rwa [← Sym2.other_spec he₁.2, mem_edgeSet] at hadj
      have hw2 : Sym2.Mem.other he₂.2 ∈ (C.labelGraph 0).neighborFinset u := by
        rw [mem_neighborFinset]; have hadj := he₂.1.1
        rwa [← Sym2.other_spec he₂.2, mem_edgeSet] at hadj
      have hother : Sym2.Mem.other he₁.2 = Sym2.Mem.other he₂.2 :=
        Finset.card_le_one.mp (le_of_eq hdegu) _ hw1 _ hw2
      rw [← Sym2.other_spec he₁.2, ← Sym2.other_spec he₂.2, hother]
    have hN1_card : N1.card = r := by dsimp [N1]; rw [← colorDeg_eq_degree]; exact hd1 v
    calc ∑ u ∈ N1, (Inc.filter fun p ↦ p.1 = u).card ≤ ∑ _u ∈ N1, 1 := Finset.sum_le_sum heach
      _ = r := by simp [hN1_card]
  omega

/-- For `r > 1`, there is no `(1, r)`-weak-flip graph. -/
theorem not_isWeakFlipGraph_one [Fintype V] {r : ℕ} (hr : 1 < r) (G : SimpleGraph V) :
    ¬ IsWeakFlipGraph 1 r G := by
  classical
  rintro ⟨C, ⟨v⟩, _, _, hd0, hd1, hclosed⟩
  have hle_half : ∀ z : V, colorClosedNeighEdges C 0 z ≤ r / 2 + 1 := fun z ↦ by
    rw [colorClosedNeighEdges_eq_open_add_colorDeg, hd0 z]
    have h2 := two_mul_colorOpenNeighEdges_zero_le_of_weak_one hd0 hd1 z; omega
  have hge_r : ∀ z : V, r ≤ colorClosedNeighEdges C 1 z := fun z ↦ by
    rw [colorClosedNeighEdges_eq_open_add_colorDeg, hd1 z]; omega
  have hr2 : r = 2 := by have h1 := hge_r v; have h2 := hclosed v; have h3 := hle_half v; omega
  subst hr2
  have hopen0_v : colorOpenNeighEdges C 0 v = 1 := by
    have h1 := hge_r v; have h2 := hclosed v; have h3 := hle_half v
    rw [colorClosedNeighEdges_eq_open_add_colorDeg C 0 v, hd0 v] at h2 h3; omega
  have hN1_card : ((C.labelGraph 1).neighborFinset v).card = 2 := by
    rw [card_neighborFinset_eq_degree, ← colorDeg_eq_degree, hd1 v]
  obtain ⟨u, w, _, hN1_eq⟩ := Finset.card_eq_two.mp hN1_card
  have hvu : (C.labelGraph 1).Adj v u := by rw [← mem_neighborFinset, hN1_eq]; simp
  have hvw : (C.labelGraph 1).Adj v w := by rw [← mem_neighborFinset, hN1_eq]; simp
  have hopen0_eq :
      ((C.labelGraph 0).edgeFinset.filter fun e ↦ ∀ z ∈ e, G.Adj v z).card =
        colorOpenNeighEdges C 0 v := by
    convert (colorOpenNeighEdges_eq_card_filter C 0 v).symm
  obtain ⟨e₀, he₀⟩ :
      ((C.labelGraph 0).edgeFinset.filter fun e ↦ ∀ z ∈ e, G.Adj v z).Nonempty := by
    rw [← Finset.card_pos, hopen0_eq]; omega
  simp only [mem_filter, mem_edgeFinset] at he₀
  have huw0 : (C.labelGraph 0).Adj u w := by
    induction e₀ using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he₀
      have hab : a ≠ b := (C.labelGraph 0).ne_of_adj he₀.1
      have ha_mem : a ∈ ({u, w} : Finset V) := by
        rw [← hN1_eq, mem_neighborFinset]; exact adj_one_of_blue_open_edge hd0 he₀.1 he₀.2.1 he₀.2.2
      have hb_mem : b ∈ ({u, w} : Finset V) := by
        rw [← hN1_eq, mem_neighborFinset]
        exact adj_one_of_blue_open_edge hd0 he₀.1.symm he₀.2.2 he₀.2.1
      simp only [mem_insert, mem_singleton] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl <;> first
        | exact absurd rfl hab | exact he₀.1 | exact he₀.1.symm
  have hN1_u_card : ((C.labelGraph 1).neighborFinset u).card = 2 := by
    rw [card_neighborFinset_eq_degree, ← colorDeg_eq_degree, hd1 u]
  obtain ⟨z₁, z₂, hz12, hN1_u_eq⟩ := Finset.card_eq_two.mp hN1_u_card
  have hv_mem_u : v ∈ ({z₁, z₂} : Finset V) := by
    rw [← hN1_u_eq, mem_neighborFinset]; exact hvu.symm
  obtain ⟨y, hyv, huy⟩ : ∃ y : V, y ≠ v ∧ (C.labelGraph 1).Adj u y := by
    simp only [mem_insert, mem_singleton] at hv_mem_u
    rcases hv_mem_u with rfl | rfl
    · exact ⟨z₂, hz12.symm, by rw [← mem_neighborFinset, hN1_u_eq]; simp⟩
    · exact ⟨z₁, hz12, by rw [← mem_neighborFinset, hN1_u_eq]; simp⟩
  have hyw : y ≠ w := by rintro rfl; exact not_adj_labelGraph_zero_and_one C ⟨huw0, huy⟩
  have hsub_u :
      ({s(u, v), s(u, y), s(v, w)} : Finset (Sym2 V)) ⊆
        (C.labelGraph 1).edgeFinset.filter fun e ↦ ∀ z ∈ e, z = u ∨ G.Adj u z := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hvu.symm, Or.inl trivial, Or.inr (C.labelGraph_le hvu.symm)⟩
    · simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨huy, Or.inl trivial, Or.inr (C.labelGraph_le huy)⟩
    · simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hvw, Or.inr (C.labelGraph_le hvu.symm), Or.inr (C.labelGraph_le huw0)⟩
  have hcard3 : ({s(u, v), s(u, y), s(v, w)} : Finset (Sym2 V)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact (C.labelGraph 1).ne_of_adj hvu h1.symm
      · exact (C.labelGraph 0).ne_of_adj huw0 h1
    · simp only [mem_insert, mem_singleton, Sym2.eq_iff]
      rintro ((⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
      · exact hyv h2.symm
      · exact (C.labelGraph 1).ne_of_adj huy h1
      · exact (C.labelGraph 1).ne_of_adj hvu h1.symm
      · exact (C.labelGraph 0).ne_of_adj huw0 h1
  have hclosed1_eq :
      ((C.labelGraph 1).edgeFinset.filter fun e ↦ ∀ z ∈ e, z = u ∨ G.Adj u z).card =
        colorClosedNeighEdges C 1 u := by
    convert (colorClosedNeighEdges_eq_card_filter C 1 u).symm
  have hclosed1_u : 3 ≤ colorClosedNeighEdges C 1 u := by
    rw [← hclosed1_eq, ← hcard3]; exact Finset.card_le_card hsub_u
  have h1 := hclosed u; have h2 := hle_half u; omega

end WeakFlipNonexistence

end Papers.arxiv_2312_08777
