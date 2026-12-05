module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_01964.BridgeFamilies
public import Papers.arxiv_2303_01964.PendantExtremal
public import Papers.arxiv_2303_01964.SingleBranch

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bridge-Count Extremal Maximization for Connected Induced Subgraph Counts

This module establishes the extremal maximization of $\eta(G)$ over graphs of fixed order $n$ and
prescribed bridge count $b$ (`arXiv:2303.01964v1`):
1. **Pendantization step ($M = K_2$)**:
   `exists_connected_bridgeCount_eq_and_lt_of_not_isPendantEdge` shifts across a non-pendant bridge
   via `twoPointAttachmentGraph`, preserving connectedness and `bridgeCount` while strictly
   increasing `connectedInducedSubgraphCount`.
2. **Main regime ($b < n - 2$) and trees ($b = n - 1$)**: proves unique maximization by
   `cliqueStarGraph n b` among connected graphs and unconditionally among all graphs of order $n$.
3. **Boundary regime ($b = n - 2$, $n \ge 3$)**: proves `bridgeCount_le_sub_one` and
   `bridgeCount_le_sub_two_of_not_connected`, unique within-class maximization by
   `starDisjointSingleton n` ($S_{n - 1} \sqcup K_1$), and unconditional $\eta(G) < \eta(J_{n,n-2})$
   against `subdividedStarGraph n`.
4. **Order-$5$ witnesses**: `cycleFourLeafFive` ($n = 5, b = 1$) and `pathThreeDisjointEdgeFive`
   ($n = 5, b = 3$) on `Fin 5`.

## Source correspondence

- `arXiv:2303.01964v1`: Section 2, lines 306–319 (`\begin{thm}`, lines 310–313, and its proof via
  the $M = K_2$ specialization of Lemma 1 and pendant-vertex maximization).

## Formalization Notes

- `arXiv:2303.01964v1`, Section 2, lines 306–319 (case $b = n - 2$ for $n \ge 3$): the subdivided
  star $J_{n, n - 2}$ (`subdividedStarGraph n`) is a tree of order $n$ and has $n - 1$ bridges
  (`bridgeCount_subdividedStarGraph`), whereas no connected graph of order $n \ge 3$ has $n - 2$
  bridges (`bridgeCount_ne_sub_two_of_connected`). Every graph $G$ of order $n \ge 3$ with $n - 2$
  bridges satisfies $G \not\simeq J_{n, n - 2}$ and $\eta(G) < \eta(J_{n, n - 2})$ unconditionally,
  while within the class of order-$n$ graphs having $n - 2$ bridges the unique maximizer of $\eta$
  up to isomorphism is $S_{n - 1} \sqcup K_1$ (`starDisjointSingleton n`).
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Bridge-preserving pendantization step ($M = K_2$) -/

section BridgePendantization

private noncomputable def leftEmbed {VL VR : Type*} (l : VL) (r : VR) (a : Fin 2) (x : VL) :
    TwoPointVertex VL (Fin 2) VR l r := by
  classical exact if hx : x = l then .inl a else .inr (.inl ⟨x, hx⟩)

private def leftRetract {VL VR : Type*} (l : VL) (r : VR) :
    TwoPointVertex VL (Fin 2) VR l r → VL
  | .inl _ | .inr (.inr _) => l
  | .inr (.inl x) => x.1

private lemma leftRetract_leftEmbed {VL VR : Type*} (l : VL) (r : VR) (a : Fin 2) (x : VL) :
    leftRetract l r (leftEmbed l r a x) = x := by
  dsimp [leftEmbed]; split_ifs with hx <;> [exact hx.symm; rfl]

private lemma leftEmbed_injective {VL VR : Type*} (l : VL) (r : VR) (a : Fin 2) :
    Function.Injective (leftEmbed l r a) :=
  Function.LeftInverse.injective (leftRetract_leftEmbed l r a)

private lemma twoPointAttachmentGraph_adj_leftEmbed {VL VR : Type*} (L : SimpleGraph VL)
    (R : SimpleGraph VR) (l : VL) (r : VR) (a : Fin 2) {x₁ x₂ : VL} :
    (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a).Adj
      (leftEmbed l r a x₁) (leftEmbed l r a x₂) ↔ L.Adj x₁ x₂ := by
  by_cases hx₁ : x₁ = l <;> by_cases hx₂ : x₂ = l
  · subst hx₁ hx₂; simp [leftEmbed]
  · subst hx₁; simp [leftEmbed, hx₂, twoPointAttachmentGraph_adj]
  · subst hx₂; simp [leftEmbed, hx₁, twoPointAttachmentGraph_adj, adj_comm]
  · simp [leftEmbed, hx₁, hx₂, twoPointAttachmentGraph_adj]

private lemma adj_imp_leftRetract {VL VR : Type*} {L : SimpleGraph VL} {R : SimpleGraph VR}
    {l : VL} {r : VR} {a : Fin 2} {w₁ w₂ : TwoPointVertex VL (Fin 2) VR l r}
    (hadj : (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a).Adj w₁ w₂) :
    leftRetract l r w₁ = leftRetract l r w₂ ∨
      (w₁ = leftEmbed l r a (leftRetract l r w₁) ∧ w₂ = leftEmbed l r a (leftRetract l r w₂) ∧
        L.Adj (leftRetract l r w₁) (leftRetract l r w₂)) := by
  rcases w₁ with m₁ | (x₁ | y₁) <;> rcases w₂ with m₂ | (x₂ | y₂) <;>
    rw [twoPointAttachmentGraph_adj] at hadj
  · exact .inl rfl
  · rcases hadj with ⟨rfl, hlx⟩
    exact .inr ⟨by simp [leftRetract, leftEmbed], by simp [leftRetract, leftEmbed, x₂.2], hlx⟩
  · exact .inl rfl
  · rcases hadj with ⟨rfl, hlx⟩
    exact .inr ⟨by simp [leftRetract, leftEmbed, x₁.2], by simp [leftRetract, leftEmbed], hlx.symm⟩
  · exact .inr ⟨by simp [leftRetract, leftEmbed, x₁.2],
      by simp [leftRetract, leftEmbed, x₂.2], hadj⟩
  · exact False.elim hadj
  · exact .inl rfl
  · exact False.elim hadj
  · exact .inl rfl

private lemma map_leftEmbed_mem_bridgeSet_iff {VL VR : Type*} (L : SimpleGraph VL)
    (R : SimpleGraph VR) (l : VL) (r : VR) (a : Fin 2) {e : Sym2 VL} :
    e.map (leftEmbed l r a) ∈
        bridgeSet (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a) ↔
      e ∈ bridgeSet L := by
  let H := twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a
  let f := leftEmbed l r a
  induction e with | h b₁ b₂
  change s(f b₁, f b₂) ∈ bridgeSet H ↔ s(b₁, b₂) ∈ bridgeSet L
  rw [mk_mem_bridgeSet_iff, mk_mem_bridgeSet_iff, isBridge_iff, isBridge_iff,
    twoPointAttachmentGraph_adj_leftEmbed]
  refine and_congr_right' (not_congr ⟨fun ⟨p⟩ ↦ ?_, fun ⟨q⟩ ↦ ?_⟩)
  · have hwalk : ∀ {w₁ w₂} (_ : (H.deleteEdges {s(f b₁, f b₂)}).Walk w₁ w₂),
        (L.deleteEdges {s(b₁, b₂)}).Reachable (leftRetract l r w₁) (leftRetract l r w₂) := by
      intro w₁ w₂ rwalk; induction rwalk with
      | nil => exact .rfl
      | @cons w₁ w₂ _ hw _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hw
        rcases adj_imp_leftRetract hw.1 with heq | ⟨hw₁, hw₂, hadjL⟩
        · exact heq ▸ ih
        · have hne : s(leftRetract l r w₁, leftRetract l r w₂) ≠ s(b₁, b₂) :=
            fun h ↦ hw.2 (by rw [hw₁, hw₂]; exact congrArg (Sym2.map f) h)
          exact (deleteEdges_adj.mpr ⟨hadjL, hne⟩).reachable.trans ih
    have hreach := hwalk p; rwa [leftRetract_leftEmbed, leftRetract_leftEmbed] at hreach
  · have hwalk : ∀ {x₁ x₂} (_ : (L.deleteEdges {s(b₁, b₂)}).Walk x₁ x₂),
        (H.deleteEdges {s(f b₁, f b₂)}).Reachable (f x₁) (f x₂) := by
      intro x₁ x₂ qwalk; induction qwalk with
      | nil => exact .rfl
      | @cons x₁ x₂ _ hx _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hx
        have hne : s(f x₁, f x₂) ≠ s(f b₁, f b₂) :=
          fun h ↦ hx.2 (Sym2.map.injective (leftEmbed_injective l r a) h)
        exact (deleteEdges_adj.mpr
          ⟨(twoPointAttachmentGraph_adj_leftEmbed L R l r a).mpr hx.1, hne⟩).reachable.trans ih
    exact hwalk q

private def twoPointSelfSwapIso {VL VR : Type*} (L : SimpleGraph VL) (R : SimpleGraph VR)
    (l : VL) (r : VR) (a : Fin 2) :
    twoPointAttachmentGraph R (⊤ : SimpleGraph (Fin 2)) L r l a a ≃g
      twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a where
  toFun := fun | .inl m => .inl m | .inr (.inl y) => .inr (.inr y) | .inr (.inr x) => .inr (.inl x)
  invFun := fun | .inl m => .inl m | .inr (.inl x) => .inr (.inr x) | .inr (.inr y) => .inr (.inl y)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl
  map_rel_iff' := by
    intro z₁ z₂; rcases z₁ with _ | (_ | _) <;> rcases z₂ with _ | (_ | _) <;>
      simp [twoPointAttachmentGraph_adj]

private noncomputable def rightEmbed {VL VR : Type*} (l : VL) (r : VR) (a : Fin 2) (y : VR) :
    TwoPointVertex VL (Fin 2) VR l r := by
  classical exact if hy : y = r then .inl a else .inr (.inr ⟨y, hy⟩)

private lemma rightEmbed_eq_swap_comp {VL VR : Type*} (L : SimpleGraph VL) (R : SimpleGraph VR)
    (l : VL) (r : VR) (a : Fin 2) :
    rightEmbed l r a = twoPointSelfSwapIso L R l r a ∘ leftEmbed r l a := by
  funext y; dsimp [rightEmbed, leftEmbed, twoPointSelfSwapIso]; split_ifs <;> rfl

private lemma map_rightEmbed_mem_bridgeSet_iff {VL VR : Type*} (L : SimpleGraph VL)
    (R : SimpleGraph VR) (l : VL) (r : VR) (a : Fin 2) {e : Sym2 VR} :
    e.map (rightEmbed l r a) ∈
        bridgeSet (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a) ↔
      e ∈ bridgeSet R := by
  let sw := twoPointSelfSwapIso L R l r a
  rw [show e.map (rightEmbed l r a) = (e.map (leftEmbed r l a)).map sw by
      rw [rightEmbed_eq_swap_comp L R l r a, Sym2.map_map],
    map_mem_bridgeSet_iff_of_iso sw, map_leftEmbed_mem_bridgeSet_iff]

private lemma map_leftEmbed_ne_inl_edge {VL VR : Type*} (l : VL) (r : VR) {a m' : Fin 2}
    (hm' : m' ≠ a) {e : Sym2 VL} :
    e.map (leftEmbed l r a) ≠ s((.inl a : TwoPointVertex VL (Fin 2) VR l r), .inl m') := by
  intro h; induction e with | h x₁ x₂
  have hnot : ∀ x, leftEmbed l r a x ≠ .inl m' := fun x ↦ by
    by_cases hx : x = l <;> [simp [leftEmbed, hx, hm'.symm]; simp [leftEmbed, hx]]
  exact (Sym2.eq_iff.mp h).elim (fun h' ↦ hnot x₂ h'.2) (fun h' ↦ hnot x₁ h'.1)

private lemma bridgeCount_twoPointAttachmentGraph_top_fin_two_self
    {VL VR : Type*} [Finite VL] [Finite VR] (L : SimpleGraph VL) (R : SimpleGraph VR)
    (l : VL) (r : VR) (a : Fin 2) :
    bridgeCount (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a) =
      1 + bridgeCount L + bridgeCount R := by
  let H := twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a
  let sw := twoPointSelfSwapIso L R l r a
  let m' : Fin 2 := if a = 0 then 1 else 0
  have hm' : m' ≠ a := by fin_cases a <;> decide
  have hm_dichot : ∀ m : Fin 2, m = a ∨ m = m' := fun m ↦ by fin_cases a <;> fin_cases m <;> decide
  have hp : (.inl m' : TwoPointVertex VL (Fin 2) VR l r) ∈ pendantVertexSet H :=
    mem_pendantVertexSet_of_existsUnique_adj ⟨.inl a,
      by simp only [H, twoPointAttachmentGraph_adj, top_adj, ne_eq]; exact hm', fun w hw ↦ by
        rcases w with m | (x | y) <;> simp only [H, twoPointAttachmentGraph_adj, top_adj, ne_eq]
          at hw <;> [exact congrArg Sum.inl ((hm_dichot m).resolve_right (Ne.symm hw));
            exact (hm' hw.1).elim; exact (hm' hw.1).elim]⟩
  have he₀ : s((.inl a : TwoPointVertex VL (Fin 2) VR l r), .inl m') ∈ bridgeSet H :=
    (isPendantEdge_mk_iff.mpr
      ⟨by simp only [H, twoPointAttachmentGraph_adj, top_adj, ne_eq]; exact hm'.symm,
        .inr hp⟩).mem_bridgeSet
  let fL := leftEmbed l r a; let fR := rightEmbed l r a
  have hfR_inj : Function.Injective fR := by
    change Function.Injective (rightEmbed l r a); rw [rightEmbed_eq_swap_comp L R l r a]
    exact sw.injective.comp (leftEmbed_injective r l a)
  have hfR_ne : ∀ {e : Sym2 VR}, e.map fR ≠ s(.inl a, .inl m') := fun {e} h ↦ by
    induction e with | h y₁ y₂
    have hnot : ∀ y, fR y ≠ .inl m' := fun y ↦ by
      by_cases hy : y = r <;> [simp [fR, rightEmbed, hy, hm'.symm]; simp [fR, rightEmbed, hy]]
    exact (Sym2.eq_iff.mp h).elim (fun h' ↦ hnot y₂ h'.2) (fun h' ↦ hnot y₁ h'.1)
  have hfLR_eq : ∀ x : VL, ∀ y : VR, fL x = fR y → fL x = .inl a := fun x y hxy ↦ by
    by_cases hx : x = l <;> by_cases hy : y = r <;>
      simp [fL, fR, leftEmbed, rightEmbed, hx, hy] at hxy ⊢
  have hfLR_disj : ∀ {eL : Sym2 VL} {eR : Sym2 VR}, eL ∈ bridgeSet L → eL.map fL ≠ eR.map fR := by
    intro eL eR heL h; induction eL with | h x₁ x₂; induction eR with | h y₁ y₂
    have hxne : x₁ ≠ x₂ := (mk_mem_bridgeSet_iff.mp heL).1.ne
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxne (leftEmbed_injective l r a ((hfLR_eq x₁ y₁ h1).trans (hfLR_eq x₂ y₂ h2).symm))
    · exact hxne (leftEmbed_injective l r a ((hfLR_eq x₁ y₂ h1).trans (hfLR_eq x₂ y₁ h2).symm))
  let fwd : Unit ⊕ bridgeSet L ⊕ bridgeSet R → bridgeSet H := fun
    | .inl _ => ⟨s(.inl a, .inl m'), he₀⟩
    | .inr (.inl e) => ⟨e.1.map fL, (map_leftEmbed_mem_bridgeSet_iff L R l r a).mpr e.2⟩
    | .inr (.inr e) => ⟨e.1.map fR, (map_rightEmbed_mem_bridgeSet_iff L R l r a).mpr e.2⟩
  have hinj : Function.Injective fwd := by
    rintro (_ | (⟨e₁, he₁⟩ | ⟨e₁, he₁⟩)) (_ | (⟨e₂, he₂⟩ | ⟨e₂, he₂⟩)) heq
    · rfl
    · exact (map_leftEmbed_ne_inl_edge l r hm' (congrArg Subtype.val heq).symm).elim
    · exact (hfR_ne (congrArg Subtype.val heq).symm).elim
    · exact (map_leftEmbed_ne_inl_edge l r hm' (congrArg Subtype.val heq)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext
        (Sym2.map.injective (leftEmbed_injective l r a) (congrArg Subtype.val heq)))
    · exact (hfLR_disj he₁ (congrArg Subtype.val heq)).elim
    · exact (hfR_ne (congrArg Subtype.val heq)).elim
    · exact (hfLR_disj he₂ (congrArg Subtype.val heq).symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext
        (Sym2.map.injective hfR_inj (congrArg Subtype.val heq)))
  have hsurj : Function.Surjective fwd := by
    rintro ⟨e, he⟩; induction e with | h w₁ w₂
    obtain ⟨hadj, _⟩ := mk_mem_bridgeSet_iff.mp he
    have hmkL (x₁ x₂ : VL) (hm : s(fL x₁, fL x₂) = s(w₁, w₂)) : ∃ z, fwd z = ⟨s(w₁, w₂), he⟩ :=
      ⟨.inr (.inl ⟨s(x₁, x₂), (map_leftEmbed_mem_bridgeSet_iff L R l r a (e := s(x₁, x₂))).mp
        (show s(fL x₁, fL x₂) ∈ bridgeSet H from hm.symm ▸ he)⟩), Subtype.ext hm⟩
    have hmkR (y₁ y₂ : VR) (hm : s(fR y₁, fR y₂) = s(w₁, w₂)) : ∃ z, fwd z = ⟨s(w₁, w₂), he⟩ :=
      ⟨.inr (.inr ⟨s(y₁, y₂), (map_rightEmbed_mem_bridgeSet_iff L R l r a (e := s(y₁, y₂))).mp
        (show s(fR y₁, fR y₂) ∈ bridgeSet H from hm.symm ▸ he)⟩), Subtype.ext hm⟩
    rcases w₁ with m₁ | (x₁ | y₁) <;> rcases w₂ with m₂ | (x₂ | y₂) <;>
      simp only [H, twoPointAttachmentGraph_adj, top_adj, ne_eq] at hadj
    · have hpair : s((.inl m₁ : TwoPointVertex VL (Fin 2) VR l r), .inl m₂) =
          s(.inl a, .inl m') := by
        rcases hm_dichot m₁ with rfl | rfl <;> rcases hm_dichot m₂ with rfl | rfl <;>
          [exact (hadj rfl).elim; rfl; exact Sym2.eq_swap; exact (hadj rfl).elim]
      exact ⟨.inl (), Subtype.ext hpair.symm⟩
    · rcases hadj with ⟨rfl, _⟩; exact hmkL l x₂.1 (by simp [fL, leftEmbed, x₂.2])
    · rcases hadj with ⟨rfl, _⟩; exact hmkR r y₂.1 (by simp [fR, rightEmbed, y₂.2])
    · rcases hadj with ⟨rfl, _⟩; exact hmkL x₁.1 l (by simp [fL, leftEmbed, x₁.2])
    · exact hmkL x₁.1 x₂.1 (by simp [fL, leftEmbed, x₁.2, x₂.2])
    · rcases hadj with ⟨rfl, _⟩; exact hmkR y₁.1 r (by simp [fR, rightEmbed, y₁.2])
    · exact hmkR y₁.1 y₂.1 (by simp [fR, rightEmbed, y₁.2, y₂.2])
  rw [bridgeCount_def, bridgeCount_def, bridgeCount_def,
    ← Nat.card_congr (Equiv.ofBijective fwd ⟨hinj, hsurj⟩), Nat.card_sum, Nat.card_sum,
    Nat.card_unique, Nat.add_assoc]

private noncomputable def bridgeCutEquiv {V : Type*} (A : Set V) {u v : V}
    (hu : u ∈ A) (hv : v ∈ (Aᶜ : Set V)) :
    V ≃ TwoPointVertex A (Fin 2) (Aᶜ : Set V) ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical exact
    { toFun := fun z ↦
        if hz : z ∈ A then
          if hzu : z = u then .inl 0
          else .inr (.inl ⟨⟨z, hz⟩, fun h ↦ hzu (congrArg Subtype.val h)⟩)
        else
          if hzv : z = v then .inl 1
          else .inr (.inr ⟨⟨z, hz⟩, fun h ↦ hzv (congrArg Subtype.val h)⟩)
      invFun := (fun
        | .inl m => if m = 0 then u else v
        | .inr (.inl x) => x.1.1
        | .inr (.inr y) => y.1.1)
      left_inv := fun z ↦ by
        by_cases hz : z ∈ A
        · by_cases hzu : z = u <;> [· { subst hzu; simp [hz] }; simp [hz, hzu]]
        · by_cases hzv : z = v <;> [· { subst hzv; simp [hz] }; simp [hz, hzv]]
      right_inv := by
        rintro (m | (⟨⟨z, hz⟩, hzl⟩ | ⟨⟨z, hz⟩, hzr⟩))
        · fin_cases m <;> [simp [hu]; · { have hv_notA : v ∉ A := hv; simp [hv_notA] }]
        · have hzu : z ≠ u := fun h ↦ hzl (Subtype.ext h); simp [hz, hzu]
        · have hzv : z ≠ v := fun h ↦ hzr (Subtype.ext h)
          have hz_notA : z ∉ A := hz; simp [hz_notA, hzv] }

private noncomputable def bridgeCutTwoPointIso {V : Type*} {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) (hbr : G.IsBridge s(u, v)) :
    let A : Set V := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp
    G ≃g twoPointAttachmentGraph (G.induce A) (⊤ : SimpleGraph (Fin 2)) (G.induce Aᶜ)
      ⟨u, self_mem_supp_deleteEdges G u v⟩ ⟨v, mem_compl_supp_deleteEdges_of_isBridge hbr⟩ 0 1 := by
  intro A
  let hu : u ∈ A := self_mem_supp_deleteEdges G u v
  let hv : v ∈ (Aᶜ : Set V) := mem_compl_supp_deleteEdges_of_isBridge hbr
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hconn u v)
  let e := bridgeCutEquiv A hu hv
  have hm0 : e.symm (.inl 0) = u := rfl
  have hm1 : e.symm (.inl 1) = v := rfl
  have hxl : ∀ x, e.symm (.inr (.inl x)) = x.1.1 := fun _ ↦ rfl
  have hyr : ∀ y, e.symm (.inr (.inr y)) = y.1.1 := fun _ ↦ rfl
  have hcross (a b : V) (ha : a ∈ A) (hb : b ∈ (Aᶜ : Set V)) (hne : a ≠ u ∨ b ≠ v)
      (hadj : G.Adj a b) : False := by
    have heq := (adj_iff_eq_of_mem_supp_deleteEdges_of_isBridge hconn hbr ha hb).mp hadj
    exact hne.elim (fun h ↦ h heq.1) (fun h ↦ h heq.2)
  have hfin2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := fun m ↦ by fin_cases m <;> decide
  refine ⟨e, fun {z₁ z₂} ↦ ?_⟩
  conv_rhs => rw [← e.symm_apply_apply z₁, ← e.symm_apply_apply z₂]
  generalize e z₁ = w₁, e z₂ = w₂
  rcases w₁ with m₁ | (x₁ | y₁) <;> rcases w₂ with m₂ | (x₂ | y₂) <;>
    simp only [twoPointAttachmentGraph_adj]
  · rcases hfin2 m₁ with rfl | rfl <;> rcases hfin2 m₂ with rfl | rfl
    · rw [top_adj, hm0]; exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (G.ne_of_adj h rfl).elim⟩
    · rw [top_adj, hm0, hm1]; exact ⟨fun _ ↦ huv, fun _ ↦ by decide⟩
    · rw [top_adj, hm1, hm0]; exact ⟨fun _ ↦ huv.symm, fun _ ↦ by decide⟩
    · rw [top_adj, hm1]; exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (G.ne_of_adj h rfl).elim⟩
  · rcases hfin2 m₁ with rfl | rfl
    · rw [hm0, hxl, induce_adj]; exact ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩
    · rw [hm1, hxl]
      exact ⟨fun h ↦ (nomatch h.1),
        fun hadj ↦ (hcross x₂.1.1 v x₂.1.2 hv (.inl fun h ↦ x₂.2 (Subtype.ext h)) hadj.symm).elim⟩
  · rcases hfin2 m₁ with rfl | rfl
    · rw [hm0, hyr]
      exact ⟨fun h ↦ (nomatch h.1),
        fun hadj ↦ (hcross u y₂.1.1 hu y₂.1.2 (.inr fun h ↦ y₂.2 (Subtype.ext h)) hadj).elim⟩
    · rw [hm1, hyr, induce_adj]; exact ⟨And.right, fun h ↦ ⟨rfl, h⟩⟩
  · rcases hfin2 m₂ with rfl | rfl
    · rw [hxl, hm0, induce_adj]; exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨rfl, h.symm⟩⟩
    · rw [hxl, hm1]
      exact ⟨fun h ↦ (nomatch h.1),
        fun hadj ↦ (hcross x₁.1.1 v x₁.1.2 hv (.inl fun h ↦ x₁.2 (Subtype.ext h)) hadj).elim⟩
  · rw [hxl, hxl, induce_adj]
  · rw [hxl, hyr]
    exact ⟨False.elim,
      fun hadj ↦ hcross x₁.1.1 y₂.1.1 x₁.1.2 y₂.1.2 (.inl fun h ↦ x₁.2 (Subtype.ext h)) hadj⟩
  · rcases hfin2 m₂ with rfl | rfl
    · rw [hyr, hm0]
      exact ⟨fun h ↦ (nomatch h.1),
        fun hadj ↦ (hcross u y₁.1.1 hu y₁.1.2 (.inr fun h ↦ y₁.2 (Subtype.ext h)) hadj.symm).elim⟩
    · rw [hyr, hm1, induce_adj]; exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨rfl, h.symm⟩⟩
  · rw [hyr, hxl]
    exact ⟨False.elim,
      fun hadj ↦ hcross x₂.1.1 y₁.1.1 x₂.1.2 y₁.1.2 (.inl fun h ↦ x₂.2 (Subtype.ext h)) hadj.symm⟩
  · rw [hyr, hyr, induce_adj]

/-- Given a non-pendant bridge `s(u, v)` of a connected finite graph `G`, shifting the two sides of
`s(u, v)` onto a common endpoint via the $M = K_2$ specialization of `twoPointAttachmentGraph`
produces a connected graph `G'` on `V` with the same bridge count and strictly larger
`connectedInducedSubgraphCount`. -/
theorem exists_connected_bridgeCount_eq_and_lt_of_not_isPendantEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hconn : G.Connected) (hb : s(u, v) ∈ bridgeSet G)
    (hnp : ¬ IsPendantEdge G s(u, v)) :
    ∃ G' : SimpleGraph V, G'.Connected ∧ bridgeCount G' = bridgeCount G ∧
      connectedInducedSubgraphCount G < connectedInducedSubgraphCount G' := by
  have hbr : G.IsBridge s(u, v) := (mk_mem_bridgeSet_iff.mp hb).2
  let A : Set V := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp
  let L := G.induce A; let R := G.induce (Aᶜ : Set V)
  let l : A := ⟨u, self_mem_supp_deleteEdges G u v⟩
  let r : (Aᶜ : Set V) := ⟨v, mem_compl_supp_deleteEdges_of_isBridge hbr⟩
  have hL : L.Connected := connected_induce_supp_deleteEdges G u v
  have hR : R.Connected := connected_induce_compl_supp_deleteEdges_of_isBridge hconn hbr
  have : Nontrivial A := nontrivial_supp_deleteEdges_of_not_isPendantEdge hconn hbr hnp
  have : Nontrivial (Aᶜ : Set V) :=
    nontrivial_compl_supp_deleteEdges_of_not_isPendantEdge hconn hbr hnp
  let isoG := bridgeCutTwoPointIso hconn hbr
  have hstep := twoPointAttachmentGraph_connectedInducedSubgraphCount_gt L
    (⊤ : SimpleGraph (Fin 2)) R hL hR l r (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨a, ha_lt⟩ : ∃ a : Fin 2,
      connectedInducedSubgraphCount (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r 0 1)
        < connectedInducedSubgraphCount
            (twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a) :=
    hstep.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  let H' := twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R l r a a
  refine ⟨H'.map isoG.toEquiv.symm.toEmbedding,
    (Iso.map isoG.toEquiv.symm H').connected_iff.mp
      (connected_twoPointAttachmentGraph L (⊤ : SimpleGraph (Fin 2)) R hL connected_top hR l r a a),
    ?_, ?_⟩
  · rw [bridgeCount_map_toEmbedding, bridgeCount_twoPointAttachmentGraph_top_fin_two_self L R l r a,
      bridgeCount_eq_one_add_induce_supp_deleteEdges hconn hbr]
  · rw [connectedInducedSubgraphCount_map_toEmbedding, connectedInducedSubgraphCount_eq_of_iso isoG]
    exact ha_lt

end BridgePendantization

/-! ### Extremal maximization of $\eta(G)$ for $b < n - 2$ and $b = n - 1$ -/

section MainRegime

private lemma nonempty_iso_cliqueStarGraph_of_natCard_eq_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (hn : Nat.card V = 1) (b : ℕ) :
    Nonempty (G ≃g cliqueStarGraph 1 b) := by
  have := Fintype.ofFinite V
  have hcard : Fintype.card V = 1 := Nat.card_eq_fintype_card.symm.trans hn
  let eV : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  refine ⟨{ toEquiv := eV, map_rel_iff' := @fun x y ↦ ?_ }⟩
  rw [Subsingleton.elim x y]
  exact ⟨fun h ↦ ((cliqueStarGraph 1 b).ne_of_adj h rfl).elim, fun h ↦ (G.ne_of_adj h rfl).elim⟩

private lemma nonempty_iso_cliqueStarGraph_two_one_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : Nat.card V = 2) :
    Nonempty (G ≃g cliqueStarGraph 2 1) := by
  have := Fintype.ofFinite V
  let eV : V ≃ Fin 2 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hn)
  let H : SimpleGraph (Fin 2) := G.map eV.toEmbedding
  have hHconn : H.Connected := (Iso.map eV G).connected_iff.mp hconn
  have hadj01 : H.Adj 0 1 := by
    obtain ⟨p⟩ := hHconn 0 1
    cases p with | @cons _ w _ hw _ =>
      have hw01 : w = 0 ∨ w = 1 := by fin_cases w <;> decide
      exact hw01.elim (fun h ↦ (H.ne_of_adj hw h.symm).elim) (fun h ↦ h ▸ hw)
  have hH_eq : H = cliqueStarGraph 2 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cliqueStarGraph_adj, hadj01, hadj01.symm]
  exact ⟨hH_eq ▸ Iso.map eV G⟩

/-- Among connected graphs of order $n$ with $b$ bridges in the regime $b < n - 2$ or $b = n - 1$
($n \ge 1$), `cliqueStarGraph n b` uniquely maximizes $\eta(G)$ up to isomorphism. -/
theorem connectedInducedSubgraphCount_lt_cliqueStarGraph_of_connected_of_bridgeCount
    {V : Type*} [Finite V] (G : SimpleGraph V) {n b : ℕ} (hconn : G.Connected)
    (hn : Nat.card V = n) (hb : bridgeCount G = b) (hrange : b + 2 < n ∨ (1 ≤ n ∧ b = n - 1))
    (hne : ¬ Nonempty (G ≃g cliqueStarGraph n b)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (cliqueStarGraph n b) := by
  rcases eq_or_ne n 1 with rfl | hn_ne1
  · exact (hne (nonempty_iso_cliqueStarGraph_of_natCard_eq_one G hn b)).elim
  · rcases eq_or_ne n 2 with rfl | hn_ne2
    · exact hrange.elim (fun _ ↦ by omega) fun ⟨_, hb1⟩ ↦
        (hne (hb1 ▸ nonempty_iso_cliqueStarGraph_two_one_of_connected hconn hn)).elim
    · have hcard3 : 3 ≤ Nat.card V := by omega
      have hcase_pendant : b + 2 < n ∨ (2 ≤ n ∧ b = n - 1) := by omega
      have hmain : ∀ k : ℕ, ∀ H : SimpleGraph V,
          2 ^ n - connectedInducedSubgraphCount H = k → H.Connected → bridgeCount H = b →
          ¬ Nonempty (H ≃g cliqueStarGraph n b) →
          connectedInducedSubgraphCount H <
            connectedInducedSubgraphCount (cliqueStarGraph n b) := by
        intro k; induction k using Nat.strong_induction_on with | ind k ih =>
          intro H hk Hconn Hb Hne
          by_cases hex : ∃ e ∈ bridgeSet H, ¬ IsPendantEdge H e
          · obtain ⟨e, he, hnp⟩ := hex; induction e with | h u v
            obtain ⟨H', H'conn, H'b, hlt⟩ :=
              exists_connected_bridgeCount_eq_and_lt_of_not_isPendantEdge Hconn he hnp
            by_cases hiso' : Nonempty (H' ≃g cliqueStarGraph n b)
            · obtain ⟨iso'⟩ := hiso'; rwa [← connectedInducedSubgraphCount_eq_of_iso iso']
            · have hle_max : connectedInducedSubgraphCount H' ≤ 2 ^ n - 1 :=
                hn ▸ connectedInducedSubgraphCount_le_two_pow_sub_one H'
              have hp2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
              exact hlt.trans (ih (2 ^ n - connectedInducedSubgraphCount H') (by omega) H' rfl
                H'conn (H'b.trans Hb) hiso')
          · push Not at hex
            have hall : ∀ e, H.IsBridge e → IsPendantEdge H e :=
              fun e hbr ↦ hex e ((mem_bridgeSet_iff_isBridge_of_connected Hconn).mpr hbr)
            have hpv : pendantVertexCount H = b :=
              (pendantVertexCount_eq_bridgeCount_of_forall_isBridge_isPendantEdge Hconn hcard3
                hall).trans Hb
            exact connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount Hconn hn
              hpv hcase_pendant Hne
      exact hmain (2 ^ n - connectedInducedSubgraphCount G) G rfl hconn hb hne

/-- Unconditional bridge-count maximization of $\eta(G)$ over all simple graphs of order $n$ with
$b$ bridges in the regime $b < n - 2$ or $b = n - 1$ ($n \ge 2$). -/
theorem connectedInducedSubgraphCount_lt_cliqueStarGraph_of_bridgeCount
    {V : Type*} [Finite V] (G : SimpleGraph V) {n b : ℕ}
    (hn : Nat.card V = n) (hb : bridgeCount G = b) (hrange : b + 2 < n ∨ (2 ≤ n ∧ b = n - 1))
    (hne : ¬ Nonempty (G ≃g cliqueStarGraph n b)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (cliqueStarGraph n b) := by
  by_cases hconn : G.Connected
  · exact connectedInducedSubgraphCount_lt_cliqueStarGraph_of_connected_of_bridgeCount G hconn hn
      hb (by omega) hne
  · have hle : connectedInducedSubgraphCount G ≤ 2 ^ (n - 1) :=
      hn ▸ connectedInducedSubgraphCount_le_of_not_connected (by omega) hconn
    rw [connectedInducedSubgraphCount_cliqueStarGraph (by omega) (by omega)]
    rcases hrange with hlt | ⟨_, rfl⟩
    · have hpow4 : 4 ≤ 2 ^ (n - 1 - b) :=
        (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      rw [Nat.sub_self]; omega

end MainRegime

/-! ### Boundary regime $b = n - 2$ ($n \ge 3$): sharp repair and literal inequality -/

section BoundaryRegime

private lemma subsingleton_of_natCard_le_one {U : Type*} [Finite U] (h : Nat.card U ≤ 1) :
    Subsingleton U := by
  have := Fintype.ofFinite U
  exact Fintype.card_le_one_iff_subsingleton.mp (Nat.card_eq_fintype_card (α := U) ▸ h)

private lemma exists_component_cut_of_not_connected {U : Type*} [Finite U] {H : SimpleGraph U}
    (hU : 2 ≤ Nat.card U) (hnc : ¬ H.Connected) :
    ∃ A : Set U, (H.induce A).Connected ∧ (∀ a ∈ A, ∀ b ∉ A, ¬ H.Adj a b) ∧
      1 ≤ Nat.card A ∧ 1 ≤ Nat.card (Aᶜ : Set U) ∧
      Nat.card A + Nat.card (Aᶜ : Set U) = Nat.card U := by
  have hneU : Nonempty U := (Nat.card_pos_iff.mp (by omega)).1
  have hnotpre : ¬ H.Preconnected := fun hpre ↦ hnc ((connected_iff H).mpr ⟨hpre, hneU⟩)
  unfold Preconnected at hnotpre; push Not at hnotpre; obtain ⟨u, v, huv⟩ := hnotpre
  let A : Set U := (H.connectedComponentMk u).supp
  have huA : u ∈ A := ConnectedComponent.connectedComponentMk_mem
  have hvAc : v ∈ (Aᶜ : Set U) := by
    change ¬ v ∈ (H.connectedComponentMk u).supp
    rwa [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  have hsum : Nat.card A + Nat.card (Aᶜ : Set U) = Nat.card U := by
    have h := Set.ncard_add_ncard_compl A; rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  exact ⟨A, (H.connectedComponentMk u).connected_toSimpleGraph,
    fun _ ha _ hb hadj ↦ hb (((H.connectedComponentMk u).mem_supp_congr_adj hadj).mp ha),
    @Nat.card_pos A ⟨⟨u, huA⟩⟩ _, @Nat.card_pos (Aᶜ : Set U) ⟨⟨v, hvAc⟩⟩ _, hsum⟩

/-- Every finite simple graph `G` on `Nat.card V ≥ 1` vertices has at most `Nat.card V - 1`
bridges. -/
theorem bridgeCount_le_sub_one {V : Type*} [Finite V] {G : SimpleGraph V} (hV : 1 ≤ Nat.card V) :
    bridgeCount G ≤ Nat.card V - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hV
  have hmain : ∀ m : ℕ, ∀ {U : Type _} [Finite U] (H : SimpleGraph U),
      Nat.card U = 1 + m → bridgeCount H ≤ m := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro U _ H hcard
      by_cases hconn : H.Connected
      · have hle := bridgeCount_le_sub_one_of_connected (by omega) hconn; omega
      · rcases eq_or_ne m 0 with rfl | hm0
        · have := subsingleton_of_natCard_le_one (U := U) (by omega)
          rw [bridgeCount_of_subsingleton]
        · obtain ⟨A, _, hno, hA_pos, hAc_pos, hsum⟩ :=
            exists_component_cut_of_not_connected (H := H) (by omega) hconn
          obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le hA_pos
          obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_add_of_le hAc_pos
          have hb₁ := ih m₁ (by omega) (H.induce A) hm₁
          have hb₂ := ih m₂ (by omega) (H.induce Aᶜ) hm₂
          rw [bridgeCount_of_compl_no_edges hno]; omega
  have hle := hmain k G hk; omega

/-- Every disconnected finite simple graph `G` on `Nat.card V ≥ 2` vertices has at most
`Nat.card V - 2` bridges. -/
theorem bridgeCount_le_sub_two_of_not_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : 2 ≤ Nat.card V) (hconn : ¬ G.Connected) :
    bridgeCount G ≤ Nat.card V - 2 := by
  obtain ⟨A, _, hno, hA_pos, hAc_pos, hsum⟩ := exists_component_cut_of_not_connected hV hconn
  have hb₁ := bridgeCount_le_sub_one (G := G.induce A) hA_pos
  have hb₂ := bridgeCount_le_sub_one (G := G.induce Aᶜ) hAc_pos
  rw [bridgeCount_of_compl_no_edges hno]; omega

private lemma connectedInducedSubgraphCount_le_star_of_connected_of_bridgeCount {W : Type*}
    [Finite W] (H : SimpleGraph W) {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card W = m)
    (hconn : H.Connected) (hb : bridgeCount H = m - 1) :
    connectedInducedSubgraphCount H ≤ 2 ^ (m - 1) + (m - 1) := by
  have htarget : connectedInducedSubgraphCount (cliqueStarGraph m (m - 1)) =
      2 ^ (m - 1) + (m - 1) := by
    rw [cliqueStarGraph_sub_one hm, connectedInducedSubgraphCount_starGraph, Nat.card_fin]
  rw [← htarget]
  by_cases hiso : Nonempty (H ≃g cliqueStarGraph m (m - 1))
  · obtain ⟨iso⟩ := hiso; exact (connectedInducedSubgraphCount_eq_of_iso iso).le
  · exact (connectedInducedSubgraphCount_lt_cliqueStarGraph_of_connected_of_bridgeCount H hconn
      hcard hb (.inr ⟨hm, rfl⟩) hiso).le

private lemma lt_starDisjointSingleton_of_singleton_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} {B : Set V} {n : ℕ} (hn3 : 3 ≤ n) (hcardB : Nat.card B = n - 1)
    (hcardBc : Nat.card (Bᶜ : Set V) = 1) (hno : ∀ x ∈ B, ∀ y ∉ B, ¬ G.Adj x y)
    (hconnB : (G.induce B).Connected) (hbB : bridgeCount (G.induce B) = n - 2)
    (hne : ¬ Nonempty (G ≃g starDisjointSingleton n)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (starDisjointSingleton n) := by
  classical
  by_cases hisoB : Nonempty (G.induce B ≃g cliqueStarGraph (n - 1) (n - 2))
  · exfalso; obtain ⟨isoB⟩ := hisoB
    obtain ⟨v₀, hv₀_uniq⟩ := Nat.card_eq_one_iff_exists.mp hcardBc
    let eV : V ≃ Fin n :=
      { toFun := fun x ↦ if hx : x ∈ B
          then ⟨(isoB ⟨x, hx⟩).val, by have := (isoB ⟨x, hx⟩).isLt; omega⟩ else ⟨n - 1, by omega⟩
        invFun := fun i ↦ if hi : i.val < n - 1 then (isoB.symm ⟨i.val, hi⟩).1 else v₀.1
        left_inv := fun x ↦ by
          by_cases hx : x ∈ B
          · simp only [hx, ↓reduceDIte, (isoB ⟨x, hx⟩).isLt, Fin.eta]
            exact congrArg Subtype.val (isoB.symm_apply_apply ⟨x, hx⟩)
          · simp only [hx, ↓reduceDIte, lt_self_iff_false]
            exact (congrArg Subtype.val (hv₀_uniq ⟨x, hx⟩)).symm
        right_inv := fun i ↦ by
          by_cases hi : i.val < n - 1
          · simp only [hi, ↓reduceDIte, (isoB.symm ⟨i.val, hi⟩).2, Subtype.coe_eta]
            refine Fin.ext ?_; dsimp only
            exact congrArg Fin.val (isoB.apply_symm_apply ⟨i.val, hi⟩)
          · have hv₀_notB : v₀.1 ∉ B := v₀.2
            simp only [hi, ↓reduceDIte, hv₀_notB]; ext; dsimp; have := i.isLt; omega }
    refine hne ⟨{ toEquiv := eV, map_rel_iff' := @fun x₁ x₂ ↦ ?_ }⟩
    by_cases hx₁ : x₁ ∈ B <;> by_cases hx₂ : x₂ ∈ B
    · have hiff := isoB.map_adj_iff (v := ⟨x₁, hx₁⟩) (w := ⟨x₂, hx₂⟩)
      rw [cliqueStarGraph_adj, induce_adj] at hiff; rw [starDisjointSingleton_adj]
      simp only [eV, Equiv.coe_fn_mk, hx₁, hx₂, ↓reduceDIte, (isoB ⟨x₁, hx₁⟩).isLt,
        (isoB ⟨x₂, hx₂⟩).isLt, true_and]
      change (⟨(isoB ⟨x₁, hx₁⟩).val, _⟩ : Fin n) ≠ ⟨(isoB ⟨x₂, hx₂⟩).val, _⟩ ∧
        ((isoB ⟨x₁, hx₁⟩).val = 0 ∨ (isoB ⟨x₂, hx₂⟩).val = 0) ↔ G.Adj x₁ x₂
      rw [← hiff]; simp only [ne_eq, Fin.ext_iff]
      exact and_congr_right' ⟨fun h ↦ h.elim .inl (.inr ∘ .inl), fun h ↦ by omega⟩
    · simp only [starDisjointSingleton_adj, eV, Equiv.coe_fn_mk, hx₁, hx₂, ↓reduceDIte,
        lt_self_iff_false, and_false, false_and, false_iff]; exact hno x₁ hx₁ x₂ hx₂
    · simp only [starDisjointSingleton_adj, eV, Equiv.coe_fn_mk, hx₁, hx₂, ↓reduceDIte,
        lt_self_iff_false, and_false, false_and, false_iff]
      exact fun hadj ↦ hno x₂ hx₂ x₁ hx₁ hadj.symm
    · simp only [starDisjointSingleton_adj, eV, Equiv.coe_fn_mk, hx₁, hx₂, ↓reduceDIte,
        lt_self_iff_false, and_false, false_and, false_iff]
      exact fun hadj ↦ hadj.ne ((congrArg Subtype.val (hv₀_uniq ⟨x₁, hx₁⟩)).trans
        (congrArg Subtype.val (hv₀_uniq ⟨x₂, hx₂⟩)).symm)
  · have hltB := connectedInducedSubgraphCount_lt_cliqueStarGraph_of_connected_of_bridgeCount
      (G.induce B) hconnB hcardB hbB (.inr ⟨by omega, by omega⟩) hisoB
    have hcs : connectedInducedSubgraphCount (cliqueStarGraph (n - 1) (n - 2)) =
        2 ^ (n - 2) + (n - 2) := by
      rw [show n - 2 = n - 1 - 1 by omega, cliqueStarGraph_sub_one (by omega),
        connectedInducedSubgraphCount_starGraph, Nat.card_fin]
    rw [connectedInducedSubgraphCount_of_compl_no_edges hno,
      connectedInducedSubgraphCount_of_natCard_eq_one _ hcardBc,
      connectedInducedSubgraphCount_starDisjointSingleton (by omega)]; omega

/-- Sharp within-class extremal characterization for $b = n - 2$ ($n \ge 3$): every simple graph
`G` of order `n` with `n - 2` bridges not isomorphic to `starDisjointSingleton n`
($S_{n - 1} \sqcup K_1$) satisfies
`connectedInducedSubgraphCount G < connectedInducedSubgraphCount (starDisjointSingleton n)`. -/
theorem connectedInducedSubgraphCount_lt_starDisjointSingleton_of_bridgeCount_eq_sub_two
    {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (hn3 : 3 ≤ n) (hn : Nat.card V = n)
    (hb : bridgeCount G = n - 2) (hne : ¬ Nonempty (G ≃g starDisjointSingleton n)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (starDisjointSingleton n) := by
  have hnotconn : ¬ G.Connected := fun hconn ↦
    bridgeCount_ne_sub_two_of_connected (hn ▸ hn3) hconn (hn ▸ hb)
  obtain ⟨A, hconnA, hno, hn₁_pos, hn₂_pos, hsumV⟩ :=
    exists_component_cut_of_not_connected (H := G) (by omega) hnotconn
  have hsum : Nat.card A + Nat.card (Aᶜ : Set V) = n := hsumV.trans hn
  have hleA : bridgeCount (G.induce A) ≤ Nat.card A - 1 := bridgeCount_le_sub_one hn₁_pos
  have hleAc : bridgeCount (G.induce Aᶜ) ≤ Nat.card (Aᶜ : Set V) - 1 :=
    bridgeCount_le_sub_one hn₂_pos
  have hsplit := bridgeCount_of_compl_no_edges hno
  have hbA : bridgeCount (G.induce A) = Nat.card A - 1 := by omega
  have hbAc : bridgeCount (G.induce Aᶜ) = Nat.card (Aᶜ : Set V) - 1 := by omega
  have hconnAc : (G.induce Aᶜ).Connected := by
    by_contra hncAc
    rcases eq_or_lt_of_le hn₂_pos with hn₂_eq1 | hn₂_gt1
    · have := subsingleton_of_natCard_le_one (U := (Aᶜ : Set V)) hn₂_eq1.symm.le
      exact hncAc ((connected_iff _).mpr
        ⟨fun x y ↦ Subsingleton.elim x y ▸ .rfl, (Nat.card_pos_iff.mp hn₂_pos).1⟩)
    · have := bridgeCount_le_sub_two_of_not_connected (G := G.induce Aᶜ) hn₂_gt1 hncAc; omega
  rcases eq_or_lt_of_le hn₂_pos with hn₂_eq1 | hn₂_gt1
  · exact lt_starDisjointSingleton_of_singleton_compl hn3 (by omega) hn₂_eq1.symm hno hconnA
      (by omega) hne
  · rcases eq_or_lt_of_le hn₁_pos with hn₁_eq1 | hn₁_gt1
    · exact lt_starDisjointSingleton_of_singleton_compl hn3 (by omega)
        ((compl_compl A).symm ▸ hn₁_eq1.symm)
        (fun x hx y hy hadj ↦ hno y (not_not.mp hy) x hx hadj.symm) hconnAc (by omega) hne
    · have hboundA := connectedInducedSubgraphCount_le_star_of_connected_of_bridgeCount
        (G.induce A) hn₁_pos rfl hconnA hbA
      have hboundAc := connectedInducedSubgraphCount_le_star_of_connected_of_bridgeCount
        (G.induce Aᶜ) hn₂_pos rfl hconnAc hbAc
      rw [connectedInducedSubgraphCount_of_compl_no_edges hno,
        connectedInducedSubgraphCount_starDisjointSingleton (by omega)]
      have hconv := two_pow_add_two_pow_le (a := Nat.card A - 1) (b := Nat.card (Aᶜ : Set V) - 1)
        (by omega) (by omega)
      rw [show Nat.card A - 1 + (Nat.card (Aᶜ : Set V) - 1) - 1 = n - 3 by omega] at hconv
      have hpow_ge : 2 ≤ 2 ^ (n - 3) :=
        (pow_one 2).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_split : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
        rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
      omega

/-- No graph `G` with `n - 2` bridges ($n \ge 3$) is isomorphic to `subdividedStarGraph n`. -/
theorem not_nonempty_iso_subdividedStarGraph_of_bridgeCount_eq_sub_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n) (hb : bridgeCount G = n - 2) :
    ¬ Nonempty (G ≃g subdividedStarGraph n) := by
  rintro ⟨iso⟩
  have hconn : G.Connected := iso.connected_iff.mpr (isTree_subdividedStarGraph hn3).1
  have hcard : Nat.card V = n := (Nat.card_congr iso.toEquiv).trans (Nat.card_fin n)
  exact bridgeCount_ne_sub_two_of_connected (hcard ▸ hn3) hconn (hcard ▸ hb)

/-- Every simple graph `G` of order `n` ($n \ge 3$) with `n - 2` bridges satisfies
`connectedInducedSubgraphCount G < connectedInducedSubgraphCount (subdividedStarGraph n)`
unconditionally. -/
theorem connectedInducedSubgraphCount_lt_subdividedStarGraph_of_bridgeCount_eq_sub_two
    {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (hn3 : 3 ≤ n) (hn : Nat.card V = n)
    (hb : bridgeCount G = n - 2) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (subdividedStarGraph n) := by
  have hle : connectedInducedSubgraphCount G ≤
      connectedInducedSubgraphCount (starDisjointSingleton n) := by
    by_cases hiso : Nonempty (G ≃g starDisjointSingleton n)
    · obtain ⟨iso⟩ := hiso; exact (connectedInducedSubgraphCount_eq_of_iso iso).le
    · exact (connectedInducedSubgraphCount_lt_starDisjointSingleton_of_bridgeCount_eq_sub_two G
        hn3 hn hb hiso).le
  refine hle.trans_lt ?_
  rw [connectedInducedSubgraphCount_starDisjointSingleton (by omega),
    connectedInducedSubgraphCount_subdividedStarGraph hn3]
  have hp : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
  rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']; omega

end BoundaryRegime

/-! ### Concrete non-degenerate witnesses on `Fin 5` -/

section ConcreteWitnesses

/-- The $5$-vertex simple graph consisting of the $4$-cycle `0-1-2-3-0` and pendant edge `0-4`. -/
def cycleFourLeafFive : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
    s(i, j) = s(3, 0) ∨ s(i, j) = s(0, 4)
  symm := ⟨fun _ j h ↦ by rw [Sym2.eq_swap (a := j)]; exact h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Explicit structure unfolding of `cycleFourLeafFive`. -/
theorem cycleFourLeafFive_def :
    cycleFourLeafFive =
      { Adj := fun i j ↦ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
          s(i, j) = s(3, 0) ∨ s(i, j) = s(0, 4)
        symm := ⟨fun _ j h ↦ by rw [Sym2.eq_swap (a := j)]; exact h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩ } := (rfl)

@[simp, grind =] theorem cycleFourLeafFive_adj {i j : Fin 5} :
    cycleFourLeafFive.Adj i j ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
      s(i, j) = s(3, 0) ∨ s(i, j) = s(0, 4) := .rfl

/-- Decidable adjacency relation on `cycleFourLeafFive`. -/
instance instDecidableRelCycleFourLeafFiveAdj : DecidableRel cycleFourLeafFive.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨
    s(i, j) = s(3, 0) ∨ s(i, j) = s(0, 4)))

/-- `cycleFourLeafFive` is connected. -/
theorem connected_cycleFourLeafFive : cycleFourLeafFive.Connected := by
  have hreach : ∀ i : Fin 5, cycleFourLeafFive.Reachable 0 i := fun i ↦ by
    fin_cases i
    · exact .rfl
    · exact (by decide : cycleFourLeafFive.Adj 0 1).reachable
    · exact (by decide : cycleFourLeafFive.Adj 0 1).reachable.trans
        (by decide : cycleFourLeafFive.Adj 1 2).reachable
    · exact (by decide : cycleFourLeafFive.Adj 0 3).reachable
    · exact (by decide : cycleFourLeafFive.Adj 0 4).reachable
  exact ⟨fun i j ↦ (hreach i).symm.trans (hreach j)⟩

private lemma not_isBridge_cycleFourLeafFive_of_cycle {a b c d : Fin 5}
    (hab : (cycleFourLeafFive.deleteEdges {s(a, d)}).Adj a b)
    (hbc : (cycleFourLeafFive.deleteEdges {s(a, d)}).Adj b c)
    (hcd : (cycleFourLeafFive.deleteEdges {s(a, d)}).Adj c d) :
    ¬ cycleFourLeafFive.IsBridge s(a, d) :=
  fun hbr ↦ isBridge_iff.mp hbr (hab.reachable.trans (hbc.reachable.trans hcd.reachable))

/-- `cycleFourLeafFive` has `1` bridge (the pendant edge `s(0, 4)`). -/
theorem bridgeCount_cycleFourLeafFive : bridgeCount cycleFourLeafFive = 1 := by
  have hset : bridgeSet cycleFourLeafFive = {s(0, 4)} := by
    ext e; rw [Set.mem_singleton_iff]; refine ⟨fun he ↦ ?_, fun heq ↦ ?_⟩
    · induction e with | h i j
      obtain ⟨hadj, hbr⟩ := mk_mem_bridgeSet_iff.mp he
      rcases hadj with h01 | h12 | h23 | h30 | h04
      · exact (not_isBridge_cycleFourLeafFive_of_cycle (b := 3) (c := 2)
          (by rw [deleteEdges_adj]; decide) (by rw [deleteEdges_adj]; decide)
          (by rw [deleteEdges_adj]; decide) (h01 ▸ hbr)).elim
      · exact (not_isBridge_cycleFourLeafFive_of_cycle (b := 0) (c := 3)
          (by rw [deleteEdges_adj]; decide) (by rw [deleteEdges_adj]; decide)
          (by rw [deleteEdges_adj]; decide) (h12 ▸ hbr)).elim
      · exact (not_isBridge_cycleFourLeafFive_of_cycle (b := 1) (c := 0)
          (by rw [deleteEdges_adj]; decide) (by rw [deleteEdges_adj]; decide)
          (by rw [deleteEdges_adj]; decide) (h23 ▸ hbr)).elim
      · exact (not_isBridge_cycleFourLeafFive_of_cycle (b := 2) (c := 1)
          (by rw [deleteEdges_adj]; decide) (by rw [deleteEdges_adj]; decide)
          (by rw [deleteEdges_adj]; decide) (h30 ▸ hbr)).elim
      · exact h04
    · subst heq
      have hp4 : (4 : Fin 5) ∈ pendantVertexSet cycleFourLeafFive := by
        rw [mem_pendantVertexSet_iff_degree_eq_one]; decide
      exact (isPendantEdge_mk_iff.mpr ⟨by decide, .inr hp4⟩).mem_bridgeSet
  rw [bridgeCount_def, hset, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- `cycleFourLeafFive` is not isomorphic to `cliqueStarGraph 5 1`. -/
theorem not_nonempty_iso_cycleFourLeafFive_cliqueStarGraph :
    ¬ Nonempty (cycleFourLeafFive ≃g cliqueStarGraph 5 1) := by
  rintro ⟨e⟩
  have hdeg_cs : (cliqueStarGraph 5 1).degree 0 = 4 := by decide
  have hdeg_le : ∀ v : Fin 5, cycleFourLeafFive.degree v ≤ 3 := by decide
  have heq := e.symm.degree_eq 0; have hle := hdeg_le (e.symm 0); omega

/-- Non-degenerate realization of the $b < n - 2$ bridge-count bound at $n = 5, b = 1$. -/
theorem connectedInducedSubgraphCount_cycleFourLeafFive_lt_cliqueStarGraph :
    connectedInducedSubgraphCount cycleFourLeafFive <
      connectedInducedSubgraphCount (cliqueStarGraph 5 1) :=
  connectedInducedSubgraphCount_lt_cliqueStarGraph_of_connected_of_bridgeCount cycleFourLeafFive
    connected_cycleFourLeafFive (Nat.card_fin 5) bridgeCount_cycleFourLeafFive (.inl (by omega))
    not_nonempty_iso_cycleFourLeafFive_cliqueStarGraph

/-- `subdividedStarGraph 5` ($J_{5, 3}$) is a tree on `5` vertices and has `4` bridges. -/
theorem bridgeCount_subdividedStarGraph_five : bridgeCount (subdividedStarGraph 5) = 4 :=
  bridgeCount_subdividedStarGraph (by omega)

/-- At $n = 5$, `subdividedStarGraph 5` ($J_{5, 3}$) does not have $5 - 2 = 3$ bridges. -/
theorem bridgeCount_subdividedStarGraph_five_ne_three :
    bridgeCount (subdividedStarGraph 5) ≠ 5 - 2 := by
  rw [bridgeCount_subdividedStarGraph_five]; decide

/-- No connected simple graph on `Fin 5` has `3` bridges. -/
theorem not_bridgeCount_eq_three_of_connected_fin_five (G : SimpleGraph (Fin 5))
    (hconn : G.Connected) : bridgeCount G ≠ 3 := by
  have h := bridgeCount_ne_sub_two_of_connected (G := G) (by rw [Nat.card_fin]; omega) hconn
  rwa [Nat.card_fin] at h

/-- The disconnected $5$-vertex forest $P_3 \sqcup K_2$ on `Fin 5` (path `0-1-2` and edge `3-4`). -/
def pathThreeDisjointEdgeFive : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(3, 4)
  symm := ⟨fun _ j h ↦ by rw [Sym2.eq_swap (a := j)]; exact h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Explicit structure unfolding of `pathThreeDisjointEdgeFive`. -/
theorem pathThreeDisjointEdgeFive_def :
    pathThreeDisjointEdgeFive =
      { Adj := fun i j ↦ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(3, 4)
        symm := ⟨fun _ j h ↦ by rw [Sym2.eq_swap (a := j)]; exact h⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩ } := (rfl)

@[simp, grind =] theorem pathThreeDisjointEdgeFive_adj {i j : Fin 5} :
    pathThreeDisjointEdgeFive.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(3, 4) := .rfl

/-- Decidable adjacency relation on `pathThreeDisjointEdgeFive`. -/
instance instDecidableRelPathThreeDisjointEdgeFiveAdj :
    DecidableRel pathThreeDisjointEdgeFive.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(3, 4)))

/-- `pathThreeDisjointEdgeFive` ($P_3 \sqcup K_2$) has `3` bridges. -/
theorem bridgeCount_pathThreeDisjointEdgeFive : bridgeCount pathThreeDisjointEdgeFive = 3 := by
  have hp0 : (0 : Fin 5) ∈ pendantVertexSet pathThreeDisjointEdgeFive :=
    mem_pendantVertexSet_iff_degree_eq_one.mpr (by decide)
  have hp2 : (2 : Fin 5) ∈ pendantVertexSet pathThreeDisjointEdgeFive :=
    mem_pendantVertexSet_iff_degree_eq_one.mpr (by decide)
  have hp3 : (3 : Fin 5) ∈ pendantVertexSet pathThreeDisjointEdgeFive :=
    mem_pendantVertexSet_iff_degree_eq_one.mpr (by decide)
  have hset : bridgeSet pathThreeDisjointEdgeFive = {s(0, 1), s(1, 2), s(3, 4)} := by
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun he ↦ ?_, ?_⟩
    · induction e with | h i j
      exact (mk_mem_bridgeSet_iff.mp he).1
    · rintro (rfl | rfl | rfl)
      · exact (isPendantEdge_mk_iff.mpr ⟨by decide, .inl hp0⟩).mem_bridgeSet
      · exact (isPendantEdge_mk_iff.mpr ⟨by decide, .inr hp2⟩).mem_bridgeSet
      · exact (isPendantEdge_mk_iff.mpr ⟨by decide, .inl hp3⟩).mem_bridgeSet
  rw [bridgeCount_def, hset, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; decide), Set.ncard_singleton]

/-- `pathThreeDisjointEdgeFive` is not isomorphic to `starDisjointSingleton 5`. -/
theorem not_nonempty_iso_pathThreeDisjointEdgeFive_starDisjointSingleton :
    ¬ Nonempty (pathThreeDisjointEdgeFive ≃g starDisjointSingleton 5) := by
  rintro ⟨e⟩
  have hdeg_sd : (starDisjointSingleton 5).degree 0 = 3 := by decide
  have hdeg_le : ∀ v : Fin 5, pathThreeDisjointEdgeFive.degree v ≤ 2 := by decide
  have heq := e.symm.degree_eq 0; have hle := hdeg_le (e.symm 0); omega

/-- At $n = 5, b = 3$, `pathThreeDisjointEdgeFive` satisfies both strict inequalities. -/
theorem connectedInducedSubgraphCount_pathThreeDisjointEdgeFive_lt :
    connectedInducedSubgraphCount pathThreeDisjointEdgeFive <
        connectedInducedSubgraphCount (starDisjointSingleton 5) ∧
      connectedInducedSubgraphCount pathThreeDisjointEdgeFive <
        connectedInducedSubgraphCount (subdividedStarGraph 5) :=
  ⟨connectedInducedSubgraphCount_lt_starDisjointSingleton_of_bridgeCount_eq_sub_two
      pathThreeDisjointEdgeFive (by omega) (Nat.card_fin 5) bridgeCount_pathThreeDisjointEdgeFive
      not_nonempty_iso_pathThreeDisjointEdgeFive_starDisjointSingleton,
    connectedInducedSubgraphCount_lt_subdividedStarGraph_of_bridgeCount_eq_sub_two
      pathThreeDisjointEdgeFive (by omega) (Nat.card_fin 5) bridgeCount_pathThreeDisjointEdgeFive⟩

end ConcreteWitnesses

end Papers.arxiv_2303_01964
