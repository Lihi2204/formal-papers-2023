module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.MonogenicBipartiteSpeed
public import Papers.arxiv_2303_04453.DoubleStarImplicit

import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_04453.PartialCovering

/-!
# Implicit Representations for $F_{t,p}$-Free Bipartite Classes and the Monogenic Speed Dichotomy

This module formalizes the second part of Subsection 4.1 (*$F_{t,p}$-free bipartite graphs*),
together with Theorem 1, of Bogdan Alecu, Vladimir E. Alekseev,
Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph parameters, implicit representations and
factorial properties* (`arXiv:2303.04453`). Double-star partition implicit representations are in
`Papers.arxiv_2303_04453.DoubleStarImplicit`, and Subsection 4.2 (*One-sided forbidden induced
bipartite subgraphs*) is in `Papers.arxiv_2303_04453.ImplicitOneSided`.

All implicit-representation proofs (`lem_ftt_one`, `thm_ftt_zero`, and
`admitsImplicitRepresentation_ftpFree_bipartite`) rely exclusively on standard Lean axioms;
`thm_speed_dichotomy` additionally uses the allowlisted external speed bounds for $P_7$-free and
$S_{1,2,3}$-free bipartite graphs.

## Main declarations

- `Papers.arxiv_2303_04453.lem_ftt_one`, `Papers.arxiv_2303_04453.thm_ftt_zero`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_ftpFree_bipartite`:
  Lemma `\label{lem:ftt-1}`, Theorem `\label{thm:ftt-0}`, and $F_{t,p}$-free bipartite implicit
  representations (`main.tex` lines 738 & 799–867).
- `Papers.arxiv_2303_04453.thm_speed_dichotomy`: Theorem 1 (`\label{thm:speed-dichotomy}`,
  `main.tex` lines 298–307).
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

section FtpImplicitAndSpeedDichotomy

/-- The class of chain graphs is a hereditary graph class. -/
theorem isHereditaryGraphClass_chainGraphClass :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsChainGraph) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e h ↦ e.isChainGraph_iff.mp h, fun _ _ s h ↦ h.induce s⟩

/-- In a connected bipartite graph, two vertices whose distances from a fixed root `v` have equal
parity cannot be adjacent. -/
theorem not_adj_of_conn_bip_dist_mod {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {v x y : V}
    (hmod : G.dist v x % 2 = G.dist v y % 2) : ¬ G.Adj x y := by
  obtain ⟨c⟩ := hbip
  have walk_even : ∀ {a b : V} (w : G.Walk a b), c a = c b ↔ Even w.length := by
    intro a b w; induction w with
    | nil => simp
    | @cons x' y' z' hab rest ih =>
      rw [Walk.length_cons, Nat.even_add_one, ← ih]
      have hne := c.valid hab
      rcases ca : c x' with ⟨va, ha⟩; rcases cb : c y' with ⟨vb, hb⟩
      rcases cz : c z' with ⟨vz, hz⟩
      rw [ca, cb] at hne
      rcases (by omega : va = 0 ∨ va = 1) with rfl | rfl <;>
        rcases (by omega : vb = 0 ∨ vb = 1) with rfl | rfl <;>
        rcases (by omega : vz = 0 ∨ vz = 1) with rfl | rfl <;> simp_all
  obtain ⟨wx, hwx⟩ := (hconn.preconnected v x).exists_walk_length_eq_dist
  obtain ⟨wy, hwy⟩ := (hconn.preconnected v y).exists_walk_length_eq_dist
  intro hadj
  have hcx := walk_even wx; rw [hwx, Nat.even_iff] at hcx
  have hcy := walk_even wy; rw [hwy, Nat.even_iff] at hcy
  have hne := c.valid hadj
  rcases cv : c v with ⟨vv, hvv⟩; rcases cx : c x with ⟨vx, hvx⟩; rcases cy : c y with ⟨vy, hvy⟩
  rw [cv, cx] at hcx; rw [cv, cy] at hcy; rw [cx, cy] at hne
  rcases (by omega : vv = 0 ∨ vv = 1) with rfl | rfl <;>
    rcases (by omega : vx = 0 ∨ vx = 1) with rfl | rfl <;>
    rcases (by omega : vy = 0 ∨ vy = 1) with rfl | rfl <;>
    simp_all

private def leftDegOrBiCodegClass (d : ℕ) : GraphClass :=
  fun ⦃V⦄ K ↦ ∃ L R : Set V, K.IsBipartiteWith L R ∧ L ∪ R = Set.univ ∧
    ∀ x ∈ L, (∃ T : Set V, T.Finite ∧ K.neighborSet x ⊆ T ∧ T.ncard ≤ d) ∨
      (∃ T : Set V, T.Finite ∧ R \ K.neighborSet x ⊆ T ∧ T.ncard ≤ d)

private lemma leftDegOrBiCodegClass_of_finite {V : Type} [Finite V] {K : SimpleGraph V} {d : ℕ}
    {L R : Set V} (hbip : K.IsBipartiteWith L R) (huniv : L ∪ R = Set.univ)
    (hbnd : ∀ x ∈ L, (K.neighborSet x).ncard ≤ d ∨ (R \ K.neighborSet x).ncard ≤ d) :
    leftDegOrBiCodegClass d K :=
  ⟨L, R, hbip, huniv, fun x hx ↦ (hbnd x hx).imp
    (fun h ↦ ⟨_, Set.toFinite _, Set.Subset.rfl, h⟩)
    (fun h ↦ ⟨_, Set.toFinite _, Set.Subset.rfl, h⟩)⟩

private lemma isHereditaryGraphClass_leftDegOrBiCodegClass (d : ℕ) :
    IsHereditaryGraphClass (leftDegOrBiCodegClass d) := by
  have step : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H),
      leftDegOrBiCodegClass d H → leftDegOrBiCodegClass d G := by
    rintro V W G H f ⟨L, R, hbip, huniv, hbnd⟩
    refine ⟨f ⁻¹' L, f ⁻¹' R,
      ⟨hbip.disjoint.preimage f, fun {_ _} hadj ↦ hbip.mem_of_adj (f.map_rel_iff.mpr hadj)⟩,
      by rw [← Set.preimage_union, huniv, Set.preimage_univ], fun x hx ↦ ?_⟩
    rcases hbnd (f x) hx with ⟨T, hT, hsub, hdeg⟩ | ⟨T, hT, hsub, hcodeg⟩
    · refine Or.inl ⟨f ⁻¹' T, hT.preimage f.injective.injOn, fun y hy ↦ hsub (f.map_rel_iff.mpr hy),
        ?_⟩
      rw [← Set.ncard_image_of_injective _ f.injective]
      exact (Set.ncard_le_ncard (Set.image_preimage_subset f T) hT).trans hdeg
    · refine Or.inr ⟨f ⁻¹' T, hT.preimage f.injective.injOn,
        fun y ⟨hyR, hny⟩ ↦ hsub ⟨hyR, mt f.map_rel_iff.mp hny⟩, ?_⟩
      rw [← Set.ncard_image_of_injective _ f.injective]
      exact (Set.ncard_le_ncard (Set.image_preimage_subset f T) hT).trans hcodeg
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e h ↦ step e.symm.toEmbedding h, fun _ _ s h ↦ step (Embedding.induce s) h⟩

private lemma admitsImplicitRepresentation_leftDegOrBiCodegClass (d : ℕ) :
    AdmitsImplicitRepresentation (leftDegOrBiCodegClass d) := by
  refine admitsImplicitRepresentation_of_bipartite_deg_or_biCodegree
    (isHereditaryGraphClass_leftDegOrBiCodegClass d)
    (fun _ _ _ ⟨L, R, hbip, _, _⟩ ↦ hbip.isBipartite) d
    fun V _ _ K ⟨L, R, hbip, huniv, hbnd⟩ ↦ ⟨L, R, hbip, huniv, ?_⟩
  by_cases hL : L.Nonempty
  · obtain ⟨x, hxL⟩ := hL
    refine ⟨x, ?_⟩
    simp only [hxL, ↓reduceIte]
    exact (hbnd x hxL).imp
      (fun ⟨T, hT, hsub, h⟩ ↦ (Set.ncard_le_ncard hsub hT).trans h)
      (fun ⟨T, hT, hsub, h⟩ ↦ (Set.ncard_le_ncard hsub hT).trans h)
  · obtain ⟨y⟩ := ‹Nonempty V›
    have hy_notL : y ∉ L := fun hy ↦ hL ⟨y, hy⟩
    have hemp : K.neighborSet y = ∅ := by
      ext z; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      rcases hbip.mem_of_adj hadj with ⟨hyL, _⟩ | ⟨_, hzL⟩
      exacts [hy_notL hyL, hL ⟨z, hzL⟩]
    exact ⟨y, Or.inl (by simp [hemp])⟩

/-- Any induced subgraph of `G` on `insert c S`, where `S` is an independent set not containing
`c`, is a star graph and therefore a chain graph. -/
theorem isChainGraph_star_subset {V : Type*} {G : SimpleGraph V} {c : V} {S : Set V}
    (hS_ind : G.IsIndepSet S) (hc_not : c ∉ S) :
    (G.induce (insert c S)).IsChainGraph := by
  rw [isChainGraph_iff_exists_isNestedBipartition]
  let U : Set (insert c S : Set V) := {x | x.1 = c}
  let W : Set (insert c S : Set V) := {x | x.1 ∈ S}
  have hdisj : Disjoint U W := Set.disjoint_left.mpr fun x hxU hxW ↦ hc_not (hxU ▸ hxW)
  have huniv : U ∪ W = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Set.mem_insert_iff.mp x.2).imp id id
  have hbip : (G.induce (insert c S)).IsBipartiteWith U W :=
    ⟨hdisj, fun {x y} hadj ↦ by
      rcases Set.mem_insert_iff.mp x.2 with hx | hx <;>
        rcases Set.mem_insert_iff.mp y.2 with hy | hy
      · exact (G.ne_of_adj hadj (hx.trans hy.symm)).elim
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact (hS_ind hx hy (G.ne_of_adj hadj) hadj).elim⟩
  exact ⟨U, W, isNestedBipartition_of_left hbip huniv fun x₁ hx₁ x₂ hx₂ ↦ by
    have heq : x₁ = x₂ := Subtype.ext (hx₁.trans hx₂.symm)
    subst heq; exact Or.inl Set.Subset.rfl⟩

private def fourCoverClass (Z : GraphClass) : GraphClass :=
  fun ⦃V⦄ H ↦ ∃ S : Fin 4 → Set V, (⋃ i, S i) = Set.univ ∧
    (∀ x y, H.Adj x y → ∃ i, x ∈ S i ∧ y ∈ S i) ∧ ∀ i, Z (H.induce (S i))

private lemma isGraphClass_fourCoverClass {Z : GraphClass} (hZ : IsGraphClass Z) :
    IsGraphClass (fourCoverClass Z) := by
  rw [isGraphClass_def]
  rintro V W G H e ⟨S, hcov, hadj, hZS⟩
  refine ⟨fun i ↦ e.symm ⁻¹' S i, by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ],
    fun x y hxy ↦ let ⟨i, hx, hy⟩ := hadj _ _ (e.symm.map_rel_iff.mpr hxy); ⟨i, hx, hy⟩,
    fun i ↦ hZ.of_iso ?_ (hZS i)⟩
  exact
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, by simp [x.2]⟩
          invFun := fun y ↦ ⟨e.symm y.1, y.2⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := e.map_rel_iff }

private lemma admitsImplicitRepresentation_fourCoverClass {Z : GraphClass} (hZ : IsGraphClass Z)
    (hZ_imp : AdmitsImplicitRepresentation Z) :
    AdmitsImplicitRepresentation (fourCoverClass Z) := by
  refine thm_local hZ hZ_imp 4 fun V _ _ H ⟨S, hcov, hadj, hZS⟩ ↦
    ⟨Fin 4, inferInstance, S, fun i ↦ H.induce (S i), ?_, hZS⟩
  rw [isLocallyBoundedCovering_def, isGraphCovering_def, isVertexBoundedFamily_iff_of_finite]
  refine ⟨⟨hcov, fun u v ↦ ⟨fun h ↦ let ⟨i, hu, hv⟩ := hadj u v h; ⟨i, hu, hv, h⟩,
    fun ⟨_, _, _, h⟩ ↦ h⟩⟩, fun v ↦ ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)

private lemma build_f1tt_emb {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {x₀ x₁ c : V} (S₀ S₁ : Set V)
    (hx_ne : x₀ ≠ x₁) (hx_nadj : ¬ G.Adj x₀ x₁)
    (hc0 : G.Adj x₀ c) (hc1 : G.Adj x₁ c)
    (hS0 : S₀ ⊆ G.neighborSet x₀ \ G.neighborSet x₁) (hS0_card : t ≤ S₀.ncard)
    (hS1 : S₁ ⊆ G.neighborSet x₁ \ G.neighborSet x₀) (hS1_card : t ≤ S₁.ncard)
    (hc_not0 : c ∉ S₀) (hc_not1 : c ∉ S₁)
    (hbot_ind : G.IsIndepSet (insert c (S₀ ∪ S₁)))
    [Finite V] : Nonempty (f1tpGraph t t ↪g G) := by
  let e₀ : Fin t ↪ S₀ :=
    (Fin.castLEEmb ((Nat.card_coe_set_eq S₀).symm ▸ hS0_card)).trans
      (Finite.equivFin S₀).symm.toEmbedding
  let e₁ : Fin t ↪ S₁ :=
    (Fin.castLEEmb ((Nat.card_coe_set_eq S₁).symm ▸ hS1_card)).trans
      (Finite.equivFin S₁).symm.toEmbedding
  let topF : Fin 2 → V := fun a ↦ if a = 0 then x₀ else x₁
  let botF : Fin t ⊕ Fin t ⊕ Unit → V := fun
    | .inl i => (e₀ i).1
    | .inr (.inl j) => (e₁ j).1
    | .inr (.inr ()) => c
  have hbot_mem : ∀ b, botF b ∈ insert c (S₀ ∪ S₁) := by
    rintro (i | j | ⟨⟩)
    · exact Or.inr (Or.inl (e₀ i).2)
    · exact Or.inr (Or.inr (e₁ j).2)
    · exact Or.inl rfl
  have htop_not_bot : ∀ a b, topF a ≠ botF b := fun a b heq ↦ by
    have hadj : G.Adj (topF a) c := by fin_cases a <;> simpa [topF]
    rw [heq] at hadj
    exact hbot_ind (hbot_mem b) (Or.inl rfl) (G.ne_of_adj hadj) hadj
  have hbot_inj : Function.Injective botF := by
    rintro (i₁ | j₁ | ⟨⟩) (i₂ | j₂ | ⟨⟩) heq <;> dsimp [botF] at heq
    · exact congrArg Sum.inl (e₀.injective (Subtype.ext heq))
    · exact ((hS0 (e₀ i₁).2).2 (heq ▸ (hS1 (e₁ j₂).2).1)).elim
    · exact (hc_not0 (heq ▸ (e₀ i₁).2)).elim
    · exact ((hS0 (e₀ i₂).2).2 (heq.symm ▸ (hS1 (e₁ j₁).2).1)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (e₁.injective (Subtype.ext heq))
    · exact (hc_not1 (heq ▸ (e₁ j₁).2)).elim
    · exact (hc_not0 (heq.symm ▸ (e₀ i₂).2)).elim
    · exact (hc_not1 (heq.symm ▸ (e₁ j₂).2)).elim
    · rfl
  let g : Fin 2 ⊕ (Fin t ⊕ Fin t ⊕ Unit) → V := Sum.elim topF botF
  have hginj : Function.Injective g := by
    rintro (a₁ | b₁) (a₂ | b₂) heq <;> dsimp [g] at heq
    · refine congrArg Sum.inl ?_
      fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] at heq <;>
        first | rfl | exact (hx_ne heq).elim | exact (hx_ne heq.symm).elim
    · exact (htop_not_bot a₁ b₂ heq).elim
    · exact (htop_not_bot a₂ b₁ heq.symm).elim
    · exact congrArg Sum.inr (hbot_inj heq)
  refine ⟨⟨⟨g, hginj⟩, fun {p₁ p₂} ↦ ?_⟩⟩
  change G.Adj (g p₁) (g p₂) ↔ (f1tpGraph t t).Adj p₁ p₂
  have cross : ∀ a b, G.Adj (topF a) (botF b) ↔ (f1tpBipartite t t).Adj a b := fun a b ↦ by
    fin_cases a <;> rcases b with i | j | ⟨⟩ <;> dsimp [topF, botF]
    · exact iff_of_true (hS0 (e₀ i).2).1 (by simp)
    · exact iff_of_false (hS1 (e₁ j).2).2 (by simp)
    · exact iff_of_true hc0 (by simp)
    · exact iff_of_false (hS0 (e₀ i).2).2 (by simp)
    · exact iff_of_true (hS1 (e₁ j).2).1 (by simp)
    · exact iff_of_true hc1 (by simp)
  rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂ <;> dsimp [g]
  · simp only [not_f1tpGraph_adj_inl_inl, iff_false]
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] <;>
      simp [hx_nadj, show ¬ G.Adj x₁ x₀ from mt (G.adj_comm _ _).mp hx_nadj]
  · rw [f1tpGraph_adj_inl_inr, cross]
  · rw [f1tpGraph_adj_inr_inl, G.adj_comm, cross]
  · simp only [not_f1tpGraph_adj_inr_inr, iff_false]
    exact fun had ↦ hbot_ind (hbot_mem b₁) (hbot_mem b₂) (G.ne_of_adj had) had

private lemma build_ftt_emb {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {x₀ x₁ c y : V} (S₀ S₁ : Set V)
    (hx_ne : x₀ ≠ x₁) (hx_nadj : ¬ G.Adj x₀ x₁)
    (hc0 : G.Adj x₀ c) (hc1 : G.Adj x₁ c)
    (hy0 : ¬ G.Adj x₀ y) (hy1 : ¬ G.Adj x₁ y) (hcy : c ≠ y)
    (hS0 : S₀ ⊆ G.neighborSet x₀ \ G.neighborSet x₁) (hS0_card : t ≤ S₀.ncard)
    (hS1 : S₁ ⊆ G.neighborSet x₁ \ G.neighborSet x₀) (hS1_card : t ≤ S₁.ncard)
    (hc_not0 : c ∉ S₀) (hc_not1 : c ∉ S₁) (hy_not0 : y ∉ S₀) (hy_not1 : y ∉ S₁)
    (hbot_ind : G.IsIndepSet (insert c (insert y (S₀ ∪ S₁))))
    [Finite V] : Nonempty (ftpGraph t t ↪g G) := by
  let e₀ : Fin t ↪ S₀ :=
    (Fin.castLEEmb ((Nat.card_coe_set_eq S₀).symm ▸ hS0_card)).trans
      (Finite.equivFin S₀).symm.toEmbedding
  let e₁ : Fin t ↪ S₁ :=
    (Fin.castLEEmb ((Nat.card_coe_set_eq S₁).symm ▸ hS1_card)).trans
      (Finite.equivFin S₁).symm.toEmbedding
  let topF : Fin 2 → V := fun a ↦ if a = 0 then x₀ else x₁
  let botF : Fin t ⊕ Fin t ⊕ Bool → V := fun
    | .inl i => (e₀ i).1
    | .inr (.inl j) => (e₁ j).1
    | .inr (.inr true) => c
    | .inr (.inr false) => y
  have hbot_mem : ∀ b, botF b ∈ insert c (insert y (S₀ ∪ S₁)) := by
    rintro (i | j | b)
    · exact Or.inr (Or.inr (Or.inl (e₀ i).2))
    · exact Or.inr (Or.inr (Or.inr (e₁ j).2))
    · cases b <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
  have htop_not_bot : ∀ a b, topF a ≠ botF b := fun a b heq ↦ by
    have hadj : G.Adj (topF a) c := by fin_cases a <;> simpa [topF]
    rw [heq] at hadj
    exact hbot_ind (hbot_mem b) (Or.inl rfl) (G.ne_of_adj hadj) hadj
  have hbot_inj : Function.Injective botF := by
    rintro (i₁ | j₁ | (_ | _)) (i₂ | j₂ | (_ | _)) heq <;> dsimp [botF] at heq
    · exact congrArg Sum.inl (e₀.injective (Subtype.ext heq))
    · exact ((hS0 (e₀ i₁).2).2 (heq ▸ (hS1 (e₁ j₂).2).1)).elim
    · exact (hy_not0 (heq ▸ (e₀ i₁).2)).elim
    · exact (hc_not0 (heq ▸ (e₀ i₁).2)).elim
    · exact ((hS0 (e₀ i₂).2).2 (heq.symm ▸ (hS1 (e₁ j₁).2).1)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (e₁.injective (Subtype.ext heq))
    · exact (hy_not1 (heq ▸ (e₁ j₁).2)).elim
    · exact (hc_not1 (heq ▸ (e₁ j₁).2)).elim
    · exact (hy_not0 (heq.symm ▸ (e₀ i₂).2)).elim
    · exact (hy_not1 (heq.symm ▸ (e₁ j₂).2)).elim
    · rfl
    · exact (hcy heq.symm).elim
    · exact (hc_not0 (heq.symm ▸ (e₀ i₂).2)).elim
    · exact (hc_not1 (heq.symm ▸ (e₁ j₂).2)).elim
    · exact (hcy heq).elim
    · rfl
  let g : Fin 2 ⊕ (Fin t ⊕ Fin t ⊕ Bool) → V := Sum.elim topF botF
  have hginj : Function.Injective g := by
    rintro (a₁ | b₁) (a₂ | b₂) heq <;> dsimp [g] at heq
    · refine congrArg Sum.inl ?_
      fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] at heq <;>
        first | rfl | exact (hx_ne heq).elim | exact (hx_ne heq.symm).elim
    · exact (htop_not_bot a₁ b₂ heq).elim
    · exact (htop_not_bot a₂ b₁ heq.symm).elim
    · exact congrArg Sum.inr (hbot_inj heq)
  refine ⟨⟨⟨g, hginj⟩, fun {p₁ p₂} ↦ ?_⟩⟩
  change G.Adj (g p₁) (g p₂) ↔ (ftpGraph t t).Adj p₁ p₂
  have cross : ∀ a b, G.Adj (topF a) (botF b) ↔ (ftpBipartite t t).Adj a b := fun a b ↦ by
    fin_cases a <;> rcases b with i | j | (_ | _) <;> dsimp [topF, botF]
    · exact iff_of_true (hS0 (e₀ i).2).1 (by simp)
    · exact iff_of_false (hS1 (e₁ j).2).2 (by simp)
    · exact iff_of_false hy0 (by simp)
    · exact iff_of_true hc0 (by simp)
    · exact iff_of_false (hS0 (e₀ i).2).2 (by simp)
    · exact iff_of_true (hS1 (e₁ j).2).1 (by simp)
    · exact iff_of_false hy1 (by simp)
    · exact iff_of_true hc1 (by simp)
  rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂ <;> dsimp [g]
  · simp only [not_ftpGraph_adj_inl_inl, iff_false]
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] <;>
      simp [hx_nadj, show ¬ G.Adj x₁ x₀ from mt (G.adj_comm _ _).mp hx_nadj]
  · rw [ftpGraph_adj_inl_inr, cross]
  · rw [ftpGraph_adj_inr_inl, G.adj_comm, cross]
  · simp only [not_ftpGraph_adj_inr_inr, iff_false]
    exact fun had ↦ hbot_ind (hbot_mem b₁) (hbot_mem b₂) (G.ne_of_adj had) had

private lemma isHereditaryGraphClass_bip_free {W : Type*} (H : SimpleGraph W) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e ⟨⟨c⟩, hf⟩ ↦ ⟨⟨c.comp e.symm.toEmbedding.toHom⟩,
      (Iso.isInducedSubgraphFree_iff_left e H).mp hf⟩,
    fun _ _ s ⟨⟨c⟩, hf⟩ ↦ ⟨⟨c.comp (Embedding.induce s).toHom⟩, hf.induce s⟩⟩

private lemma fourCoverClass_ball_two {V : Type} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (v : V)
    {Z : GraphClass} (hZ : IsGraphClass Z)
    (hZ_chain : ∀ ⦃W : Type⦄ (H : SimpleGraph W), H.IsChainGraph → Z H)
    (hp2 : ∀ u ∈ {z | G.dist v z = 1},
      (∀ z ∈ {z | G.dist v z = 1},
        (G.neighborSet z ∩ {w | G.dist v w = 2}).ncard ≤
          (G.neighborSet u ∩ {w | G.dist v w = 2}).ncard) →
      Z (G.induce (({z | G.dist v z = 1} \ {u}) ∪
          ({w | G.dist v w = 2} \ (G.neighborSet u ∩ {w | G.dist v w = 2})))) ∧
      Z (G.induce (({z | G.dist v z = 1} \ {u}) ∪
          (G.neighborSet u ∩ {w | G.dist v w = 2})))) :
    fourCoverClass Z (G.induce {z | G.dist v z ≤ 2}) := by
  classical
  have hEven_ind : G.IsIndepSet {z | G.dist v z % 2 = 0} := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  have hOdd_ind : G.IsIndepSet {z | G.dist v z % 2 = 1} := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  let V₁ : Set V := {z | G.dist v z = 1}
  let V₂ : Set V := {z | G.dist v z = 2}
  let A : Set V := {z | G.dist v z ≤ 2}
  by_cases hV₁_ne : V₁.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hV₁_ne
    obtain ⟨u, huF, hu_max⟩ := Finset.exists_max_image (Set.toFinite V₁).toFinset
      (fun z ↦ (G.neighborSet z ∩ V₂).ncard) ⟨u₀, (Set.Finite.mem_toFinset _).mpr hu₀⟩
    have huV₁ : u ∈ V₁ := (Set.Finite.mem_toFinset _).mp huF
    let U : Set V := G.neighborSet u ∩ V₂
    let W : Set V := V₂ \ U
    let V₁' : Set V := V₁ \ {u}
    let T : Fin 4 → Set V := ![insert v V₁, insert u U, V₁' ∪ W, V₁' ∪ U]
    have hT_sub : ∀ i, T i ⊆ A := by
      intro i; fin_cases i <;> intro z hz
      · rcases hz with rfl | hz1
        · simp [A]
        · simp only [V₁, A, Set.mem_ofPred_eq] at hz1 ⊢; omega
      · rcases hz with rfl | ⟨_, hz2⟩
        · simp only [V₁, A, Set.mem_ofPred_eq] at huV₁ ⊢; omega
        · simp only [V₂, A, Set.mem_ofPred_eq] at hz2 ⊢; omega
      · rcases hz with ⟨hz1, _⟩ | ⟨hz2, _⟩
        · simp only [V₁, A, Set.mem_ofPred_eq] at hz1 ⊢; omega
        · simp only [V₂, A, Set.mem_ofPred_eq] at hz2 ⊢; omega
      · rcases hz with ⟨hz1, _⟩ | ⟨_, hz2⟩
        · simp only [V₁, A, Set.mem_ofPred_eq] at hz1 ⊢; omega
        · simp only [V₂, A, Set.mem_ofPred_eq] at hz2 ⊢; omega
    let S : Fin 4 → Set A := fun i ↦ {x | x.1 ∈ T i}
    refine ⟨S, ?_, ?_, fun i ↦ ?_⟩
    · ext ⟨z, hzA⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S]
      dsimp [A] at hzA
      rcases (by omega : G.dist v z = 0 ∨ G.dist v z = 1 ∨ G.dist v z = 2) with h0 | h1 | h2
      · obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
        exact ⟨0, Or.inl (Walk.eq_of_length_eq_zero (hpz.trans h0)).symm⟩
      · exact ⟨0, Or.inr h1⟩
      · by_cases hzu : z ∈ U
        · exact ⟨1, Or.inr hzu⟩
        · exact ⟨2, Or.inr ⟨h2, hzu⟩⟩
    · rintro ⟨x, hxA⟩ ⟨y, hyA⟩ hxy
      change G.Adj x y at hxy; dsimp [A] at hxA hyA
      rcases (by omega : G.dist v x = 0 ∨ G.dist v x = 1 ∨ G.dist v x = 2)
          with hx0 | hx1 | hx2 <;>
        rcases (by omega : G.dist v y = 0 ∨ G.dist v y = 1 ∨ G.dist v y = 2)
          with hy0 | hy1 | hy2
      · exact (hEven_ind (by simp [hx0]) (by simp [hy0]) (G.ne_of_adj hxy) hxy).elim
      · obtain ⟨px, hpx⟩ := (hconn.preconnected v x).exists_walk_length_eq_dist
        exact ⟨0, Or.inl (Walk.eq_of_length_eq_zero (hpx.trans hx0)).symm, Or.inr hy1⟩
      · obtain ⟨px, hpx⟩ := (hconn.preconnected v x).exists_walk_length_eq_dist
        have hxv := (Walk.eq_of_length_eq_zero (hpx.trans hx0)).symm
        subst hxv; have := G.dist_eq_one_iff_adj.mpr hxy; omega
      · obtain ⟨py, hpy⟩ := (hconn.preconnected v y).exists_walk_length_eq_dist
        exact ⟨0, Or.inr hx1, Or.inl (Walk.eq_of_length_eq_zero (hpy.trans hy0)).symm⟩
      · exact (hOdd_ind (by simp [hx1]) (by simp [hy1]) (G.ne_of_adj hxy) hxy).elim
      · by_cases hxu : x = u
        · subst hxu; exact ⟨1, Or.inl rfl, Or.inr ⟨hxy, hy2⟩⟩
        · by_cases hyu : y ∈ U
          · exact ⟨3, Or.inl ⟨hx1, hxu⟩, Or.inr hyu⟩
          · exact ⟨2, Or.inl ⟨hx1, hxu⟩, Or.inr ⟨hy2, hyu⟩⟩
      · obtain ⟨py, hpy⟩ := (hconn.preconnected v y).exists_walk_length_eq_dist
        have hyv := (Walk.eq_of_length_eq_zero (hpy.trans hy0)).symm
        subst hyv; have := G.dist_eq_one_iff_adj.mpr hxy.symm; omega
      · by_cases hyu : y = u
        · subst hyu; exact ⟨1, Or.inr ⟨hxy.symm, hx2⟩, Or.inl rfl⟩
        · by_cases hxu : x ∈ U
          · exact ⟨3, Or.inr hxu, Or.inl ⟨hy1, hyu⟩⟩
          · exact ⟨2, Or.inr ⟨hx2, hxu⟩, Or.inl ⟨hy1, hyu⟩⟩
      · exact (hEven_ind (by simp [hx2]) (by simp [hy2]) (G.ne_of_adj hxy) hxy).elim
    · have iso_piece : Nonempty ((G.induce A).induce (S i) ≃g G.induce (T i)) :=
        ⟨{ toEquiv :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, hT_sub i y.2⟩, y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
           map_rel_iff' := Iff.rfl }⟩
      obtain ⟨e_i⟩ := iso_piece
      refine hZ.of_iso e_i.symm ?_
      have ⟨h2, h3⟩ := hp2 u huV₁ fun z hz ↦ hu_max z ((Set.Finite.mem_toFinset _).mpr hz)
      fin_cases i
      · exact hZ_chain _ (isChainGraph_star_subset
          (hOdd_ind.mono fun _ hz ↦ by simp only [V₁, Set.mem_ofPred_eq] at hz ⊢; omega)
          (by simp [V₁]))
      · exact hZ_chain _ (isChainGraph_star_subset
          (hEven_ind.mono fun _ hz ↦ by
            simp only [U, V₂, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢; omega)
          (by simp only [U, V₂, V₁, Set.mem_inter_iff, Set.mem_ofPred_eq] at huV₁ ⊢; omega))
      · exact h2
      · exact h3
  · have hA_eq : A = {v} := by
      ext z; simp only [A, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ ?_, fun h ↦ by subst h; simp⟩
      by_contra hne
      obtain ⟨pz, _⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
      rcases pz with _ | @⟨_, y₁, _, hvy₁, _⟩
      · exact hne rfl
      · exact hV₁_ne ⟨y₁, G.dist_eq_one_iff_adj.mpr hvy₁⟩
    refine ⟨fun _ ↦ Set.univ, by ext x; simp, fun _ _ _ ↦ ⟨0, trivial, trivial⟩,
      fun _ ↦ hZ_chain _ ?_⟩
    rw [isChainGraph_iff_exists_isNestedBipartition]
    refine ⟨Set.univ, ∅, isNestedBipartition_of_left
      ⟨Set.disjoint_empty _, fun {x y} hadj ↦ ?_⟩ (by simp) fun x _ y _ ↦ ?_⟩
    · have hxv : x.1.1 = v := Set.mem_singleton_iff.mp (hA_eq ▸ x.1.2)
      have hyv : y.1.1 = v := Set.mem_singleton_iff.mp (hA_eq ▸ y.1.2)
      exact (G.ne_of_adj hadj (hxv.trans hyv.symm)).elim
    · have hxv : x.1.1 = v := Set.mem_singleton_iff.mp (hA_eq ▸ x.1.2)
      have hyv : y.1.1 = v := Set.mem_singleton_iff.mp (hA_eq ▸ y.1.2)
      have : x = y := Subtype.ext (Subtype.ext (hxv.trans hyv.symm))
      subst this; exact Or.inl Set.Subset.rfl

private lemma isBipartiteWith_even_odd_dist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (v : V) :
    G.IsBipartiteWith {z | G.dist v z % 2 = 0} {z | G.dist v z % 2 = 1} :=
  ⟨Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    simp only [Set.mem_ofPred_eq] at h0 h1; omega,
   fun {x y} hadj ↦ by
    by_cases hx : G.dist v x % 2 = 0
    · refine Or.inl ⟨hx, ?_⟩
      by_contra hy
      have hy0 : G.dist v y % 2 = 0 := by simp only [Set.mem_ofPred_eq] at hy; omega
      exact not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy0.symm) hadj
    · have hx1 : G.dist v x % 2 = 1 := by omega
      refine Or.inr ⟨hx1, ?_⟩
      by_contra hy
      have hy1 : G.dist v y % 2 = 1 := by simp only [Set.mem_ofPred_eq] at hy; omega
      exact not_adj_of_conn_bip_dist_mod hconn hbip (hx1.trans hy1.symm) hadj⟩

private lemma partial_bip_ball_two {V : Type} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (v : V) {Y : GraphClass} {d : ℕ}
    (hYA : Y (G.induce {z | G.dist v z ≤ 2}))
    (hdist2 : ∀ z, G.dist v z = 2 →
      (G.neighborSet z ∩ {w | G.dist v w = 3}).ncard ≤ d ∨
        ({w | 2 < G.dist v w ∧ G.dist v w % 2 = 1} \ G.neighborSet z).ncard ≤ d) :
    ∃ U W A B₁ B₂ : Set V,
      G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧ A.Nonempty ∧
      Disjoint A B₁ ∧ Disjoint A B₂ ∧ Disjoint B₁ B₂ ∧ A ∪ (B₁ ∪ B₂) = Set.univ ∧
      Y (G.induce A) ∧ (∀ x ∈ B₁, ∀ y ∈ B₂, ¬ G.Adj x y) ∧
      ∀ z ∈ A,
        (let B₁' := @ite _ (z ∈ U) (Classical.propDecidable _) (B₁ ∩ W) (B₁ ∩ U)
         let B₂' := @ite _ (z ∈ U) (Classical.propDecidable _) (B₂ ∩ W) (B₂ ∩ U)
         ((G.neighborSet z ∩ B₁').ncard ≤ d ∨ (B₁' \ G.neighborSet z).ncard ≤ d) ∧
         ((G.neighborSet z ∩ B₂').ncard ≤ d ∨ (B₂' \ G.neighborSet z).ncard ≤ d)) := by
  classical
  let EvenP : Set V := {z | G.dist v z % 2 = 0}
  let OddP : Set V := {z | G.dist v z % 2 = 1}
  have hbipEO : G.IsBipartiteWith EvenP OddP := isBipartiteWith_even_odd_dist hconn hbip v
  have hunivEO : EvenP ∪ OddP = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (by omega : G.dist v z % 2 = 0 ∨ G.dist v z % 2 = 1)
  let A : Set V := {z | G.dist v z ≤ 2}
  let B₁ : Set V := Aᶜ
  refine ⟨EvenP, OddP, A, B₁, ∅, hbipEO, hunivEO, ⟨v, by simp [A]⟩, disjoint_compl_right,
    Set.disjoint_empty A, Set.disjoint_empty B₁, by simp [B₁], hYA,
    fun _ _ _ hy ↦ hy.elim, fun z hzA ↦ ⟨?_, Or.inl (by by_cases hzE : z ∈ EvenP <;> simp [hzE])⟩⟩
  simp only [A, Set.mem_ofPred_eq] at hzA
  rcases (by omega : G.dist v z = 0 ∨ G.dist v z = 1 ∨ G.dist v z = 2) with hz0 | hz1 | hz2
  · refine Or.inl ((Set.ncard_le_ncard (t := (∅ : Set V)) ?_).trans (by simp))
    rintro w ⟨hzw, hw⟩
    obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
    have hzv := (Walk.eq_of_length_eq_zero (hpz.trans hz0)).symm; subst hzv
    have hdw : G.dist z w = 1 := G.dist_eq_one_iff_adj.mpr hzw
    by_cases hE : z ∈ EvenP <;> simp only [hE, ↓reduceIte, Set.mem_inter_iff, B₁, A,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hw <;> omega
  · refine Or.inl ((Set.ncard_le_ncard (t := (∅ : Set V)) ?_).trans (by simp))
    rintro w ⟨hzw, hw⟩
    have hzw' : G.Adj z w := hzw
    obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
    have hle2 : G.dist v w ≤ 2 :=
      (G.dist_le (pz.concat hzw')).trans (by rw [Walk.length_concat, hpz, hz1])
    by_cases hE : z ∈ EvenP <;> simp only [hE, ↓reduceIte, Set.mem_inter_iff, B₁, A,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hw <;> omega
  · have hzE : z ∈ EvenP := by simp [EvenP, hz2]
    simp only [hzE, ↓reduceIte]
    have heq_V₃ : G.neighborSet z ∩ (B₁ ∩ OddP) =
        G.neighborSet z ∩ {w | G.dist v w = 3} := by
      ext w; simp only [Set.mem_inter_iff, mem_neighborSet, B₁, A, Set.mem_compl_iff,
        Set.mem_ofPred_eq, OddP]
      refine ⟨fun ⟨hzw, hw3, hodd⟩ ↦ ⟨hzw, ?_⟩, fun ⟨hzw, hw3⟩ ↦ ⟨hzw, by omega, by omega⟩⟩
      obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
      have hle3 : G.dist v w ≤ 3 :=
        (G.dist_le (pz.concat hzw)).trans (by rw [Walk.length_concat, hpz, hz2])
      omega
    have heq_BO : B₁ ∩ OddP = {w | 2 < G.dist v w ∧ G.dist v w % 2 = 1} := by
      ext w; simp only [Set.mem_inter_iff, B₁, A, Set.mem_compl_iff, Set.mem_ofPred_eq, OddP]
      omega
    rw [heq_V₃, heq_BO]
    exact hdist2 z hz2

private lemma lem_ftt_one_of_pos {t : ℕ} (ht : 1 ≤ t) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (f1tpGraph t t)) := by
  let ChainC : GraphClass := fun ⦃_⦄ H ↦ H.IsChainGraph
  let Z : GraphClass :=
    (ChainC.union (leftDegOrBiCodegClass (t - 1))).union (unbalancedDoubleStarFreeClass t)
  have hZ : IsGraphClass Z :=
    (isHereditaryGraphClass_chainGraphClass.isGraphClass.union
      (isHereditaryGraphClass_leftDegOrBiCodegClass (t - 1)).isGraphClass).union
      (isHereditaryGraphClass_unbalancedDoubleStarFreeClass t).isGraphClass
  have hZ_imp : AdmitsImplicitRepresentation Z :=
    (admitsImplicitRepresentation_chainGraphClass.union
      (admitsImplicitRepresentation_leftDegOrBiCodegClass (t - 1))).union (cor_two_stars t)
  refine thm_partial_bip_connected (isHereditaryGraphClass_bip_free (f1tpGraph t t))
    (fun _ _ _ h ↦ h.1) (isGraphClass_fourCoverClass hZ)
    (admitsImplicitRepresentation_fourCoverClass hZ hZ_imp) (t - 1)
    fun V _ G ⟨hbip, hfree⟩ hconn ↦ ?_
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Set.toFinite (Set.univ : Set V)).toFinset
    (fun x ↦ (G.neighborSet x).ncard) ⟨v₀, by simp⟩
  let EvenP : Set V := {z | G.dist v z % 2 = 0}
  let OddP : Set V := {z | G.dist v z % 2 = 1}
  have hEven_ind : G.IsIndepSet EvenP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  have hOdd_ind : G.IsIndepSet OddP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  let V₁ : Set V := {z | G.dist v z = 1}
  let V₂ : Set V := {z | G.dist v z = 2}
  let V₃ : Set V := {z | G.dist v z = 3}
  have hV₁_ind : G.IsIndepSet V₁ := hOdd_ind.mono fun _ hz ↦ by
    simp only [OddP, V₁, Set.mem_ofPred_eq] at hz ⊢; omega
  have hV₂_ind : G.IsIndepSet V₂ := hEven_ind.mono fun _ hz ↦ by
    simp only [EvenP, V₂, Set.mem_ofPred_eq] at hz ⊢; omega
  have hV₁_eq_nb : V₁ = G.neighborSet v := by ext z; exact G.dist_eq_one_iff_adj
  refine partial_bip_ball_two hconn hbip v
    (fourCoverClass_ball_two hconn hbip v hZ
      (fun _ _ h ↦ (GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inl h))))
      fun u huV₁ hu_max ↦ ?_)
    fun z hz2 ↦ Or.inl ?_
  · let U : Set V := G.neighborSet u ∩ V₂
    let W : Set V := V₂ \ U
    let V₁' : Set V := V₁ \ {u}
    refine ⟨(GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inr ?_))),
      (GraphClass.union_apply _ _ _).mpr (Or.inr ?_)⟩
    · let L : Set (V₁' ∪ W : Set V) := {x | x.1 ∈ V₁'}
      let R : Set (V₁' ∪ W : Set V) := {x | x.1 ∈ W}
      have hd : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
        have h1 : G.dist v x.1 = 1 := hxL.1; have h2 : G.dist v x.1 = 2 := hxR.1; omega
      have hbipLR : (G.induce (V₁' ∪ W)).IsBipartiteWith L R :=
        ⟨hd, fun {x y} hadj ↦ by
          rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
          · exact (hV₁_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact (hV₂_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim⟩
      refine leftDegOrBiCodegClass_of_finite hbipLR (Set.eq_univ_of_forall fun x ↦ x.2)
        fun x hxL ↦ Or.inl ?_
      have himg : Subtype.val '' (G.induce (V₁' ∪ W)).neighborSet x =
          G.neighborSet x.1 ∩ W := by
        ext z; simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff]
        refine ⟨fun ⟨y, hxy, hyz⟩ ↦ hyz ▸ ⟨hxy, ?_⟩,
          fun ⟨hxz, hzW⟩ ↦ ⟨⟨z, Or.inr hzW⟩, hxz, rfl⟩⟩
        rcases y.2 with hy1 | hyW
        · exact (hV₁_ind hxL.1 hy1.1 (G.ne_of_adj hxy) hxy).elim
        · exact hyW
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      by_contra! hgt
      have hx_le_u : (G.neighborSet x.1 ∩ V₂).ncard ≤ U.ncard := hu_max x.1 hxL.1
      have hpart_x : (G.neighborSet x.1 ∩ U).ncard + (G.neighborSet x.1 ∩ W).ncard =
          (G.neighborSet x.1 ∩ V₂).ncard := by
        have hun : (G.neighborSet x.1 ∩ U) ∪ (G.neighborSet x.1 ∩ W) =
            G.neighborSet x.1 ∩ V₂ := by
          ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, U, W]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩),
            fun ⟨h1, h2⟩ ↦ if hzu : G.Adj u z then Or.inl ⟨h1, hzu, h2⟩
              else Or.inr ⟨h1, h2, fun h ↦ hzu h.1⟩⟩
        have hdisj_UW : Disjoint (G.neighborSet x.1 ∩ U) (G.neighborSet x.1 ∩ W) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ (h2.2 : _ ∈ V₂ \ U).2 h1.2
        rw [← hun, Set.ncard_union_eq hdisj_UW (Set.toFinite _) (Set.toFinite _)]
      have hpart_U := Set.ncard_inter_add_ncard_sdiff_eq_ncard U (G.neighborSet x.1)
      have hcomm : (U ∩ G.neighborSet x.1).ncard = (G.neighborSet x.1 ∩ U).ncard := by
        rw [Set.inter_comm]
      have hU_diff : t ≤ (U \ G.neighborSet x.1).ncard := by omega
      have hux_ne : u ≠ x.1 := fun h ↦ hxL.2 (Set.mem_singleton_iff.mpr h.symm)
      obtain ⟨emb⟩ := build_f1tt_emb (G := G) (t := t)
        (U \ G.neighborSet x.1) (G.neighborSet x.1 ∩ W) hux_ne
        (hV₁_ind huV₁ hxL.1 hux_ne)
        (G.dist_eq_one_iff_adj.mp huV₁).symm (G.dist_eq_one_iff_adj.mp hxL.1).symm
        (fun z hz ↦ ⟨hz.1.1, hz.2⟩) hU_diff
        (fun z hz ↦ ⟨hz.1, fun huz ↦ (hz.2 : z ∈ V₂ \ U).2 ⟨huz, (hz.2 : z ∈ V₂ \ U).1⟩⟩)
        (by omega)
        (fun hvU ↦ by have h2 : G.dist v v = 2 := hvU.1.2; simp at h2)
        (fun hvW ↦ by have h2 : G.dist v v = 2 := (hvW.2 : v ∈ V₂ \ U).1; simp at h2)
        (hEven_ind.mono fun z hz ↦ by
          rcases hz with rfl | (hz0 | hz1)
          · simp [EvenP]
          · have h2 : G.dist v z = 2 := hz0.1.2; simp [EvenP, h2]
          · have h2 : G.dist v z = 2 := (hz1.2 : z ∈ V₂ \ U).1; simp [EvenP, h2])
      exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
    · let L : Set (V₁' ∪ U : Set V) := {x | x.1 ∈ V₁'}
      let R : Set (V₁' ∪ U : Set V) := {x | x.1 ∈ U}
      have hd : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
        have h1 : G.dist v x.1 = 1 := hxL.1; have h2 : G.dist v x.1 = 2 := hxR.2; omega
      have hbipLR : (G.induce (V₁' ∪ U)).IsBipartiteWith L R :=
        ⟨hd, fun {x y} hadj ↦ by
          rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
          · exact (hV₁_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact (hV₂_ind hx.2 hy.2 (G.ne_of_adj hadj) hadj).elim⟩
      rw [unbalancedDoubleStarFreeClass_apply]
      refine ⟨L, R, hbipLR, Set.eq_univ_of_forall (fun x ↦ x.2), ?_⟩
      rw [BipartiteGraph.isUnbalancedDoubleStarFree_iff,
        BipartiteGraph.isInducedSubgraphFree_nLambda_two_iff ht,
        BipartiteGraph.isInducedSubgraphFree_nUpsilon_two_iff ht]
      refine ⟨fun a₁ a₂ ↦ ?_, fun b₁ b₂ ↦ ?_⟩
      · by_contra! hle
        have ha_ne : a₁.1.1 ≠ a₂.1.1 := fun heq ↦ by
          have : a₁ = a₂ := Subtype.ext (Subtype.ext heq)
          subst this; simp at hle; omega
        let S₀ : Set V := Subtype.val '' (Subtype.val ''
          ((BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).topNeighborSet a₁ \
           (BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).topNeighborSet a₂))
        let S₁ : Set V := Subtype.val '' (Subtype.val ''
          ((BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).topNeighborSet a₂ \
           (BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).topNeighborSet a₁))
        have hS₀_card : t ≤ S₀.ncard := by
          dsimp only [S₀]
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Subtype.val_injective]
          exact hle.1
        have hS₁_card : t ≤ S₁.ncard := by
          dsimp only [S₁]
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Subtype.val_injective]
          exact hle.2
        obtain ⟨emb⟩ := build_f1tt_emb (G := G) (t := t) S₀ S₁ ha_ne
          (hV₁_ind a₁.2.1 a₂.2.1 ha_ne)
          (G.dist_eq_one_iff_adj.mp a₁.2.1).symm (G.dist_eq_one_iff_adj.mp a₂.2.1).symm
          (by rintro _ ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨h1, h2⟩) hS₀_card
          (by rintro _ ⟨_, ⟨y, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨h1, h2⟩) hS₁_card
          (by rintro ⟨_, ⟨y, _, rfl⟩, h⟩; have h2 : G.dist v y.1.1 = 2 := y.2.2; rw [h] at h2
              simp at h2)
          (by rintro ⟨_, ⟨y, _, rfl⟩, h⟩; have h2 : G.dist v y.1.1 = 2 := y.2.2; rw [h] at h2
              simp at h2)
          (hEven_ind.mono fun z hz ↦ by
            rcases hz with rfl | (⟨_, ⟨y, _, rfl⟩, rfl⟩ | ⟨_, ⟨y, _, rfl⟩, rfl⟩)
            · simp [EvenP]
            · have h2 : G.dist v y.1.1 = 2 := y.2.2; simp [EvenP, h2]
            · have h2 : G.dist v y.1.1 = 2 := y.2.2; simp [EvenP, h2])
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
      · by_contra! hle
        have hb_ne : b₁.1.1 ≠ b₂.1.1 := fun heq ↦ by
          have : b₁ = b₂ := Subtype.ext (Subtype.ext heq)
          subst this; simp at hle; omega
        let S₀ : Set V := Subtype.val '' (Subtype.val ''
          ((BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).botNeighborSet b₁ \
           (BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).botNeighborSet b₂))
        let S₁ : Set V := Subtype.val '' (Subtype.val ''
          ((BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).botNeighborSet b₂ \
           (BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).botNeighborSet b₁))
        have hS₀_card : t ≤ S₀.ncard := by
          dsimp only [S₀]
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Subtype.val_injective]
          exact hle.1
        have hS₁_card : t ≤ S₁.ncard := by
          dsimp only [S₁]
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Subtype.val_injective]
          exact hle.2
        obtain ⟨emb⟩ := build_f1tt_emb (G := G) (t := t) S₀ S₁ hb_ne
          (hV₂_ind b₁.2.2 b₂.2.2 hb_ne)
          b₁.2.1.symm b₂.2.1.symm
          (by rintro _ ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨h1.symm, fun h ↦ h2 h.symm⟩)
          hS₀_card
          (by rintro _ ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨h1.symm, fun h ↦ h2 h.symm⟩)
          hS₁_card
          (by rintro ⟨_, ⟨x, _, rfl⟩, h⟩; exact x.2.2 (Set.mem_singleton_iff.mpr h))
          (by rintro ⟨_, ⟨x, _, rfl⟩, h⟩; exact x.2.2 (Set.mem_singleton_iff.mpr h))
          (hV₁_ind.mono fun z hz ↦ by
            rcases hz with rfl | (⟨_, ⟨x, _, rfl⟩, rfl⟩ | ⟨_, ⟨x, _, rfl⟩, rfl⟩)
            · exact huV₁
            · exact x.2.1
            · exact x.2.1)
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
  · by_contra! hgt
    change t - 1 < (G.neighborSet z ∩ V₃).ncard at hgt
    have hzE : z ∈ EvenP := by simp [EvenP, hz2]
    have hbipEO : G.IsBipartiteWith EvenP OddP := isBipartiteWith_even_odd_dist hconn hbip v
    have hz_nb : G.neighborSet z = (G.neighborSet z ∩ V₁) ∪ (G.neighborSet z ∩ V₃) := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, mem_neighborSet, V₁, V₃,
        Set.mem_ofPred_eq]
      refine ⟨fun hzw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
      have hle3 : G.dist v w ≤ 3 :=
        (G.dist_le (pz.concat hzw)).trans (by rw [Walk.length_concat, hpz, hz2])
      have hodd : G.dist v w % 2 = 1 := (hbipEO.mem_of_mem_adj hzE hzw : w ∈ OddP)
      rcases (by omega : G.dist v w = 1 ∨ G.dist v w = 3) with h1 | h3
      exacts [Or.inl ⟨hzw, h1⟩, Or.inr ⟨hzw, h3⟩]
    have hcard_z : (G.neighborSet z).ncard =
        (G.neighborSet z ∩ V₁).ncard + (G.neighborSet z ∩ V₃).ncard := by
      conv_lhs => rw [hz_nb]
      exact Set.ncard_union_eq
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [V₁, V₃, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2; omega)
        (Set.toFinite _) (Set.toFinite _)
    have hz_le_v : (G.neighborSet z).ncard ≤ V₁.ncard := by
      rw [hV₁_eq_nb]; exact hv_max z (by simp)
    have hpart_V₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard V₁ (G.neighborSet z)
    have hcomm : (V₁ ∩ G.neighborSet z).ncard = (G.neighborSet z ∩ V₁).ncard := by
      rw [Set.inter_comm]
    have hV₁_diff : t ≤ (V₁ \ G.neighborSet z).ncard := by omega
    obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
    have hlen2 : pz.length = 2 := hpz.trans hz2
    rcases pz with _ | @⟨_, w₀, _, hvw₀, pz₁⟩; · simp at hlen2
    rcases pz₁ with _ | @⟨_, w₁, _, hw₀w₁, pz₂⟩; · simp at hlen2
    have hzpz : pz₂.length = 0 := by simpa using hlen2
    have hw₁_eq : w₁ = z := Walk.eq_of_length_eq_zero hzpz
    have hw₀z : G.Adj w₀ z := hw₁_eq ▸ hw₀w₁
    have hvz_ne : v ≠ z := fun h ↦ by subst h; simp at hz2
    obtain ⟨emb⟩ := build_f1tt_emb (G := G) (t := t)
      (V₁ \ G.neighborSet z) (G.neighborSet z ∩ V₃) hvz_ne
      (hEven_ind (by simp [EvenP]) hzE hvz_ne)
      hvw₀ hw₀z.symm
      (fun u hu ↦ ⟨G.dist_eq_one_iff_adj.mp hu.1, hu.2⟩) hV₁_diff
      (fun u hu ↦ ⟨hu.1, fun hvu ↦ by
        have h1 := G.dist_eq_one_iff_adj.mpr hvu; have h3 : G.dist v u = 3 := hu.2; omega⟩)
      (by omega)
      (fun hw₀_s ↦ hw₀_s.2 hw₀z.symm)
      (fun hw₀_s ↦ by
        have h1 := G.dist_eq_one_iff_adj.mpr hvw₀; have h3 : G.dist v w₀ = 3 := hw₀_s.2; omega)
      (hOdd_ind.mono fun u hu ↦ by
        rcases hu with rfl | (hu0 | hu1)
        · have h1 := G.dist_eq_one_iff_adj.mpr hvw₀; simp [OddP, h1]
        · have h1 : G.dist v u = 1 := hu0.1; simp [OddP, h1]
        · have h3 : G.dist v u = 3 := hu1.2; simp [OddP, h3])
    exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb

/-- **Lemma (`\label{lem:ftt-1}`, `main.tex` lines 799–827)**: For every `t : ℕ`, the hereditary
class of $F^1_{t,t}$-free bipartite graphs admits an implicit representation. -/
theorem lem_ftt_one (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (f1tpGraph t t)) := by
  by_cases ht : 1 ≤ t
  · exact lem_ftt_one_of_pos ht
  · have ht0 : t = 0 := by omega
    subst ht0
    exact (lem_ftt_one_of_pos le_rfl).mono fun _ _ ⟨hb, hf⟩ ↦
      ⟨hb, hf.mono_right (f1tpGraph_isIndContained_of_le (Nat.zero_le 1) (Nat.zero_le 1))⟩

private lemma connected_bipartite_side_dichotomy {W V : Type*} {H : SimpleGraph W}
    {K : SimpleGraph V} {L R : Set V} (hconn : H.Connected)
    {A_H B_H : Set W} (hbipH : H.IsBipartiteWith A_H B_H) (hunivH : A_H ∪ B_H = Set.univ)
    (hbipK : K.IsBipartiteWith L R) (hunivK : L ∪ R = Set.univ) (f : H ↪g K) :
    (∀ x ∈ A_H, f x ∈ L) ∧ (∀ y ∈ B_H, f y ∈ R) ∨
      (∀ x ∈ A_H, f x ∈ R) ∧ (∀ y ∈ B_H, f y ∈ L) := by
  have walk_step : ∀ {u w : W} (p : H.Walk u w),
      ((u ∈ A_H ↔ w ∈ A_H) → (f u ∈ L ↔ f w ∈ L)) ∧
      ((u ∈ A_H ↔ w ∉ A_H) → (f u ∈ L ↔ f w ∉ L)) := by
    intro u w p; induction p with
    | nil => simp
    | @cons a b d hab rest ih =>
      have hK_adj : K.Adj (f a) (f b) := f.map_rel_iff.mpr hab
      have hH_flip : a ∈ A_H ↔ b ∉ A_H := by
        rcases hbipH.mem_of_adj hab with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
        · exact iff_of_true haA (Set.disjoint_right.mp hbipH.disjoint hbB)
        · exact iff_of_false (Set.disjoint_right.mp hbipH.disjoint haB) (not_not.mpr hbA)
      have hK_flip : f a ∈ L ↔ f b ∉ L := by
        rcases hbipK.mem_of_adj hK_adj with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
        · exact iff_of_true haL (Set.disjoint_right.mp hbipK.disjoint hbR)
        · exact iff_of_false (Set.disjoint_right.mp hbipK.disjoint haR) (not_not.mpr hbL)
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · intro h_same
        have h_bd : b ∈ A_H ↔ d ∉ A_H :=
          ⟨fun hb hd ↦ hH_flip.mp (h_same.mpr hd) hb,
           fun hnd ↦ Classical.byContradiction fun hnb ↦ hnd (h_same.mp (hH_flip.mpr hnb))⟩
        have hL_bd := ih2 h_bd
        exact ⟨fun hfa ↦ Classical.byContradiction fun hnfd ↦ hK_flip.mp hfa (hL_bd.mpr hnfd),
          fun hfd ↦ hK_flip.mpr fun hfb ↦ hL_bd.mp hfb hfd⟩
      · intro h_diff
        have h_bd : b ∈ A_H ↔ d ∈ A_H :=
          ⟨fun hb ↦ Classical.byContradiction fun hnd ↦ hH_flip.mp (h_diff.mpr hnd) hb,
           fun hd ↦ Classical.byContradiction fun hnb ↦ h_diff.mp (hH_flip.mpr hnb) hd⟩
        have hL_bd := ih1 h_bd
        exact ⟨fun hfa hfd ↦ hK_flip.mp hfa (hL_bd.mpr hfd),
          fun hnfd ↦ hK_flip.mpr (mt hL_bd.mp hnfd)⟩
  have memR_iff : ∀ z : V, z ∈ R ↔ z ∉ L := fun z ↦
    ⟨fun hz ↦ Set.disjoint_right.mp hbipK.disjoint hz,
     fun hnL ↦ (Set.mem_union z L R |>.mp (hunivK ▸ Set.mem_univ z)).resolve_left hnL⟩
  have memBH_notA : ∀ y : W, y ∈ B_H → y ∉ A_H := fun _ hyB ↦
    Set.disjoint_right.mp hbipH.disjoint hyB
  by_cases hA_ne : A_H.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hA_ne
    by_cases hx₀L : f x₀ ∈ L
    · left; refine ⟨fun x hx ↦ ?_, fun y hy ↦ (memR_iff (f y)).mpr ?_⟩
      · obtain ⟨p⟩ := hconn.preconnected x₀ x
        exact ((walk_step p).1 (iff_of_true hx₀ hx)).mp hx₀L
      · obtain ⟨p⟩ := hconn.preconnected x₀ y
        exact ((walk_step p).2 (iff_of_true hx₀ (memBH_notA y hy))).mp hx₀L
    · right; refine ⟨fun x hx ↦ (memR_iff (f x)).mpr ?_, fun y hy ↦ ?_⟩
      · obtain ⟨p⟩ := hconn.preconnected x₀ x
        exact fun hL ↦ hx₀L (((walk_step p).1 (iff_of_true hx₀ hx)).mpr hL)
      · obtain ⟨p⟩ := hconn.preconnected x₀ y
        have hiff := (walk_step p).2 (iff_of_true hx₀ (memBH_notA y hy))
        by_contra hnL; exact hx₀L (hiff.mpr hnL)
  · obtain ⟨y₀⟩ := hconn.nonempty
    have hy₀B : y₀ ∈ B_H :=
      (Set.mem_union y₀ A_H B_H |>.mp (hunivH ▸ Set.mem_univ y₀)).resolve_left
        (fun h ↦ hA_ne ⟨y₀, h⟩)
    by_cases hy₀R : f y₀ ∈ R
    · left; refine ⟨fun x hx ↦ (hA_ne ⟨x, hx⟩).elim, fun y hy ↦ (memR_iff (f y)).mpr ?_⟩
      obtain ⟨p⟩ := hconn.preconnected y₀ y
      have h1 := (walk_step p).1 (iff_of_false (memBH_notA y₀ hy₀B) (memBH_notA y hy))
      exact fun hL ↦ (memR_iff (f y₀)).mp hy₀R (h1.mpr hL)
    · right; refine ⟨fun x hx ↦ (hA_ne ⟨x, hx⟩).elim, fun y hy ↦ ?_⟩
      obtain ⟨p⟩ := hconn.preconnected y₀ y
      have h1 := (walk_step p).1 (iff_of_false (memBH_notA y₀ hy₀B) (memBH_notA y hy))
      exact h1.mp (by_contra fun hnL ↦ hy₀R ((memR_iff (f y₀)).mpr hnL))

private lemma thm_ftt_zero_of_pos {t : ℕ} (ht : 1 ≤ t) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (ftpGraph t t)) := by
  let F1Class : GraphClass :=
    fun ⦃_⦄ K ↦ K.IsBipartite ∧ K.IsInducedSubgraphFree (f1tpGraph t t)
  have hF1 : IsGraphClass F1Class := (isHereditaryGraphClass_bip_free (f1tpGraph t t)).isGraphClass
  let ChainC : GraphClass := fun ⦃_⦄ H ↦ H.IsChainGraph
  let Z : GraphClass :=
    (ChainC.union (leftDegOrBiCodegClass (t - 1))).union (bipartiteComplClass F1Class)
  have hZ : IsGraphClass Z :=
    (isHereditaryGraphClass_chainGraphClass.isGraphClass.union
      (isHereditaryGraphClass_leftDegOrBiCodegClass (t - 1)).isGraphClass).union
      (isGraphClass_bipartiteComplClass hF1)
  have hZ_imp : AdmitsImplicitRepresentation Z :=
    (admitsImplicitRepresentation_chainGraphClass.union
      (admitsImplicitRepresentation_leftDegOrBiCodegClass (t - 1))).union
      (admitsImplicitRepresentation_bipartiteComplClass hF1 (lem_ftt_one t))
  refine thm_partial_bip_connected (isHereditaryGraphClass_bip_free (ftpGraph t t))
    (fun _ _ _ h ↦ h.1) (isGraphClass_fourCoverClass hZ)
    (admitsImplicitRepresentation_fourCoverClass hZ hZ_imp) (t - 1)
    fun V _ G ⟨hbip, hfree⟩ hconn ↦ ?_
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Set.toFinite (Set.univ : Set V)).toFinset
    (fun x ↦ (G.neighborSet x).ncard) ⟨v₀, by simp⟩
  let EvenP : Set V := {z | G.dist v z % 2 = 0}
  let OddP : Set V := {z | G.dist v z % 2 = 1}
  have hEven_ind : G.IsIndepSet EvenP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  have hOdd_ind : G.IsIndepSet OddP := fun _ hx _ hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (hx.trans hy.symm)
  let V₁ : Set V := {z | G.dist v z = 1}
  let V₂ : Set V := {z | G.dist v z = 2}
  let V₃ : Set V := {z | G.dist v z = 3}
  have hV₁_ind : G.IsIndepSet V₁ := hOdd_ind.mono fun _ hz ↦ by
    simp only [OddP, V₁, Set.mem_ofPred_eq] at hz ⊢; omega
  have hV₂_ind : G.IsIndepSet V₂ := hEven_ind.mono fun _ hz ↦ by
    simp only [EvenP, V₂, Set.mem_ofPred_eq] at hz ⊢; omega
  have hV₁_eq_nb : V₁ = G.neighborSet v := by ext z; exact G.dist_eq_one_iff_adj
  refine partial_bip_ball_two hconn hbip v
    (fourCoverClass_ball_two hconn hbip v hZ
      (fun _ _ h ↦ (GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inl h))))
      fun u huV₁ hu_max ↦ ?_)
    fun z hz2 ↦ ?_
  · let U : Set V := G.neighborSet u ∩ V₂
    let W : Set V := V₂ \ U
    let V₁' : Set V := V₁ \ {u}
    refine ⟨(GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inr ?_))),
      (GraphClass.union_apply _ _ _).mpr (Or.inr ?_)⟩
    · let L : Set (V₁' ∪ W : Set V) := {x | x.1 ∈ V₁'}
      let R : Set (V₁' ∪ W : Set V) := {x | x.1 ∈ W}
      have hd : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
        have h1 : G.dist v x.1 = 1 := hxL.1; have h2 : G.dist v x.1 = 2 := hxR.1; omega
      have hbipLR : (G.induce (V₁' ∪ W)).IsBipartiteWith L R :=
        ⟨hd, fun {x y} hadj ↦ by
          rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
          · exact (hV₁_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact (hV₂_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim⟩
      refine leftDegOrBiCodegClass_of_finite hbipLR (Set.eq_univ_of_forall fun x ↦ x.2)
        fun x hxL ↦ ?_
      have himg_sd : Subtype.val '' (R \ (G.induce (V₁' ∪ W)).neighborSet x) =
          W \ G.neighborSet x.1 := by
        ext z; simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet, R]
        exact ⟨fun ⟨y, ⟨hyW, hna⟩, hyz⟩ ↦ hyz ▸ ⟨hyW, hna⟩,
          fun ⟨hzW, hna⟩ ↦ ⟨⟨z, Or.inr hzW⟩, ⟨hzW, hna⟩, rfl⟩⟩
      by_cases hdeg : (G.neighborSet x.1 ∩ W).ncard ≤ t - 1
      · left
        have himg2 : Subtype.val '' (G.induce (V₁' ∪ W)).neighborSet x =
            G.neighborSet x.1 ∩ W := by
          ext z; simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff]
          refine ⟨fun ⟨y, hxy, hyz⟩ ↦ hyz ▸ ⟨hxy, ?_⟩,
            fun ⟨hxz, hzW⟩ ↦ ⟨⟨z, Or.inr hzW⟩, hxz, rfl⟩⟩
          rcases y.2 with hy1 | hyW
          · exact (hV₁_ind hxL.1 hy1.1 (G.ne_of_adj hxy) hxy).elim
          · exact hyW
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg2]; exact hdeg
      · right
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_sd]
        by_contra! hcodeg
        obtain ⟨y, hyW, hny⟩ := Set.nonempty_of_ncard_ne_zero
          (by omega : (W \ G.neighborSet x.1).ncard ≠ 0)
        have hx_le_u : (G.neighborSet x.1 ∩ V₂).ncard ≤ U.ncard := hu_max x.1 hxL.1
        have hpart_x : (G.neighborSet x.1 ∩ U).ncard + (G.neighborSet x.1 ∩ W).ncard =
            (G.neighborSet x.1 ∩ V₂).ncard := by
          have hun : (G.neighborSet x.1 ∩ U) ∪ (G.neighborSet x.1 ∩ W) =
              G.neighborSet x.1 ∩ V₂ := by
            ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, U, W]
            exact ⟨fun h ↦ h.elim (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩),
              fun ⟨h1, h2⟩ ↦ if hzu : G.Adj u z then Or.inl ⟨h1, hzu, h2⟩
                else Or.inr ⟨h1, h2, fun h ↦ hzu h.1⟩⟩
          have hdisj_UW : Disjoint (G.neighborSet x.1 ∩ U) (G.neighborSet x.1 ∩ W) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ (h2.2 : _ ∈ V₂ \ U).2 h1.2
          rw [← hun, Set.ncard_union_eq hdisj_UW (Set.toFinite _) (Set.toFinite _)]
        have hpart_U := Set.ncard_inter_add_ncard_sdiff_eq_ncard U (G.neighborSet x.1)
        have hcomm : (U ∩ G.neighborSet x.1).ncard = (G.neighborSet x.1 ∩ U).ncard := by
          rw [Set.inter_comm]
        have hU_diff : t ≤ (U \ G.neighborSet x.1).ncard := by omega
        have hux_ne : u ≠ x.1 := fun h ↦ hxL.2 (Set.mem_singleton_iff.mpr h.symm)
        obtain ⟨emb⟩ := build_ftt_emb (G := G) (t := t)
          (U \ G.neighborSet x.1) (G.neighborSet x.1 ∩ W) hux_ne
          (hV₁_ind huV₁ hxL.1 hux_ne)
          (G.dist_eq_one_iff_adj.mp huV₁).symm (G.dist_eq_one_iff_adj.mp hxL.1).symm
          (fun huy ↦ (hyW : y ∈ V₂ \ U).2 ⟨huy, (hyW : y ∈ V₂ \ U).1⟩) hny
          (fun hvy ↦ by have h2 : G.dist v y = 2 := (hyW : y ∈ V₂ \ U).1; rw [← hvy] at h2
                        simp at h2)
          (fun z hz ↦ ⟨hz.1.1, hz.2⟩) hU_diff
          (fun z hz ↦ ⟨hz.1, fun huz ↦ (hz.2 : z ∈ V₂ \ U).2 ⟨huz, (hz.2 : z ∈ V₂ \ U).1⟩⟩)
          (by omega)
          (fun hvU ↦ by have h2 : G.dist v v = 2 := hvU.1.2; simp at h2)
          (fun hvW ↦ by have h2 : G.dist v v = 2 := (hvW.2 : v ∈ V₂ \ U).1; simp at h2)
          (fun hyU ↦ (hyW : y ∈ V₂ \ U).2 hyU.1) (fun hyS ↦ hny hyS.1)
          (hEven_ind.mono fun z hz ↦ by
            rcases hz with rfl | rfl | (hz0 | hz1)
            · simp [EvenP]
            · have h2 : G.dist v z = 2 := (hyW : z ∈ V₂ \ U).1; simp [EvenP, h2]
            · have h2 : G.dist v z = 2 := hz0.1.2; simp [EvenP, h2]
            · have h2 : G.dist v z = 2 := (hz1.2 : z ∈ V₂ \ U).1; simp [EvenP, h2])
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
    · let L : Set (V₁' ∪ U : Set V) := {x | x.1 ∈ V₁'}
      let R : Set (V₁' ∪ U : Set V) := {x | x.1 ∈ U}
      have hd : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
        have h1 : G.dist v x.1 = 1 := hxL.1; have h2 : G.dist v x.1 = 2 := hxR.2; omega
      have hbipLR : (G.induce (V₁' ∪ U)).IsBipartiteWith L R :=
        ⟨hd, fun {x y} hadj ↦ by
          rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
          · exact (hV₁_ind hx.1 hy.1 (G.ne_of_adj hadj) hadj).elim
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact (hV₂_ind hx.2 hy.2 (G.ne_of_adj hadj) hadj).elim⟩
      let Kc := (BipartiteGraph.betweenParts (G.induce (V₁' ∪ U)) L R).compl.toSimpleGraph
      rw [bipartiteComplClass_apply]
      refine ⟨L, R, hbipLR, Set.eq_univ_of_forall (fun x ↦ x.2),
        isBipartite_toSimpleGraph _, (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
      let A_H : Set (Fin 2 ⊕ (Fin t ⊕ Fin t ⊕ Unit)) := Set.range Sum.inl
      let B_H : Set (Fin 2 ⊕ (Fin t ⊕ Fin t ⊕ Unit)) := Set.range Sum.inr
      have hbipH : (f1tpGraph t t).IsBipartiteWith A_H B_H :=
        ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h),
         fun {x y} hadj ↦ by
          rcases x with a | b <;> rcases y with a' | b'
          · exact (not_f1tpGraph_adj_inl_inl t t a a' hadj).elim
          · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
          · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
          · exact (not_f1tpGraph_adj_inr_inr t t b b' hadj).elim⟩
      let L_K : Set (L ⊕ R) := Set.range Sum.inl
      let R_K : Set (L ⊕ R) := Set.range Sum.inr
      have hbipK : Kc.IsBipartiteWith L_K R_K :=
        ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h),
         fun {x y} hadj ↦ by
          rcases x with a | b <;> rcases y with a' | b'
          · exact (BipartiteGraph.toSimpleGraph_adj_inl_inl _ a a' hadj).elim
          · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
          · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
          · exact (BipartiteGraph.toSimpleGraph_adj_inr_inr _ b b' hadj).elim⟩
      rcases connected_bipartite_side_dichotomy (isTree_f1tpGraph t t).1
          hbipH (by ext x; cases x <;> simp [A_H, B_H])
          hbipK (by ext x; cases x <;> simp [L_K, R_K]) f with ⟨hAL, hBR⟩ | ⟨hAR, hBL⟩
      · obtain ⟨x₀, hx₀⟩ := hAL (.inl 0) ⟨0, rfl⟩
        obtain ⟨x₁, hx₁⟩ := hAL (.inl 1) ⟨1, rfl⟩
        obtain ⟨y_iso, hy_iso⟩ := hBR (.inr (.inr (.inr ()))) ⟨_, rfl⟩
        have hx_ne : x₀.1.1 ≠ x₁.1.1 := fun heq ↦ by
          have : f (.inl 0) = f (.inl 1) := by
            rw [← hx₀, ← hx₁]; exact congrArg Sum.inl (Subtype.ext (Subtype.ext heq))
          exact absurd (f.injective this) (fun h ↦ by cases Sum.inl.inj h)
        have hKc_iff : ∀ (a : Fin 2) (b : Fin t ⊕ Fin t ⊕ Unit) (xl : L) (yr : R),
            Sum.inl xl = f (.inl a) → Sum.inr yr = f (.inr b) →
            (¬ G.Adj xl.1.1 yr.1.1 ↔ (f1tpBipartite t t).Adj a b) :=
            fun a b xl yr hxl hyr ↦ by
          have h1 := f.map_rel_iff (a := .inl a) (b := .inr b)
          rw [← hxl, ← hyr, f1tpGraph_adj_inl_inr] at h1
          exact h1
        have hy0 : ¬ G.Adj x₀.1.1 y_iso.1.1 :=
          (hKc_iff 0 (.inr (.inr ())) x₀ y_iso hx₀ hy_iso).mpr (by simp)
        have hy1 : ¬ G.Adj x₁.1.1 y_iso.1.1 :=
          (hKc_iff 1 (.inr (.inr ())) x₁ y_iso hx₁ hy_iso).mpr (by simp)
        let bL : Fin t → R := fun i ↦ (hBR (.inr (.inl i)) ⟨_, rfl⟩).choose
        have hbL : ∀ i, Sum.inr (bL i) = f (.inr (.inl i)) :=
          fun i ↦ (hBR (.inr (.inl i)) ⟨_, rfl⟩).choose_spec
        let bR : Fin t → R := fun j ↦ (hBR (.inr (.inr (.inl j))) ⟨_, rfl⟩).choose
        have hbR : ∀ j, Sum.inr (bR j) = f (.inr (.inr (.inl j))) :=
          fun j ↦ (hBR (.inr (.inr (.inl j))) ⟨_, rfl⟩).choose_spec
        let S₀ : Set V := Set.range fun j : Fin t ↦ (bR j).1.1
        let S₁ : Set V := Set.range fun i : Fin t ↦ (bL i).1.1
        have hS₀_card : t ≤ S₀.ncard := by
          rw [Set.ncard_range_of_injective (fun j₁ j₂ h ↦ ?_), Nat.card_fin]
          have : f (.inr (.inr (.inl j₁))) = f (.inr (.inr (.inl j₂))) := by
            rw [← hbR j₁, ← hbR j₂]; exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
          exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (f.injective this)))
        have hS₁_card : t ≤ S₁.ncard := by
          rw [Set.ncard_range_of_injective (fun i₁ i₂ h ↦ ?_), Nat.card_fin]
          have : f (.inr (.inl i₁)) = f (.inr (.inl i₂)) := by
            rw [← hbL i₁, ← hbL i₂]; exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
          exact Sum.inl.inj (Sum.inr.inj (f.injective this))
        obtain ⟨emb⟩ := build_ftt_emb (G := G) (t := t) S₀ S₁ hx_ne
          (hV₁_ind x₀.2.1 x₁.2.1 hx_ne)
          (G.dist_eq_one_iff_adj.mp x₀.2.1).symm (G.dist_eq_one_iff_adj.mp x₁.2.1).symm
          hy0 hy1
          (fun hvy ↦ by have h2 : G.dist v y_iso.1.1 = 2 := y_iso.2.2; rw [← hvy] at h2; simp at h2)
          (by rintro _ ⟨j, rfl⟩; refine ⟨?_, ?_⟩
              · by_contra hn
                exact absurd ((hKc_iff 0 (.inr (.inl j)) x₀ (bR j) hx₀ (hbR j)).mp hn)
                  (by simp)
              · exact (hKc_iff 1 (.inr (.inl j)) x₁ (bR j) hx₁ (hbR j)).mpr (by simp))
          hS₀_card
          (by rintro _ ⟨i, rfl⟩; refine ⟨?_, ?_⟩
              · by_contra hn
                exact absurd ((hKc_iff 1 (.inl i) x₁ (bL i) hx₁ (hbL i)).mp hn) (by simp)
              · exact (hKc_iff 0 (.inl i) x₀ (bL i) hx₀ (hbL i)).mpr (by simp))
          hS₁_card
          (by rintro ⟨j, hj⟩; dsimp only at hj
              have h2 : G.dist v (bR j).1.1 = 2 := (bR j).2.2; rw [hj] at h2; simp at h2)
          (by rintro ⟨i, hi⟩; dsimp only at hi
              have h2 : G.dist v (bL i).1.1 = 2 := (bL i).2.2; rw [hi] at h2; simp at h2)
          (by rintro ⟨j, hj⟩
              have : f (.inr (.inr (.inl j))) = f (.inr (.inr (.inr ()))) := by
                rw [← hbR j, ← hy_iso]; exact congrArg Sum.inr (Subtype.ext (Subtype.ext hj))
              exact absurd (f.injective this) (by simp))
          (by rintro ⟨i, hi⟩
              have : f (.inr (.inl i)) = f (.inr (.inr (.inr ()))) := by
                rw [← hbL i, ← hy_iso]; exact congrArg Sum.inr (Subtype.ext (Subtype.ext hi))
              exact absurd (f.injective this) (by simp))
          (hEven_ind.mono fun z hz ↦ by
            rcases hz with rfl | rfl | (⟨j, rfl⟩ | ⟨i, rfl⟩)
            · simp [EvenP]
            · have h2 : G.dist v y_iso.1.1 = 2 := y_iso.2.2; simp [EvenP, h2]
            · have h2 : G.dist v (bR j).1.1 = 2 := (bR j).2.2; simp [EvenP, h2]
            · have h2 : G.dist v (bL i).1.1 = 2 := (bL i).2.2; simp [EvenP, h2])
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
      · obtain ⟨y₀, hy₀⟩ := hAR (.inl 0) ⟨0, rfl⟩
        obtain ⟨y₁, hy₁⟩ := hAR (.inl 1) ⟨1, rfl⟩
        obtain ⟨x_iso, hx_iso⟩ := hBL (.inr (.inr (.inr ()))) ⟨_, rfl⟩
        have hy_ne : y₀.1.1 ≠ y₁.1.1 := fun heq ↦ by
          have : f (.inl 0) = f (.inl 1) := by
            rw [← hy₀, ← hy₁]; exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
          exact absurd (f.injective this) (fun h ↦ by cases Sum.inl.inj h)
        have hKc_iff : ∀ (a : Fin 2) (b : Fin t ⊕ Fin t ⊕ Unit) (yr : R) (xl : L),
            Sum.inr yr = f (.inl a) → Sum.inl xl = f (.inr b) →
            (¬ G.Adj xl.1.1 yr.1.1 ↔ (f1tpBipartite t t).Adj a b) :=
            fun a b yr xl hyr hxl ↦ by
          have h1 := f.map_rel_iff (a := .inr b) (b := .inl a)
          rw [← hxl, ← hyr, f1tpGraph_adj_inr_inl] at h1
          exact h1
        have hx0 : ¬ G.Adj y₀.1.1 x_iso.1.1 := fun h ↦
          ((hKc_iff 0 (.inr (.inr ())) y₀ x_iso hy₀ hx_iso).mpr (by simp)) h.symm
        have hx1 : ¬ G.Adj y₁.1.1 x_iso.1.1 := fun h ↦
          ((hKc_iff 1 (.inr (.inr ())) y₁ x_iso hy₁ hx_iso).mpr (by simp)) h.symm
        let aL : Fin t → L := fun i ↦ (hBL (.inr (.inl i)) ⟨_, rfl⟩).choose
        have haL : ∀ i, Sum.inl (aL i) = f (.inr (.inl i)) :=
          fun i ↦ (hBL (.inr (.inl i)) ⟨_, rfl⟩).choose_spec
        let aR : Fin t → L := fun j ↦ (hBL (.inr (.inr (.inl j))) ⟨_, rfl⟩).choose
        have haR : ∀ j, Sum.inl (aR j) = f (.inr (.inr (.inl j))) :=
          fun j ↦ (hBL (.inr (.inr (.inl j))) ⟨_, rfl⟩).choose_spec
        let S₀ : Set V := Set.range fun j : Fin t ↦ (aR j).1.1
        let S₁ : Set V := Set.range fun i : Fin t ↦ (aL i).1.1
        have hS₀_card : t ≤ S₀.ncard := by
          rw [Set.ncard_range_of_injective (fun j₁ j₂ h ↦ ?_), Nat.card_fin]
          have : f (.inr (.inr (.inl j₁))) = f (.inr (.inr (.inl j₂))) := by
            rw [← haR j₁, ← haR j₂]; exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
          exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (f.injective this)))
        have hS₁_card : t ≤ S₁.ncard := by
          rw [Set.ncard_range_of_injective (fun i₁ i₂ h ↦ ?_), Nat.card_fin]
          have : f (.inr (.inl i₁)) = f (.inr (.inl i₂)) := by
            rw [← haL i₁, ← haL i₂]; exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
          exact Sum.inl.inj (Sum.inr.inj (f.injective this))
        obtain ⟨emb⟩ := build_ftt_emb (G := G) (t := t) S₀ S₁ hy_ne
          (hV₂_ind y₀.2.2 y₁.2.2 hy_ne)
          y₀.2.1.symm y₁.2.1.symm hx0 hx1
          (fun h ↦ x_iso.2.2 (Set.mem_singleton_iff.mpr h.symm))
          (by rintro _ ⟨j, rfl⟩; refine ⟨?_, ?_⟩
              · by_contra hn
                exact absurd ((hKc_iff 0 (.inr (.inl j)) y₀ (aR j) hy₀ (haR j)).mp
                  (fun h ↦ hn h.symm)) (by simp)
              · exact fun h ↦ ((hKc_iff 1 (.inr (.inl j)) y₁ (aR j) hy₁ (haR j)).mpr
                  (by simp)) h.symm)
          hS₀_card
          (by rintro _ ⟨i, rfl⟩; refine ⟨?_, ?_⟩
              · by_contra hn
                exact absurd ((hKc_iff 1 (.inl i) y₁ (aL i) hy₁ (haL i)).mp
                  (fun h ↦ hn h.symm)) (by simp)
              · exact fun h ↦ ((hKc_iff 0 (.inl i) y₀ (aL i) hy₀ (haL i)).mpr
                  (by simp)) h.symm)
          hS₁_card
          (by rintro ⟨j, hj⟩; exact (aR j).2.2 (Set.mem_singleton_iff.mpr hj))
          (by rintro ⟨i, hi⟩; exact (aL i).2.2 (Set.mem_singleton_iff.mpr hi))
          (by rintro ⟨j, hj⟩
              have : f (.inr (.inr (.inl j))) = f (.inr (.inr (.inr ()))) := by
                rw [← haR j, ← hx_iso]; exact congrArg Sum.inl (Subtype.ext (Subtype.ext hj))
              exact absurd (f.injective this) (by simp))
          (by rintro ⟨i, hi⟩
              have : f (.inr (.inl i)) = f (.inr (.inr (.inr ()))) := by
                rw [← haL i, ← hx_iso]; exact congrArg Sum.inl (Subtype.ext (Subtype.ext hi))
              exact absurd (f.injective this) (by simp))
          (hV₁_ind.mono fun z hz ↦ by
            rcases hz with rfl | rfl | (⟨j, rfl⟩ | ⟨i, rfl⟩)
            · exact huV₁
            · exact x_iso.2.1
            · exact (aR j).2.1
            · exact (aL i).2.1)
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
  · by_cases hdeg : (G.neighborSet z ∩ V₃).ncard ≤ t - 1
    · exact Or.inl hdeg
    · refine Or.inr ?_
      have hgt : t - 1 < (G.neighborSet z ∩ V₃).ncard := by omega
      have hzE : z ∈ EvenP := by simp [EvenP, hz2]
      have hbipEO : G.IsBipartiteWith EvenP OddP := isBipartiteWith_even_odd_dist hconn hbip v
      have hemp : {w | 2 < G.dist v w ∧ G.dist v w % 2 = 1} \ G.neighborSet z = ∅ := by
        ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_not, mem_neighborSet]
        rintro ⟨hy3, hyodd⟩
        by_contra hny
        have hz_nb : G.neighborSet z = (G.neighborSet z ∩ V₁) ∪ (G.neighborSet z ∩ V₃) := by
          ext w; simp only [Set.mem_union, Set.mem_inter_iff, mem_neighborSet, V₁, V₃,
            Set.mem_ofPred_eq]
          refine ⟨fun hzw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
          obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
          have hle3 : G.dist v w ≤ 3 :=
            (G.dist_le (pz.concat hzw)).trans (by rw [Walk.length_concat, hpz, hz2])
          have hodd : G.dist v w % 2 = 1 := (hbipEO.mem_of_mem_adj hzE hzw : w ∈ OddP)
          rcases (by omega : G.dist v w = 1 ∨ G.dist v w = 3) with h1 | h3
          exacts [Or.inl ⟨hzw, h1⟩, Or.inr ⟨hzw, h3⟩]
        have hcard_z : (G.neighborSet z).ncard =
            (G.neighborSet z ∩ V₁).ncard + (G.neighborSet z ∩ V₃).ncard := by
          conv_lhs => rw [hz_nb]
          exact Set.ncard_union_eq
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
              simp only [V₁, V₃, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2; omega)
            (Set.toFinite _) (Set.toFinite _)
        have hz_le_v : (G.neighborSet z).ncard ≤ V₁.ncard := by
          rw [hV₁_eq_nb]; exact hv_max z (by simp)
        have hpart_V₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard V₁ (G.neighborSet z)
        have hcomm : (V₁ ∩ G.neighborSet z).ncard = (G.neighborSet z ∩ V₁).ncard := by
          rw [Set.inter_comm]
        have hV₁_diff : t ≤ (V₁ \ G.neighborSet z).ncard := by omega
        obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
        have hlen2 : pz.length = 2 := hpz.trans hz2
        rcases pz with _ | @⟨_, w₀, _, hvw₀, pz₁⟩; · simp at hlen2
        rcases pz₁ with _ | @⟨_, w₁, _, hw₀w₁, pz₂⟩; · simp at hlen2
        have hzpz : pz₂.length = 0 := by simpa using hlen2
        have hw₁_eq : w₁ = z := Walk.eq_of_length_eq_zero hzpz
        have hw₀z : G.Adj w₀ z := hw₁_eq ▸ hw₀w₁
        have hvz_ne : v ≠ z := fun h ↦ by subst h; simp at hz2
        obtain ⟨emb⟩ := build_ftt_emb (G := G) (t := t)
          (V₁ \ G.neighborSet z) (G.neighborSet z ∩ V₃) hvz_ne
          (hEven_ind (by simp [EvenP]) hzE hvz_ne)
          hvw₀ hw₀z.symm
          (fun hvy ↦ by have := G.dist_eq_one_iff_adj.mpr hvy; omega) hny
          (fun hw₀y ↦ by subst hw₀y; have := G.dist_eq_one_iff_adj.mpr hvw₀; omega)
          (fun u hu ↦ ⟨G.dist_eq_one_iff_adj.mp hu.1, hu.2⟩) hV₁_diff
          (fun u hu ↦ ⟨hu.1, fun hvu ↦ by
            have h1 := G.dist_eq_one_iff_adj.mpr hvu; have h3 : G.dist v u = 3 := hu.2; omega⟩)
          (by omega)
          (fun hw₀_s ↦ hw₀_s.2 hw₀z.symm)
          (fun hw₀_s ↦ by
            have h1 := G.dist_eq_one_iff_adj.mpr hvw₀; have h3 : G.dist v w₀ = 3 := hw₀_s.2
            omega)
          (fun hy_s ↦ by have h1 : G.dist v y = 1 := hy_s.1; omega)
          (fun hy_s ↦ hny hy_s.1)
          (hOdd_ind.mono fun u hu ↦ by
            rcases hu with rfl | rfl | (hu0 | hu1)
            · have h1 := G.dist_eq_one_iff_adj.mpr hvw₀; simp [OddP, h1]
            · exact hyodd
            · have h1 : G.dist v u = 1 := hu0.1; simp [OddP, h1]
            · have h3 : G.dist v u = 3 := hu1.2; simp [OddP, h3])
        exact ((isInducedSubgraphFree_iff _ _).mp hfree).false emb
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _

/-- **Theorem (`\label{thm:ftt-0}`, `main.tex` lines 833–867)**: For every `t : ℕ`, the hereditary
class of $F_{t,t}$-free bipartite graphs admits an implicit representation. -/
theorem thm_ftt_zero (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (ftpGraph t t)) := by
  by_cases ht : 1 ≤ t
  · exact thm_ftt_zero_of_pos ht
  · have ht0 : t = 0 := by omega
    subst ht0
    exact (thm_ftt_zero_of_pos le_rfl).mono fun _ _ ⟨hb, hf⟩ ↦
      ⟨hb, hf.mono_right (ftpGraph_isIndContained_of_le (Nat.zero_le 1) (Nat.zero_le 1))⟩

/-- **General $F_{t,p}$-free bipartite implicit representation (`main.tex` line 738)**: For all
`t, p : ℕ`, the hereditary class of $F_{t,p}$-free bipartite graphs admits an implicit
representation. -/
theorem admitsImplicitRepresentation_ftpFree_bipartite (t p : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (ftpGraph t p)) :=
  (thm_ftt_zero (max t p)).mono fun _ _ ⟨hb, hf⟩ ↦
    ⟨hb, hf.mono_right (ftpGraph_isIndContained_of_le (le_max_left t p) (le_max_right t p))⟩

/-- **Theorem 1 (`\label{thm:speed-dichotomy}`, `main.tex` lines 298–307)**: For any finite graph
`H` (in particular any finite bipartite graph `H`), the hereditary class of `H`-free bipartite
graphs has at most factorial speed of growth if and only if `H` is an induced subgraph of $P_7$,
$S_{1,2,3}$, or $F_{p,q}$ for some `p, q : ℕ`. -/
theorem thm_speed_dichotomy {W : Type*} [Finite W] (H : SimpleGraph W) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree H) ↔
      H ⊴ pathGraph 7 ∨ H ⊴ subdividedThreeStar 1 2 3 ∨ ∃ p q : ℕ, H ⊴ ftpGraph p q := by
  refine ⟨fun hSpeed ↦ ?_, ?_⟩
  · by_contra hnot
    have hnot3 := (lem_three_graphs H).not.mpr hnot
    by_cases hAcyc : H.IsAcyclic
    · refine not_hasAtMostFactorialSpeed_bipartiteFree_of_forall_bipartiteCompl_not_isAcyclic
        (fun A B hbip huniv hCAcyc ↦ hnot3 ⟨hAcyc, A, B, hbip, huniv, hCAcyc⟩) hSpeed
    · exact not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic hAcyc hSpeed
  · rintro (hP7 | hSkew | ⟨p, q, hFtp⟩)
    · exact hasAtMostFactorialSpeed_of_bipartite_isIndContained_pathSeven hP7
    · exact hasAtMostFactorialSpeed_of_bipartite_isIndContained_skewStar hSkew
    · exact (admitsImplicitRepresentation_ftpFree_bipartite p q).hasAtMostFactorialSpeed.mono
        fun _ _ ⟨hb, hf⟩ ↦ ⟨hb, hf.mono_right hFtp⟩

end FtpImplicitAndSpeedDichotomy

end Papers.arxiv_2303_04453
