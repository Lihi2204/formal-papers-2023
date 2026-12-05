module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.GraphAPI
public import Papers.arxiv_2306_11883.TadpoleStructure
import Papers.arxiv_2306_11883.GraphCorollaries
import PaperLib.Combinatorics.SimpleGraph.BipartiteVertexCover

/-!
# Tadpole Graph Two-Step Decomposition: Step 2 (`arXiv:2306.11883v3`)

Formalizes Step 2 of the two-step structural decomposition in Section 2 of Klyachko–Terekhov,
*Invariant systems of weighted representatives* (`arXiv:2306.11883v3`,
`DOR-PR-E.TEX`, lines 446–537), for finite connected tadpole graphs
`IsTadpoleGraph K` (`v₀` unique degree-`1` vertex, `K₀ = K.induce ({v₀}ᶜ)` vertex-transitive):

- **Step 2 (`Papers.«arxiv-2306.11883».tadpole_step2`)**: On the auxiliary bipartite graph `Δ`
  between `K₀`-vertex sets `A` in `Γ' = Γ.deleteEdges Y'` and bridging edges `B_ext` in `Γ'`,
  weighted by `w (.inl a) = (repESym K₀ (Γ'.induce a)).toNat` (bounded by
  `|E(K₀)| * |X' ∩ E(Γ'.induce a)|` via `theoremKL_edgeTransversal`) and `w (.inr b) = 1`, takes
  `Δ.canonicalBipartiteVertexCover` and transports minimal `(Aut (Γ'.induce a₀))`-invariant edge
  transversals across `(Aut Γ')`-orbits of `Q' ∩ A` to obtain a finite `(Aut Γ)`-invariant edge
  transversal `Y''` of `K` in `Γ'` with `Y''.ncard ≤ X'.ncard * (K.edgeSet.ncard - 1)`.

## Main declarations

- `Papers.«arxiv-2306.11883».tadpole_step2`
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph
open scoped BigOperators

/-! ### 1. Subgraph and Isomorphism Transport Helpers -/

section Helpers

private def isoMapSubgraph {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (S : G.Subgraph) :
    (S.map φ.toHom).coe ≃g S.coe where
  toEquiv :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, x, hx, rfl⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x) }
  map_rel_iff' := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    change S.Adj (φ.symm y₁) (φ.symm y₂) ↔ (S.map φ.toHom).Adj y₁ y₂
    simp only [Subgraph.map, Relation.Map]
    exact ⟨fun hadj ↦ ⟨φ.symm y₁, φ.symm y₂, hadj, φ.apply_symm_apply y₁, φ.apply_symm_apply y₂⟩,
      fun ⟨_, _, hadj, ha, hb⟩ ↦ by simpa [← ha, ← hb] using hadj⟩

private def isoInduceOfImage {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) {a b : Set V}
    (h : φ '' a = b) : G.induce a ≃g G.induce b where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, h ▸ ⟨x, hx, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        rw [← h] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
  map_rel_iff' := φ.map_rel_iff

private lemma map_val_map_isoInduceOfImage {V : Type*} {G : SimpleGraph V} (φ : G ≃g G)
    {a b : Set V} (h : φ '' a = b) (Z : Set (Sym2 a)) :
    Sym2.map Subtype.val '' (Sym2.map (isoInduceOfImage φ h) '' Z) =
      Sym2.map φ '' (Sym2.map Subtype.val '' Z) := by
  rw [← Set.image_comp, ← Set.image_comp]
  refine Set.image_congr fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => rfl

private lemma subgraph_verts_ncard_eq_of_iso {V W : Type*} {Γ : SimpleGraph V}
    {K₀ : SimpleGraph W} [Finite W] {S : Γ.Subgraph} (e : S.coe ≃g K₀) :
    S.verts.Finite ∧ S.verts.ncard = Nat.card W := by
  have hfin : S.verts.Finite := Set.finite_coe_iff.mp (Finite.of_equiv W e.toEquiv.symm)
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv]

end Helpers

/-! ### 2. Step 2: Dulmage–Mendelsohn Cover and Orbit-Equivariant Transport -/

section StepTwo

private def deltaEquiv {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) :
    (Set V ⊕ Sym2 V) ≃ (Set V ⊕ Sym2 V) :=
  Equiv.sumCongr
    { toFun := fun s ↦ φ '' s
      invFun := fun s ↦ φ.symm '' s
      left_inv := fun s ↦ by dsimp only; ext x; simp
      right_inv := fun s ↦ by dsimp only; ext x; simp }
    { toFun := Sym2.map φ
      invFun := Sym2.map φ.symm
      left_inv := fun e ↦ by
        rw [Sym2.map_map]
        have hc : (⇑φ.symm ∘ ⇑φ : V → V) = id := funext φ.symm_apply_apply
        rw [hc, Sym2.map_id]; rfl
      right_inv := fun e ↦ by
        rw [Sym2.map_map]
        have hc : (⇑φ ∘ ⇑φ.symm : V → V) = id := funext φ.apply_symm_apply
        rw [hc, Sym2.map_id]; rfl }

private def step2A {V W : Type*} {K : SimpleGraph W} (v₀ : W) (Γ' : SimpleGraph V) :
    Set (Set V) :=
  {a : Set V | ∃ S : Γ'.Subgraph, Nonempty (S.coe ≃g K.induce ({v₀}ᶜ : Set W)) ∧ S.verts = a}

private def step2B {V W : Type*} {K : SimpleGraph W} (v₀ : W) (Γ' : SimpleGraph V) :
    Set (Sym2 V) :=
  {e : Sym2 V | e ∈ Γ'.edgeSet ∧ ∃ a ∈ step2A (K := K) v₀ Γ', ∃ u w : V,
    e = s(u, w) ∧ u ∈ a ∧ w ∉ a}

private noncomputable def step2W {V W : Type*} {K : SimpleGraph W} (v₀ : W)
    (Γ' : SimpleGraph V) : Set V ⊕ Sym2 V → ℕ
  | .inl a => by
      classical
      exact if a ∈ step2A (K := K) v₀ Γ' then
        (repESym (K.induce ({v₀}ᶜ : Set W)) (Γ'.induce a)).toNat
      else 1
  | .inr _ => 1

private def step2Delta {V : Type*} (A : Set (Set V)) (B_ext : Set (Sym2 V)) :
    SimpleGraph (Set V ⊕ Sym2 V) where
  Adj
    | .inl a, .inr b | .inr b, .inl a =>
        a ∈ A ∧ b ∈ B_ext ∧ ∃ u w : V, b = s(u, w) ∧ u ∈ a ∧ w ∉ a
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private lemma step2Delta_isBipartiteWith {V : Type*} (A : Set (Set V)) (B_ext : Set (Sym2 V)) :
    (step2Delta A B_ext).IsBipartiteWith (Sum.inl '' A) (Sum.inr '' B_ext) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact Sum.inl_ne_inr h.symm
  · intro u v huv
    cases u <;> cases v
    · exact huv.elim
    · exact Or.inl ⟨⟨_, huv.1, rfl⟩, ⟨_, huv.2.1, rfl⟩⟩
    · exact Or.inr ⟨⟨_, huv.2.1, rfl⟩, ⟨_, huv.1, rfl⟩⟩
    · exact huv.elim

private def step2DeltaIso {V : Type*} {Γ' : SimpleGraph V}
    (A : Set (Set V)) (B_ext : Set (Sym2 V))
    (hφ_A : ∀ (φ : Γ' ≃g Γ') (a : Set V), φ '' a ∈ A ↔ a ∈ A)
    (hφ_B : ∀ (φ : Γ' ≃g Γ') (b : Sym2 V), Sym2.map φ b ∈ B_ext ↔ b ∈ B_ext)
    (φ : Γ' ≃g Γ') : step2Delta A B_ext ≃g step2Delta A B_ext where
  toEquiv := deltaEquiv φ
  map_rel_iff' {x y} := by
    have hstep : ∀ (a : Set V) (b : Sym2 V),
        (step2Delta A B_ext).Adj (deltaEquiv φ (.inl a)) (deltaEquiv φ (.inr b)) ↔
          (step2Delta A B_ext).Adj (.inl a) (.inr b) := fun a b ↦ by
      change (φ '' a ∈ A ∧ Sym2.map φ b ∈ B_ext ∧
          ∃ u w : V, Sym2.map φ b = s(u, w) ∧ u ∈ φ '' a ∧ w ∉ φ '' a) ↔
        (a ∈ A ∧ b ∈ B_ext ∧ ∃ u w : V, b = s(u, w) ∧ u ∈ a ∧ w ∉ a)
      rw [hφ_A φ a, hφ_B φ b]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨u, w, hbw, hu, hw⟩
        refine ⟨φ.symm u, φ.symm w, ?_, ?_, fun hmem ↦ hw ⟨φ.symm w, hmem, φ.apply_symm_apply w⟩⟩
        · have hmap := congrArg (Sym2.map φ.symm) hbw
          rw [Sym2.map_map, show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply,
            Sym2.map_id] at hmap
          exact hmap
        · obtain ⟨t, ht, htu⟩ := hu; simpa [← htu] using ht
      · rintro ⟨u, w, rfl, hu, hw⟩
        exact ⟨φ u, φ w, rfl, ⟨u, hu, rfl⟩, fun ⟨t, ht, htw⟩ ↦ hw (φ.injective htw ▸ ht)⟩
    cases x <;> cases y
    · exact Iff.rfl
    · exact hstep _ _
    · simpa only [adj_comm] using hstep _ _
    · exact Iff.rfl

private def pushInduceSubgraph {V : Type*} {Γ' : SimpleGraph V} {a : Set V}
    (S₀ : (Γ'.induce a).Subgraph) : Γ'.Subgraph where
  verts := Subtype.val '' S₀.verts
  Adj x y := ∃ hx hy, S₀.Adj ⟨x, hx⟩ ⟨y, hy⟩
  adj_sub := by rintro x y ⟨_, _, hadj⟩; exact S₀.adj_sub hadj
  edge_vert := by rintro x y ⟨hx, _, hadj⟩; exact ⟨⟨x, hx⟩, S₀.edge_vert hadj, rfl⟩
  symm := ⟨by rintro x y ⟨hx, hy, h⟩; exact ⟨hy, hx, S₀.adj_symm h⟩⟩

private noncomputable def pushInduceSubgraphIso {V W : Type*} {Γ' : SimpleGraph V} {a : Set V}
    {K₀ : SimpleGraph W} (S₀ : (Γ'.induce a).Subgraph) (e₀ : S₀.coe ≃g K₀) :
    (pushInduceSubgraph S₀).coe ≃g K₀ where
  toEquiv :=
    { toFun := fun ⟨_, hx⟩ ↦ e₀ ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      invFun := fun y ↦ ⟨(e₀.symm y).1.1, (e₀.symm y).1, (e₀.symm y).2, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext
        ((congrArg (fun t : S₀.verts ↦ t.1.1)
          (e₀.symm_apply_apply ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩)).trans
          (Classical.choose_spec hx).2)
      right_inv := fun y ↦ by
        have hx : (e₀.symm y).1.1 ∈ (pushInduceSubgraph S₀).verts :=
          ⟨(e₀.symm y).1, (e₀.symm y).2, rfl⟩
        have hsub : (⟨Classical.choose hx, (Classical.choose_spec hx).1⟩ : S₀.verts) =
            e₀.symm y :=
          Subtype.ext (Subtype.ext (Classical.choose_spec hx).2)
        exact (congrArg e₀ hsub).trans (e₀.apply_symm_apply y) }
  map_rel_iff' := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    change K₀.Adj (e₀ ⟨Classical.choose hx₁, (Classical.choose_spec hx₁).1⟩)
        (e₀ ⟨Classical.choose hx₂, (Classical.choose_spec hx₂).1⟩) ↔
      ∃ h₁ h₂, S₀.Adj ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
    rw [e₀.map_rel_iff]
    constructor
    · intro hadj
      have hx₁a : x₁ ∈ a := (Classical.choose_spec hx₁).2 ▸ (Classical.choose hx₁).2
      have hx₂a : x₂ ∈ a := (Classical.choose_spec hx₂).2 ▸ (Classical.choose hx₂).2
      have h1 : (⟨x₁, hx₁a⟩ : a) = Classical.choose hx₁ :=
        Subtype.ext (Classical.choose_spec hx₁).2.symm
      have h2 : (⟨x₂, hx₂a⟩ : a) = Classical.choose hx₂ :=
        Subtype.ext (Classical.choose_spec hx₂).2.symm
      exact ⟨hx₁a, hx₂a, by rw [h1, h2]; exact hadj⟩
    · rintro ⟨h₁, h₂, hadj⟩
      have h1 : Classical.choose hx₁ = ⟨x₁, h₁⟩ := Subtype.ext (Classical.choose_spec hx₁).2
      have h2 : Classical.choose hx₂ = ⟨x₂, h₂⟩ := Subtype.ext (Classical.choose_spec hx₂).2
      change S₀.Adj (Classical.choose hx₁) (Classical.choose hx₂)
      rw [h1, h2]; exact hadj

private lemma step2_cover_weight_le {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) {Γ' : SimpleGraph V}
    {X' : Set (Sym2 V)} (hX'_fin : X'.Finite) (hX'_trans : IsEdgeTransversal K Γ' X')
    (hdisj : ∀ S₁ S₂ : Γ'.Subgraph,
      Nonempty (S₁.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
      Nonempty (S₂.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
      S₁.verts = S₂.verts ∨ Disjoint S₁.verts S₂.verts)
    (hrepESym_a : ∀ a ∈ step2A (K := K) v₀ Γ',
      repESym (K.induce ({v₀}ᶜ : Set W)) (Γ'.induce a) ≠ ⊤ ∧
        1 ≤ (repESym (K.induce ({v₀}ᶜ : Set W)) (Γ'.induce a)).toNat)
    (hcopy_a : ∀ a ∈ step2A (K := K) v₀ Γ',
      Nonempty ((K.induce ({v₀}ᶜ : Set W)).Copy (Γ'.induce a))) :
    ∃ Q : Set (Set V ⊕ Sym2 V), Q.Finite ∧
      (step2Delta (step2A (K := K) v₀ Γ') (step2B (K := K) v₀ Γ')).IsVertexCover Q ∧
      ∀ hQ : Q.Finite,
        ∑ v ∈ hQ.toFinset, step2W (K := K) v₀ Γ' v ≤
          (K.induce ({v₀}ᶜ : Set W)).edgeSet.ncard * X'.ncard := by
  classical
  have _ : Finite W := hK.finite
  let K₀ := K.induce ({v₀}ᶜ : Set W)
  let A := step2A (K := K) v₀ Γ'
  let B_ext := step2B (K := K) v₀ Γ'
  let wΔ := step2W (K := K) v₀ Γ'
  have hK₀_pos : 0 < K₀.edgeSet.ncard := by
    have h3 := hK.three_le_ncard_edgeSet_induce_compl hv₀
    change 3 ≤ K₀.edgeSet.ncard at h3
    omega
  have hA_fin : ∀ a ∈ A, a.Finite := by
    rintro _ ⟨S, ⟨eS⟩, rfl⟩
    exact (subgraph_verts_ncard_eq_of_iso eS).1
  let edgesIn : Set V → Set (Sym2 V) := fun a ↦
    Sym2.map (Subtype.val : a → V) '' (Γ'.induce a).edgeSet
  let preX : ∀ a : Set V, Set (Sym2 a) := fun a ↦
    (Sym2.map (Subtype.val : a → V)) ⁻¹' X' ∩ (Γ'.induce a).edgeSet
  have hedgesIn_disj : ∀ {a₁ a₂ : Set V} {e : Sym2 V},
      a₁ ∈ A → a₂ ∈ A → e ∈ edgesIn a₁ → e ∈ edgesIn a₂ → a₁ = a₂ := by
    rintro a₁ a₂ e ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩ ⟨e₁, _, heq1⟩ ⟨e₂, _, heq2⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    have hx₁_mem : x₁.1 ∈ Sym2.map Subtype.val s(x₁, y₁) := by simp
    rw [heq1, ← heq2] at hx₁_mem
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    rw [Sym2.map_mk, Sym2.mem_iff] at hx₁_mem
    have hx₁_2 : x₁.1 ∈ S₂.verts := hx₁_mem.elim (fun h ↦ h ▸ x₂.2) (fun h ↦ h ▸ y₂.2)
    rcases hdisj S₁ S₂ hS₁ hS₂ with heq_v | hdisj_v
    · exact heq_v
    · exact (Set.disjoint_left.mp hdisj_v x₁.2 hx₁_2).elim
  have hedgesIn_disj_B : ∀ {a : Set V} {b : Sym2 V},
      a ∈ A → b ∈ B_ext → b ∈ edgesIn a → False := by
    rintro a b ⟨S, hS, rfl⟩ ⟨_, a₀, ⟨S₀, hS₀, rfl⟩, u, w, rfl, hu, hw⟩ ⟨e₀, _, heq⟩
    induction e₀ using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    have huS : u ∈ S.verts ∧ w ∈ S.verts := by
      rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨hx ▸ x.2, hy ▸ y.2⟩
      · exact ⟨hy ▸ y.2, hx ▸ x.2⟩
    rcases hdisj S S₀ hS hS₀ with heq_v | hdisj_v
    · rw [heq_v] at huS; exact hw huS.2
    · exact Set.disjoint_left.mp hdisj_v huS.1 hu
  let Q_A : Set (Set V) := {a ∈ A | IsEdgeTransversal K₀ (Γ'.induce a) (preX a)}
  let Q_B : Set (Sym2 V) := X' ∩ B_ext
  let Q : Set (Set V ⊕ Sym2 V) := (Sum.inl '' Q_A) ∪ (Sum.inr '' Q_B)
  have hQ_A_ex : ∀ a ∈ Q_A, (X' ∩ edgesIn a).Nonempty := fun a ⟨haA, ha_trans⟩ ↦ by
    obtain ⟨f⟩ := hcopy_a a haA
    obtain ⟨e, he_pre, _⟩ := (isEdgeTransversal_iff_forall_copy.mp ha_trans).2 f
    exact ⟨Sym2.map Subtype.val e, he_pre.1, e, he_pre.2, rfl⟩
  have hQ_A_fin : Q_A.Finite := by
    let pick : Q_A → hX'_fin.toFinset := fun a ↦
      ⟨Classical.choose (hQ_A_ex a.1 a.2),
        hX'_fin.mem_toFinset.mpr (Classical.choose_spec (hQ_A_ex a.1 a.2)).1⟩
    have hpick_inj : Function.Injective pick := fun a₁ a₂ h ↦ by
      have hmem1 := (Classical.choose_spec (hQ_A_ex a₁.1 a₁.2)).2
      have hmem2 := (Classical.choose_spec (hQ_A_ex a₂.1 a₂.2)).2
      have heq : Classical.choose (hQ_A_ex a₁.1 a₁.2) =
          Classical.choose (hQ_A_ex a₂.1 a₂.2) := congrArg Subtype.val h
      rw [heq] at hmem1
      exact Subtype.ext (hedgesIn_disj a₁.2.1 a₂.2.1 hmem1 hmem2)
    have _ : Finite Q_A := Finite.of_injective pick hpick_inj
    exact Set.toFinite Q_A
  have hQ_B_fin : Q_B.Finite := hX'_fin.subset Set.inter_subset_left
  have hQ_fin : Q.Finite := (hQ_A_fin.image Sum.inl).union (hQ_B_fin.image Sum.inr)
  have hQ_cov : (step2Delta A B_ext).IsVertexCover Q := by
    have hside : ∀ {a : Set V} {b : Sym2 V},
        (step2Delta A B_ext).Adj (.inl a) (.inr b) → (Sum.inl a ∈ Q ∨ Sum.inr b ∈ Q) := by
      rintro a b ⟨haA, hbB, u, w, rfl, hua, hwa⟩
      by_cases hbX : s(u, w) ∈ X'
      · exact Or.inr (Or.inr ⟨s(u, w), ⟨hbX, hbB⟩, rfl⟩)
      · refine Or.inl (Or.inl ⟨a, ⟨haA, isEdgeTransversal_iff.mpr
          ⟨Set.inter_subset_right, fun S₀ ⟨e₀⟩ ↦ ?_⟩⟩, rfl⟩)
        let S : Γ'.Subgraph := pushInduceSubgraph S₀
        have hiso_S : S.coe ≃g K₀ := pushInduceSubgraphIso S₀ e₀
        obtain ⟨S_a, ⟨eSa⟩, rfl⟩ := haA
        have hS_verts : S.verts = S_a.verts := by
          rcases hdisj S S_a ⟨hiso_S⟩ ⟨eSa⟩ with heq | hdisj_S
          · exact heq
          · exfalso
            obtain ⟨z₀⟩ := (hK.connected_induce_compl hv₀).nonempty
            exact Set.disjoint_left.mp hdisj_S ⟨(e₀.symm z₀).1, (e₀.symm z₀).2, rfl⟩
              (e₀.symm z₀).1.2
        obtain ⟨S', hS', hS'_edge, _⟩ :=
          hK.exists_iso_extend_edge hv₀ ⟨hiso_S⟩ (hS_verts ▸ hua) (hS_verts ▸ hwa) hbB.1
        obtain ⟨e, heX', heS'⟩ := (isEdgeTransversal_iff.mp hX'_trans).2 S' hS'
        rw [hS'_edge, Set.mem_insert_iff] at heS'
        rcases heS' with rfl | heS
        · exact (hbX heX').elim
        · have heS_edge : e ∈ Sym2.map Subtype.val '' S₀.edgeSet := by
            induction e using Sym2.ind with | _ x y =>
            rw [Subgraph.mem_edgeSet] at heS
            obtain ⟨hx, hy, hadj⟩ := heS
            exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩
          obtain ⟨e', he'S₀, he'_eq⟩ := heS_edge
          exact ⟨e', ⟨by rw [Set.mem_preimage, he'_eq]; exact heX', S₀.edgeSet_subset he'S₀⟩,
            he'S₀⟩
    intro u v huv
    cases u <;> cases v
    · exact huv.elim
    · exact hside huv
    · exact (hside huv.symm).symm
    · exact huv.elim
  refine ⟨Q, hQ_fin, hQ_cov, fun hQ ↦ ?_⟩
  let QA_fin : Finset (Set V) := hQ_A_fin.toFinset
  let QB_fin : Finset (Sym2 V) := hQ_B_fin.toFinset
  have hsplit : hQ.toFinset = (QA_fin.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      (QB_fin.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk, Q, QA_fin, QB_fin]
    cases v <;> simp
  have hdisj_map : Disjoint (QA_fin.map ⟨Sum.inl, Sum.inl_injective⟩)
      (QB_fin.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro v h₁ h₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp h₂
    cases h
  rw [hsplit, Finset.sum_union hdisj_map, Finset.sum_map, Finset.sum_map]
  have hsumA : ∑ a ∈ QA_fin, wΔ (.inl a) ≤
      ∑ a ∈ QA_fin, (X' ∩ edgesIn a).ncard * K₀.edgeSet.ncard := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha_mem := hQ_A_fin.mem_toFinset.mp ha
    have haA : a ∈ A := ha_mem.1
    have _ : Finite a := Set.finite_coe_iff.mp (hA_fin a haA)
    have hpre_fin : (preX a).Finite :=
      (hX'_fin.preimage (Sym2.map.injective Subtype.val_injective).injOn).subset
        Set.inter_subset_left
    obtain ⟨Z, _, hZ_aut, hZ_trans, hZ_card⟩ := theoremKL_edgeTransversal hpre_fin ha_mem.2
    have hsym_le : repESym K₀ (Γ'.induce a) ≤ (Z.ncard : ℕ∞) :=
      (IsSymEdgeTransversal.repESym_le (isSymEdgeTransversal_iff.mpr ⟨hZ_trans, hZ_aut⟩)).trans_eq
        (Set.toFinite Z).cast_ncard_eq.symm
    have hle_toNat : wΔ (.inl a) ≤ Z.ncard := by
      change (if a ∈ A then (repESym K₀ (Γ'.induce a)).toNat else 1) ≤ Z.ncard
      simp only [haA, ↓reduceIte]
      have hcoe : ((repESym K₀ (Γ'.induce a)).toNat : ℕ∞) = repESym K₀ (Γ'.induce a) :=
        ENat.natCast_toNat (hrepESym_a a haA).1
      rw [← hcoe, Nat.cast_le] at hsym_le
      exact hsym_le
    have hpre_eq : (preX a).ncard = (X' ∩ edgesIn a).ncard := by
      have himg : Sym2.map (Subtype.val : a → V) '' preX a = X' ∩ edgesIn a := by
        ext e
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, preX, edgesIn]
        constructor
        · rintro ⟨e₀, ⟨he₀X, he₀G⟩, rfl⟩; exact ⟨he₀X, e₀, he₀G, rfl⟩
        · rintro ⟨heX, e₀, he₀G, rfl⟩; exact ⟨e₀, ⟨heX, he₀G⟩, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    rw [← hpre_eq]
    exact hle_toNat.trans hZ_card
  have hsumB : ∑ _b ∈ QB_fin, wΔ (.inr _b) ≤ QB_fin.card * K₀.edgeSet.ncard := by
    simp only [wΔ, step2W, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_left QB_fin.card hK₀_pos
  have hdisj_parts : (QA_fin : Set (Set V)).PairwiseDisjoint
      fun a ↦ (hX'_fin.subset Set.inter_subset_left : (X' ∩ edgesIn a).Finite).toFinset := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Set.Finite.mem_toFinset] at he₁ he₂
    exact hne (hedgesIn_disj (hQ_A_fin.mem_toFinset.mp ha₁).1
      (hQ_A_fin.mem_toFinset.mp ha₂).1 he₁.2 he₂.2)
  let hitSet : Finset (Sym2 V) :=
    QA_fin.biUnion fun a ↦
      (hX'_fin.subset (Set.inter_subset_left (s := X') (t := edgesIn a))).toFinset
  have hdisj_AB : Disjoint hitSet QB_fin := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨a, ha, hea⟩ := Finset.mem_biUnion.mp he1
    rw [Set.Finite.mem_toFinset] at hea
    exact hedgesIn_disj_B (hQ_A_fin.mem_toFinset.mp ha).1
      (hQ_B_fin.mem_toFinset.mp he2).2 hea.2
  have hsub_X' : hitSet ∪ QB_fin ⊆ hX'_fin.toFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp he1
      exact hX'_fin.mem_toFinset.mpr ((Set.Finite.mem_toFinset _).mp hea).1
    · exact hX'_fin.mem_toFinset.mpr (hQ_B_fin.mem_toFinset.mp he2).1
  have hcard_le : (∑ a ∈ QA_fin, (X' ∩ edgesIn a).ncard) + QB_fin.card ≤ X'.ncard := by
    have hsum_hit : ∑ a ∈ QA_fin, (X' ∩ edgesIn a).ncard = hitSet.card := by
      rw [Finset.card_biUnion fun a ha b hb h ↦ hdisj_parts ha hb h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hsum_hit, ← Finset.card_union_of_disjoint hdisj_AB, ← hX'_fin.coe_toFinset,
      Set.ncard_coe_finset]
    exact Finset.card_le_card hsub_X'
  calc (∑ a ∈ QA_fin, wΔ (.inl a)) + ∑ b ∈ QB_fin, wΔ (.inr b)
      ≤ (∑ a ∈ QA_fin, (X' ∩ edgesIn a).ncard * K₀.edgeSet.ncard) +
          QB_fin.card * K₀.edgeSet.ncard := Nat.add_le_add hsumA hsumB
    _ = ((∑ a ∈ QA_fin, (X' ∩ edgesIn a).ncard) + QB_fin.card) * K₀.edgeSet.ncard := by
        rw [← Finset.sum_mul, ← add_mul]
    _ ≤ X'.ncard * K₀.edgeSet.ncard := Nat.mul_le_mul_right _ hcard_le
    _ = K₀.edgeSet.ncard * X'.ncard := mul_comm _ _

private lemma step2_orbit_transport {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) {Γ : SimpleGraph V}
    {Y' : Set (Sym2 V)} (hY'_aut : IsAutInvariantEdges Γ Y')
    (hA_fin : ∀ a ∈ step2A (K := K) v₀ (Γ.deleteEdges Y'), a.Finite)
    (hφ_A : ∀ (φ : (Γ.deleteEdges Y') ≃g (Γ.deleteEdges Y')) (a : Set V),
      φ '' a ∈ step2A (K := K) v₀ (Γ.deleteEdges Y') ↔
        a ∈ step2A (K := K) v₀ (Γ.deleteEdges Y'))
    (hrepESym_a : ∀ a ∈ step2A (K := K) v₀ (Γ.deleteEdges Y'),
      repESym (K.induce ({v₀}ᶜ : Set W)) ((Γ.deleteEdges Y').induce a) ≠ ⊤ ∧
        1 ≤ (repESym (K.induce ({v₀}ᶜ : Set W)) ((Γ.deleteEdges Y').induce a)).toNat)
    {Q' : Set (Set V ⊕ Sym2 V)} (hQ'_fin : Q'.Finite)
    (hQ'_cov : (step2Delta (step2A (K := K) v₀ (Γ.deleteEdges Y'))
      (step2B (K := K) v₀ (Γ.deleteEdges Y'))).IsVertexCover Q')
    (hQ'_sub : Q' ⊆ (Sum.inl '' step2A (K := K) v₀ (Γ.deleteEdges Y')) ∪
      (Sum.inr '' step2B (K := K) v₀ (Γ.deleteEdges Y')))
    (hQ'_inv : ∀ φ : (Γ.deleteEdges Y') ≃g (Γ.deleteEdges Y'), deltaEquiv φ '' Q' = Q') :
    ∃ Y'' : Set (Sym2 V), Y''.Finite ∧ IsAutInvariantEdges Γ Y'' ∧
      IsEdgeTransversal K (Γ.deleteEdges Y') Y'' ∧
      Y''.ncard ≤ ∑ v ∈ hQ'_fin.toFinset, step2W (K := K) v₀ (Γ.deleteEdges Y') v := by
  classical
  have _ : Finite W := hK.finite
  let K₀ := K.induce ({v₀}ᶜ : Set W)
  let Γ' := Γ.deleteEdges Y'
  let A := step2A (K := K) v₀ Γ'
  let B_ext := step2B (K := K) v₀ Γ'
  let wΔ := step2W (K := K) v₀ Γ'
  have hK₀_ne_bot : K₀ ≠ ⊥ := fun hbot ↦ by
    have h3 := hK.three_le_ncard_edgeSet_induce_compl hv₀
    change 3 ≤ K₀.edgeSet.ncard at h3
    simp [K₀, hbot] at h3
  let Q'_A : Set (Set V) := Sum.inl ⁻¹' Q'
  let Q'_B : Set (Sym2 V) := Sum.inr ⁻¹' Q'
  have hQ'_A_sub : Q'_A ⊆ A := fun a ha ↦ by
    rcases hQ'_sub ha with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
    · exact Sum.inl.inj heq ▸ ha'
    · exact (Sum.inr_ne_inl heq).elim
  have hQ'_B_sub : Q'_B ⊆ B_ext := fun b hb ↦ by
    rcases hQ'_sub hb with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
    · exact (Sum.inl_ne_inr heq).elim
    · exact Sum.inr.inj heq ▸ hb'
  have hQ'_A_fin : Q'_A.Finite := hQ'_fin.preimage Sum.inl_injective.injOn
  have hQ'_B_fin : Q'_B.Finite := hQ'_fin.preimage Sum.inr_injective.injOn
  let _ : MulAction (Γ' ≃g Γ') (Set V) :=
    { smul := fun φ a ↦ φ '' a
      one_smul := fun a ↦ Set.image_id a
      mul_smul := fun φ ψ a ↦ by
        change (⇑(φ * ψ) : V → V) '' a = ⇑φ '' (⇑ψ '' a)
        rw [RelIso.coe_mul, Set.image_comp] }
  let orbRep : Set V → Set V := fun a ↦
    Classical.choose (⟨a, @MulAction.mem_orbit_self (Γ' ≃g Γ') _ _ _ a⟩ :
      (MulAction.orbit (Γ' ≃g Γ') a).Nonempty)
  have horbRep_mem : ∀ a : Set V, orbRep a ∈ MulAction.orbit (Γ' ≃g Γ') a := fun a ↦
    Classical.choose_spec (⟨a, @MulAction.mem_orbit_self (Γ' ≃g Γ') _ _ _ a⟩ :
      (MulAction.orbit (Γ' ≃g Γ') a).Nonempty)
  have horbRep_smul : ∀ (φ : Γ' ≃g Γ') (a : Set V), orbRep (φ '' a) = orbRep a := fun φ a ↦ by
    have heq : MulAction.orbit (Γ' ≃g Γ') (φ '' a) = MulAction.orbit (Γ' ≃g Γ') a :=
      MulAction.orbit_smul φ a
    simp only [orbRep, heq]
  have horbRep_A : ∀ a ∈ A, orbRep a ∈ A := fun a ha ↦ by
    obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (horbRep_mem a)
    change φ '' a = orbRep a at hφ
    rw [← hφ]; exact (hφ_A φ a).mpr ha
  let baseTrans : Set V → Set (Sym2 V) := fun a₀ ↦
    if _h : a₀ ∈ A then
      Sym2.map Subtype.val '' Classical.choose
        (exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_bot (Γ := Γ'.induce a₀) hK₀_ne_bot)
    else ∅
  have hbaseTrans_spec : ∀ {a₀ : Set V} (ha₀ : a₀ ∈ A),
      (baseTrans a₀).Finite ∧ baseTrans a₀ ⊆ Γ'.edgeSet ∧ (baseTrans a₀).ncard = wΔ (.inl a₀) ∧
      IsAutInvariantEdges (Γ'.induce a₀)
        ((Sym2.map (Subtype.val : a₀ → V)) ⁻¹' baseTrans a₀ ∩ (Γ'.induce a₀).edgeSet) ∧
      IsEdgeTransversal K₀ (Γ'.induce a₀)
        ((Sym2.map (Subtype.val : a₀ → V)) ⁻¹' baseTrans a₀ ∩ (Γ'.induce a₀).edgeSet) := by
    intro a₀ ha₀
    let Z₀ := Classical.choose
      (exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_bot (Γ := Γ'.induce a₀) hK₀_ne_bot)
    have hZ₀ := Classical.choose_spec
      (exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_bot (Γ := Γ'.induce a₀) hK₀_ne_bot)
    have hZ₀_sym : IsSymEdgeTransversal K₀ (Γ'.induce a₀) Z₀ := hZ₀.1
    have hZ₀_trans : IsEdgeTransversal K₀ (Γ'.induce a₀) Z₀ :=
      (isSymEdgeTransversal_iff.mp hZ₀_sym).1
    have hZ₀_aut : IsAutInvariantEdges (Γ'.induce a₀) Z₀ :=
      (isSymEdgeTransversal_iff.mp hZ₀_sym).2
    have hZ₀_sub : Z₀ ⊆ (Γ'.induce a₀).edgeSet := (isEdgeTransversal_iff.mp hZ₀_trans).1
    have hZ₀_pre : (Sym2.map (Subtype.val : a₀ → V) ⁻¹' (Sym2.map Subtype.val '' Z₀)) ∩
        (Γ'.induce a₀).edgeSet = Z₀ := by
      rw [Set.preimage_image_eq _ (Sym2.map.injective Subtype.val_injective)]
      exact Set.inter_eq_left.mpr hZ₀_sub
    have _ : Finite a₀ := Set.finite_coe_iff.mp (hA_fin a₀ ha₀)
    have hZ₀_fin : Z₀.Finite := (Set.toFinite (Γ'.induce a₀).edgeSet).subset hZ₀_sub
    have hbase_eq : baseTrans a₀ = Sym2.map Subtype.val '' Z₀ := by simp [baseTrans, ha₀, Z₀]
    have hbase_Γ' : baseTrans a₀ ⊆ Γ'.edgeSet := by
      rw [hbase_eq]
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with | _ x y =>
      exact hZ₀_sub he
    refine ⟨hbase_eq ▸ hZ₀_fin.image _, hbase_Γ', ?_, ?_, ?_⟩
    · rw [hbase_eq, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      change Z₀.ncard = if a₀ ∈ A then (repESym K₀ (Γ'.induce a₀)).toNat else 1
      simp only [ha₀, ↓reduceIte]
      have henc : (Z₀.ncard : ℕ∞) = repESym K₀ (Γ'.induce a₀) := by
        rw [hZ₀_fin.cast_ncard_eq, hZ₀.2]
      exact Nat.cast_injective (henc.trans (ENat.natCast_toNat (hrepESym_a a₀ ha₀).1).symm)
    · rw [hbase_eq, hZ₀_pre]; exact hZ₀_aut
    · rw [hbase_eq, hZ₀_pre]; exact hZ₀_trans
  let piece : Set V → Set (Sym2 V) := fun a ↦
    if _ha : a ∈ A then
      Sym2.map (Classical.choose (MulAction.mem_orbit_iff.mp (horbRep_mem a))).symm ''
        baseTrans (orbRep a)
    else ∅
  have hpiece_eq : ∀ {a : Set V} (ha : a ∈ A) (ψ : Γ' ≃g Γ'),
      ψ '' orbRep a = a → piece a = Sym2.map ψ '' baseTrans (orbRep a) := by
    intro a ha ψ hψ
    let a₀ := orbRep a
    have ha₀ : a₀ ∈ A := horbRep_A a ha
    have hφ_a : ∃ φ : Γ' ≃g Γ', φ '' a = a₀ := MulAction.mem_orbit_iff.mp (horbRep_mem a)
    let φ₁ := Classical.choose hφ_a
    have hφ₁ : φ₁ '' a = a₀ := Classical.choose_spec hφ_a
    have hpiece_def : piece a = Sym2.map (φ₁.symm : V → V) '' baseTrans a₀ := by
      simp [piece, ha, a₀, φ₁]
    have hinv1 : (φ₁.symm : V → V) '' a₀ = a := by
      rw [← hφ₁, ← Set.image_comp]; ext x; simp
    have hinv2 : (ψ.symm : V → V) '' a = a₀ := by
      conv_lhs => rw [← hψ, ← Set.image_comp]
      ext x
      simp only [Set.mem_image, Function.comp_apply, RelIso.symm_apply_apply, exists_eq_right, a₀]
    have himg_α : ((ψ.symm * φ₁.symm : Γ' ≃g Γ') : V → V) '' a₀ = a₀ := by
      change (⇑ψ.symm ∘ ⇑φ₁.symm) '' a₀ = a₀
      rw [Set.image_comp (⇑ψ.symm) (⇑φ₁.symm) a₀, hinv1, hinv2]
    let α : Γ'.induce a₀ ≃g Γ'.induce a₀ := isoInduceOfImage (ψ.symm * φ₁.symm) himg_α
    let Z₀ := (Sym2.map (Subtype.val : a₀ → V)) ⁻¹' baseTrans a₀ ∩ (Γ'.induce a₀).edgeSet
    have hbase_sub : baseTrans a₀ = Sym2.map Subtype.val '' Z₀ := by
      ext e
      simp only [baseTrans, ha₀, ↓reduceDIte, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
        Z₀]
      have hspec := Classical.choose_spec
        (exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_bot (Γ := Γ'.induce a₀) hK₀_ne_bot)
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        exact ⟨e₀, ⟨⟨e₀, he₀, rfl⟩,
          (isEdgeTransversal_iff.mp (isSymEdgeTransversal_iff.mp hspec.1).1).1 he₀⟩, rfl⟩
      · rintro ⟨_, ⟨⟨e₁, he₁, heq⟩, _⟩, rfl⟩
        exact ⟨e₁, he₁, heq⟩
    have hZ₀_inv : Sym2.map α '' Z₀ = Z₀ :=
      (isAutInvariantEdges_iff.mp (hbaseTrans_spec ha₀).2.2.2.1).2 α
    have hmap_base : Sym2.map (ψ.symm * φ₁.symm : Γ' ≃g Γ') '' baseTrans a₀ = baseTrans a₀ := by
      rw [hbase_sub, (map_val_map_isoInduceOfImage (ψ.symm * φ₁.symm) himg_α Z₀).symm, hZ₀_inv]
    rw [hpiece_def]
    calc Sym2.map (φ₁.symm : V → V) '' baseTrans a₀
        = Sym2.map (ψ : V → V) '' (Sym2.map (ψ.symm * φ₁.symm : Γ' ≃g Γ') '' baseTrans a₀) := by
          rw [← Set.image_comp]
          refine Set.image_congr fun e _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [Sym2.map_map]; congr 1; ext x; simp
      _ = Sym2.map ψ '' baseTrans a₀ := by rw [hmap_base]
  have hpiece_spec : ∀ {a : Set V} (ha : a ∈ A),
      (piece a).Finite ∧ piece a ⊆ Γ'.edgeSet ∧ (piece a).ncard = wΔ (.inl a) ∧
      IsEdgeTransversal K₀ (Γ'.induce a)
        ((Sym2.map (Subtype.val : a → V)) ⁻¹' piece a ∩ (Γ'.induce a).edgeSet) := fun {a} ha ↦ by
    obtain ⟨ψ, hψ⟩ := MulAction.mem_orbit_iff.mp (horbRep_mem a)
    have hψ_sym : ψ.symm '' orbRep a = a := by
      have : ψ '' a = orbRep a := hψ
      rw [← this, ← Set.image_comp]; ext x; simp
    have hsp := hbaseTrans_spec (horbRep_A a ha)
    rw [hpiece_eq ha ψ.symm hψ_sym]
    refine ⟨hsp.1.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact ψ.symm.map_mem_edgeSet_iff.mpr (hsp.2.1 he)
    · rw [Set.ncard_image_of_injective _ (Sym2.map.injective ψ.symm.injective), hsp.2.2.1]
      change (if orbRep a ∈ A then (repESym K₀ (Γ'.induce (orbRep a))).toNat else 1) =
        if a ∈ A then (repESym K₀ (Γ'.induce a)).toNat else 1
      simp only [horbRep_A a ha, ha, ↓reduceIte]
      rw [repESym_congr (Iso.refl) (isoInduceOfImage ψ.symm hψ_sym)]
    · let ι := isoInduceOfImage ψ.symm hψ_sym
      have htr := hsp.2.2.2.2.map_iso (Iso.refl) ι
      have hsub_eq :
          Sym2.map ι '' ((Sym2.map (Subtype.val : orbRep a → V) ⁻¹' baseTrans (orbRep a)) ∩
            (Γ'.induce (orbRep a)).edgeSet) =
          (Sym2.map (Subtype.val : a → V) ⁻¹' (Sym2.map ψ.symm '' baseTrans (orbRep a))) ∩
            (Γ'.induce a).edgeSet := by
        ext e
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨e₀, ⟨he₀b, he₀E⟩, rfl⟩
          refine ⟨?_, ι.map_mem_edgeSet_iff.mpr he₀E⟩
          have hval : Sym2.map Subtype.val (Sym2.map ι e₀) =
              Sym2.map ψ.symm (Sym2.map Subtype.val e₀) := by
            rw [Sym2.map_map, Sym2.map_map]; rfl
          rw [hval]
          exact ⟨_, he₀b, rfl⟩
        · rintro ⟨⟨e_base, he_base, he_eq⟩, heE⟩
          refine ⟨Sym2.map ι.symm e, ⟨?_, ι.symm.map_mem_edgeSet_iff.mpr heE⟩, ?_⟩
          · have hval : Sym2.map Subtype.val (Sym2.map ι.symm e) =
                Sym2.map ψ (Sym2.map Subtype.val e) := by
              rw [Sym2.map_map, Sym2.map_map]; congr 1
            have hcancel : Sym2.map ψ (Sym2.map ψ.symm e_base) = e_base := by
              rw [Sym2.map_map]
              have hc : (⇑ψ ∘ ⇑ψ.symm : V → V) = id := funext ψ.apply_symm_apply
              rw [hc, Sym2.map_id]; rfl
            rw [hval, ← he_eq, hcancel]
            exact he_base
          · rw [Sym2.map_map]
            have hc : (⇑ι ∘ ⇑ι.symm) = id := funext ι.apply_symm_apply
            rw [hc, Sym2.map_id]; rfl
      exact hsub_eq ▸ htr
  have hpiece_inv : ∀ (φ : Γ' ≃g Γ') {a : Set V} (ha : a ∈ A),
      Sym2.map φ '' piece a = piece (φ '' a) := fun φ {a} ha ↦ by
    have ha' : φ '' a ∈ A := (hφ_A φ a).mpr ha
    obtain ⟨ψ, hψ⟩ := MulAction.mem_orbit_iff.mp (horbRep_mem a)
    have hψ_sym : ψ.symm '' orbRep a = a := by
      have : ψ '' a = orbRep a := hψ
      rw [← this, ← Set.image_comp]; ext x; simp
    have hcomp : (φ * ψ.symm) '' orbRep (φ '' a) = φ '' a := by
      rw [horbRep_smul]
      change (⇑φ ∘ ⇑ψ.symm) '' orbRep a = φ '' a
      rw [Set.image_comp (⇑φ) (⇑ψ.symm) (orbRep a), hψ_sym]
    rw [hpiece_eq ha ψ.symm hψ_sym, hpiece_eq ha' (φ * ψ.symm) hcomp, horbRep_smul,
      ← Set.image_comp]
    refine Set.image_congr fun e _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Sym2.map_map]; rfl
  let Y'' : Set (Sym2 V) := (⋃ a ∈ Q'_A, piece a) ∪ Q'_B
  have hY''_fin : Y''.Finite :=
    (hQ'_A_fin.biUnion fun a ha ↦ (hpiece_spec (hQ'_A_sub ha)).1).union hQ'_B_fin
  have hY''_Γ' : Y'' ⊆ Γ'.edgeSet := by
    intro e he
    rcases he with heA | heB
    · obtain ⟨a, ha, hea⟩ := Set.mem_iUnion₂.mp heA
      exact (hpiece_spec (hQ'_A_sub ha)).2.1 hea
    · exact (hQ'_B_sub heB).1
  have hY''_Γ : Y'' ⊆ Γ.edgeSet :=
    hY''_Γ'.trans (by rw [edgeSet_deleteEdges]; exact Set.sdiff_subset)
  have hY''_aut : IsAutInvariantEdges Γ Y'' := by
    rw [isAutInvariantEdges_iff_forall_mem]
    refine ⟨hY''_Γ, fun φ e he ↦ ?_⟩
    let φ' : Γ' ≃g Γ' := hY'_aut.isoDeleteEdges φ
    have hQ'_A_inv : ∀ a ∈ Q'_A, φ' '' a ∈ Q'_A := fun a ha ↦ by
      have hmem : deltaEquiv φ' (.inl a) ∈ Q' := hQ'_inv φ' ▸ Set.mem_image_of_mem _ ha
      exact hmem
    have hQ'_B_inv : ∀ b ∈ Q'_B, Sym2.map φ' b ∈ Q'_B := fun b hb ↦ by
      have hmem : deltaEquiv φ' (.inr b) ∈ Q' := hQ'_inv φ' ▸ Set.mem_image_of_mem _ hb
      exact hmem
    change Sym2.map φ' e ∈ Y''
    rcases he with heA | heB
    · obtain ⟨a, ha, hea⟩ := Set.mem_iUnion₂.mp heA
      left
      refine Set.mem_iUnion₂.mpr ⟨φ' '' a, hQ'_A_inv a ha, ?_⟩
      rw [← hpiece_inv φ' (hQ'_A_sub ha)]
      exact Set.mem_image_of_mem _ hea
    · exact Or.inr (hQ'_B_inv e heB)
  have hY''_trans : IsEdgeTransversal K Γ' Y'' := by
    rw [isEdgeTransversal_iff]
    refine ⟨hY''_Γ', fun S ⟨eS⟩ ↦ ?_⟩
    have hex_u₁ : ∃ u₁_coe : S.verts, S.coe.Adj (eS.symm v₀) u₁_coe := by
      have hv1 := hv₀
      rw [Set.ncard_eq_one] at hv1
      obtain ⟨u₀, hu₀⟩ := hv1
      refine ⟨eS.symm u₀, ?_⟩
      rw [eS.symm.map_rel_iff]
      change u₀ ∈ K.neighborSet v₀
      rw [hu₀]; exact Set.mem_singleton u₀
    obtain ⟨u₁_coe, hu₁_adj⟩ := hex_u₁
    let v₁ : S.verts := eS.symm v₀
    let S₀ : Γ'.Subgraph := S.deleteVerts {v₁.1}
    have hiso_S₀ : S₀.coe ≃g K₀ := by
      let f : S₀.coe ≃g (S.coe.induce ({v₁}ᶜ : Set S.verts)) :=
        { toEquiv :=
            { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
              invFun := fun ⟨⟨x, hx⟩, hxne⟩ ↦ ⟨x, hx, fun h ↦ hxne (Subtype.ext h)⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
          map_rel_iff' := by
            rintro ⟨x, hx⟩ ⟨y, hy⟩
            simp only [Subgraph.coe_adj, induce_adj, S₀, Subgraph.deleteVerts_adj]
            exact ⟨fun h ↦ ⟨hx.1, hx.2, hy.1, hy.2, h⟩, fun h ↦ h.2.2.2.2⟩ }
      have g : (S.coe.induce ({v₁}ᶜ : Set S.verts)) ≃g K₀ :=
        { toEquiv :=
            { toFun := fun ⟨x, hx⟩ ↦ ⟨eS x, fun h ↦ hx (eS.injective (by simpa [v₁] using h))⟩
              invFun := fun ⟨y, hy⟩ ↦ ⟨eS.symm y, fun h ↦ hy (by simpa [v₁] using congrArg eS h)⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eS.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eS.apply_symm_apply y) }
          map_rel_iff' := eS.map_rel_iff }
      exact f.trans g
    let a := S₀.verts
    have haA : a ∈ A := ⟨S₀, ⟨hiso_S₀⟩, rfl⟩
    have hu₁_in : u₁_coe.1 ∈ a :=
      ⟨u₁_coe.2, fun heq ↦ (S.coe.ne_of_adj hu₁_adj) (Subtype.ext heq.symm)⟩
    let b : Sym2 V := s(u₁_coe.1, v₁.1)
    have hbΓ' : b ∈ Γ'.edgeSet := S.edgeSet_subset (hu₁_adj.symm)
    have hbB : b ∈ B_ext := ⟨hbΓ', a, haA, u₁_coe.1, v₁.1, rfl, hu₁_in, fun h ↦ h.2 rfl⟩
    have hΔ_adj : (step2Delta A B_ext).Adj (.inl a) (.inr b) :=
      ⟨haA, hbB, u₁_coe.1, v₁.1, rfl, hu₁_in, fun h ↦ h.2 rfl⟩
    rcases hQ'_cov hΔ_adj with haQ' | hbQ'
    · have ha_trans := (hpiece_spec haA).2.2.2
      let S₀_ind : (Γ'.induce a).Subgraph :=
        { verts := Set.univ
          Adj x y := S₀.Adj x.1 y.1
          adj_sub := fun h ↦ S₀.adj_sub h
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨fun _ _ h ↦ S₀.adj_symm h⟩ }
      have hiso_ind : S₀_ind.coe ≃g K₀ :=
        { toEquiv :=
            { toFun := fun x ↦ hiso_S₀ ⟨x.1.1, x.1.2⟩
              invFun := fun y ↦ ⟨⟨(hiso_S₀.symm y).1, (hiso_S₀.symm y).2⟩, trivial⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))
              right_inv := fun y ↦ by simp }
          map_rel_iff' := hiso_S₀.map_rel_iff }
      obtain ⟨e₀, he₀_pre, he₀_S⟩ := (isEdgeTransversal_iff.mp ha_trans).2 S₀_ind ⟨hiso_ind⟩
      refine ⟨Sym2.map Subtype.val e₀, Or.inl (Set.mem_iUnion₂.mpr ⟨a, haQ', he₀_pre.1⟩), ?_⟩
      induction e₀ using Sym2.ind with | _ x y =>
      exact (Subgraph.deleteVerts_adj.mp (show S₀.Adj x.1 y.1 from he₀_S)).2.2.2.2
    · exact ⟨b, Or.inr hbQ', hu₁_adj.symm⟩
  have hY''_card : Y''.ncard ≤ ∑ v ∈ hQ'_fin.toFinset, wΔ v := by
    let QA'fin := hQ'_A_fin.toFinset
    let QB'fin := hQ'_B_fin.toFinset
    have hsplit : hQ'_fin.toFinset = (QA'fin.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (QB'fin.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext v
      simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Q'_A, Q'_B, QA'fin, QB'fin]
      cases v <;> simp
    have hdisj_map : Disjoint (QA'fin.map ⟨Sum.inl, Sum.inl_injective⟩)
        (QB'fin.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro v h₁ h₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h₂
      cases h
    have hsum_Q' : ∑ v ∈ hQ'_fin.toFinset, wΔ v =
        (∑ a ∈ QA'fin, wΔ (.inl a)) + QB'fin.card := by
      rw [hsplit, Finset.sum_union hdisj_map, Finset.sum_map, Finset.sum_map]
      simp [wΔ, step2W]
    have hcard_union : Y''.ncard ≤ (⋃ a ∈ Q'_A, piece a).ncard + Q'_B.ncard :=
      Set.ncard_union_le _ _
    have hcard_biU : (⋃ a ∈ Q'_A, piece a).ncard ≤ ∑ a ∈ QA'fin, wΔ (.inl a) := by
      have hsub : (⋃ a ∈ Q'_A, piece a) ⊆
          (QA'fin.biUnion fun a ↦
            if h : a ∈ A then (hpiece_spec h).1.toFinset else ∅ : Set (Sym2 V)) := by
        intro e he
        obtain ⟨a, ha, hea⟩ := Set.mem_iUnion₂.mp he
        simp only [Finset.coe_biUnion, Set.Finite.mem_toFinset, Set.mem_iUnion,
          Finset.mem_coe, exists_prop, QA'fin]
        exact ⟨a, ha,
          by simp only [hQ'_A_sub ha, ↓reduceDIte, Set.Finite.mem_toFinset]; exact hea⟩
      have hle_bi := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at hle_bi
      refine hle_bi.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a ha ↦ ?_))
      have haA : a ∈ A := hQ'_A_sub (hQ'_A_fin.mem_toFinset.mp ha)
      simp only [haA, ↓reduceDIte]
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, (hpiece_spec haA).2.2.1]
    have hQB_card : Q'_B.ncard = QB'fin.card := by
      rw [← hQ'_B_fin.coe_toFinset, Set.ncard_coe_finset]
    rw [hsum_Q']
    omega
  exact ⟨Y'', hY''_fin, hY''_aut, hY''_trans, hY''_card⟩

/-- **Step 2 of the tadpole theorem (`DOR-PR-E.TEX` lines 446–537)**:
given a finite `(Aut Γ)`-invariant edge set `Y'` separating all `K₀`-copies in
`Γ' = Γ.deleteEdges Y'` and a finite edge transversal `X'` of `K` in `Γ'`, constructs a finite
`(Aut Γ)`-invariant edge transversal `Y''` of `K` in `Γ'` with
`Y''.ncard ≤ X'.ncard * (K.edgeSet.ncard - 1)`. -/
theorem tadpole_step2 {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) {Γ : SimpleGraph V}
    {Y' : Set (Sym2 V)} (hY'_aut : IsAutInvariantEdges Γ Y')
    {X' : Set (Sym2 V)} (hX'_fin : X'.Finite)
    (hX'_trans : IsEdgeTransversal K (Γ.deleteEdges Y') X')
    (hdisj : ∀ S₁ S₂ : (Γ.deleteEdges Y').Subgraph,
      Nonempty (S₁.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
      Nonempty (S₂.coe ≃g K.induce ({v₀}ᶜ : Set W)) →
      S₁.verts = S₂.verts ∨ Disjoint S₁.verts S₂.verts) :
    ∃ Y'' : Set (Sym2 V), Y''.Finite ∧ IsAutInvariantEdges Γ Y'' ∧
      IsEdgeTransversal K (Γ.deleteEdges Y') Y'' ∧
      Y''.ncard ≤ X'.ncard * (K.edgeSet.ncard - 1) := by
  classical
  have _ : Finite W := hK.finite
  let K₀ := K.induce ({v₀}ᶜ : Set W)
  have hK₀_ne_bot : K₀ ≠ ⊥ := fun hbot ↦ by
    have h3 := hK.three_le_ncard_edgeSet_induce_compl hv₀
    change 3 ≤ K₀.edgeSet.ncard at h3
    simp [K₀, hbot] at h3
  have hK_edge_eq : K.edgeSet.ncard = K₀.edgeSet.ncard + 1 := hK.ncard_edgeSet_eq hv₀
  let Γ' := Γ.deleteEdges Y'
  let A := step2A (K := K) v₀ Γ'
  let B_ext := step2B (K := K) v₀ Γ'
  let wΔ := step2W (K := K) v₀ Γ'
  have hA_fin : ∀ a ∈ A, a.Finite := by
    rintro _ ⟨S, ⟨eS⟩, rfl⟩
    exact (subgraph_verts_ncard_eq_of_iso eS).1
  have hcopy_a : ∀ a ∈ A, Nonempty (K₀.Copy (Γ'.induce a)) := by
    rintro _ ⟨S, ⟨eS⟩, rfl⟩
    refine ⟨⟨⟨fun x ↦ ⟨(eS.symm x).1, (eS.symm x).2⟩, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · exact S.adj_sub ((eS.symm.map_rel_iff).mpr hxy)
    · exact eS.symm.injective (Subtype.ext (Subtype.mk.inj hxy))
  have hrepESym_a : ∀ a ∈ A,
      repESym K₀ (Γ'.induce a) ≠ ⊤ ∧ 1 ≤ (repESym K₀ (Γ'.induce a)).toNat := by
    intro a ha
    have _ : Finite a := Set.finite_coe_iff.mp (hA_fin a ha)
    obtain ⟨f⟩ := hcopy_a a ha
    have h1 : 1 ≤ repE K₀ (Γ'.induce a) := le_repE_iff.mpr fun Z hZ ↦ by
      obtain ⟨e, heZ, _⟩ := (isEdgeTransversal_iff_forall_copy.mp hZ).2 f
      exact Set.one_le_encard_iff_nonempty.mpr ⟨e, heZ⟩
    have h1sym : 1 ≤ repESym K₀ (Γ'.induce a) := h1.trans (repE_le_repESym _ _)
    have hne_top : repESym K₀ (Γ'.induce a) ≠ ⊤ :=
      ne_top_of_le_ne_top (Set.toFinite (Γ'.induce a).edgeSet).encard_lt_top.ne
        (isSymEdgeTransversal_edgeSet_of_ne_bot hK₀_ne_bot).repESym_le
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    rw [← hn] at h1sym
    exact ⟨hne_top, by simpa [← hn] using h1sym⟩
  have hwΔ_pos : ∀ v : Set V ⊕ Sym2 V, 0 < wΔ v := fun v ↦ by
    cases v with
    | inl a =>
      dsimp [wΔ, step2W]
      split_ifs with ha
      · exact (hrepESym_a a ha).2
      · exact Nat.one_pos
    | inr _ => exact Nat.one_pos
  have hφ_A : ∀ (φ : Γ' ≃g Γ') (a : Set V), φ '' a ∈ A ↔ a ∈ A := by
    have hfwd : ∀ (φ : Γ' ≃g Γ') (a : Set V), a ∈ A → φ '' a ∈ A := by
      rintro φ _ ⟨S, ⟨eS⟩, rfl⟩
      exact ⟨S.map φ.toHom, ⟨(isoMapSubgraph φ S).trans eS⟩, S.map_verts φ.toHom⟩
    exact fun φ a ↦ ⟨fun h ↦ by
      have h' := hfwd φ.symm (φ '' a) h
      rwa [← Set.image_comp, show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply,
        Set.image_id] at h', hfwd φ a⟩
  have hφ_B : ∀ (φ : Γ' ≃g Γ') (b : Sym2 V), Sym2.map φ b ∈ B_ext ↔ b ∈ B_ext := by
    have hfwd : ∀ (φ : Γ' ≃g Γ') (b : Sym2 V), b ∈ B_ext → Sym2.map φ b ∈ B_ext := by
      rintro φ _ ⟨hbΓ', a, haA, u, w, rfl, hua, hwa⟩
      refine ⟨φ.map_mem_edgeSet_iff.mpr hbΓ', φ '' a, (hφ_A φ a).mpr haA, φ u, φ w,
        rfl, ⟨u, hua, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ hwa (φ.injective hxe ▸ hx)⟩
    exact fun φ b ↦ ⟨fun h ↦ by
      have h' := hfwd φ.symm (Sym2.map φ b) h
      rw [Sym2.map_map] at h'
      have hc : (⇑φ.symm ∘ ⇑φ : V → V) = id := funext φ.symm_apply_apply
      simpa [hc, Sym2.map_id] using h', hfwd φ b⟩
  obtain ⟨Q, hQ_fin, hQ_cov, hQ_wt⟩ :=
    step2_cover_weight_le hK hv₀ hX'_fin hX'_trans hdisj hrepESym_a hcopy_a
  have hΔ_bip := step2Delta_isBipartiteWith A B_ext
  have hQ'_min := hΔ_bip.isMinWeightVertexCover_canonicalBipartiteVertexCover hwΔ_pos
    ⟨hQ_fin.toFinset, by simpa [hQ_fin.coe_toFinset] using hQ_cov⟩
  let Q' := (step2Delta A B_ext).canonicalBipartiteVertexCover (Sum.inl '' A) (Sum.inr '' B_ext) wΔ
  have hQ'_sub : Q' ⊆ (Sum.inl '' A) ∪ (Sum.inr '' B_ext) :=
    hΔ_bip.subset_union_of_isMinWeightVertexCover hwΔ_pos hQ'_min
  have hQ'_inv : ∀ φ : Γ' ≃g Γ', deltaEquiv φ '' Q' = Q' := fun φ ↦ by
    have hdl : ∀ a : Set V, deltaEquiv φ (.inl a) = .inl (φ '' a) := fun _ ↦ rfl
    have hdr : ∀ b : Sym2 V, deltaEquiv φ (.inr b) = .inr (Sym2.map φ b) := fun _ ↦ rfl
    refine IsBipartiteWith.image_canonicalBipartiteVertexCover (step2DeltaIso A B_ext hφ_A hφ_B φ)
      ?_ ?_ fun v ↦ ?_
    · ext x
      rcases x with a | b
      · constructor
        · rintro ⟨_, ⟨a', ha', rfl⟩, h⟩
          have h' : .inl (φ '' a') = (Sum.inl a : Set V ⊕ Sym2 V) := h
          exact ⟨φ '' a', (hφ_A φ a').mpr ha', h'⟩
        · rintro ⟨a', ha', heq⟩
          refine ⟨.inl (φ.symm '' a'), ⟨φ.symm '' a', (hφ_A φ.symm a').mpr ha', rfl⟩, ?_⟩
          rw [show (step2DeltaIso A B_ext hφ_A hφ_B φ) (.inl (φ.symm '' a')) =
            deltaEquiv φ (.inl (φ.symm '' a')) from rfl, hdl]
          congr 1
          rw [← Sum.inl.inj heq, ← Set.image_comp]
          ext t; simp
      · constructor
        · rintro ⟨_, ⟨a', _, rfl⟩, h⟩
          exact (Sum.inl_ne_inr h).elim
        · rintro ⟨_, _, h⟩
          exact (Sum.inl_ne_inr h).elim
    · ext x
      rcases x with a | b
      · constructor
        · rintro ⟨_, ⟨b', _, rfl⟩, h⟩
          exact (Sum.inr_ne_inl h).elim
        · rintro ⟨_, _, h⟩
          exact (Sum.inr_ne_inl h).elim
      · constructor
        · rintro ⟨_, ⟨b', hb', rfl⟩, h⟩
          have h' : .inr (Sym2.map φ b') = (Sum.inr b : Set V ⊕ Sym2 V) := h
          exact ⟨Sym2.map φ b', (hφ_B φ b').mpr hb', h'⟩
        · rintro ⟨b', hb', heq⟩
          refine ⟨.inr (Sym2.map φ.symm b'), ⟨Sym2.map φ.symm b', (hφ_B φ.symm b').mpr hb', rfl⟩,
            ?_⟩
          rw [show (step2DeltaIso A B_ext hφ_A hφ_B φ) (.inr (Sym2.map φ.symm b')) =
            deltaEquiv φ (.inr (Sym2.map φ.symm b')) from rfl, hdr, Sym2.map_map]
          have hc : (⇑φ ∘ ⇑φ.symm : V → V) = id := funext φ.apply_symm_apply
          rw [hc, Sym2.map_id]; exact heq
    · cases v with
      | inl a =>
        change wΔ (.inl (φ '' a)) = wΔ (.inl a)
        dsimp [wΔ, step2W, A]
        by_cases ha : a ∈ A
        · have ha' : φ '' a ∈ A := (hφ_A φ a).mpr ha
          dsimp [A] at ha ha'
          simp only [ha', ha, ↓reduceIte]
          congr 1
          exact (repESym_congr (Iso.refl) (isoInduceOfImage (a := a) φ rfl)).symm
        · have ha' : φ '' a ∉ A := fun h ↦ ha ((hφ_A φ a).mp h)
          dsimp [A] at ha ha'
          simp only [ha', ha, ↓reduceIte]
      | inr _ => rfl
  obtain ⟨Y'', hY''_fin, hY''_aut, hY''_trans, hY''_card⟩ :=
    step2_orbit_transport hK hv₀ hY'_aut hA_fin hφ_A hrepESym_a hQ'_min.finite
      hQ'_min.isVertexCover hQ'_sub hQ'_inv
  have hwt_le : ∑ v ∈ hQ'_min.finite.toFinset, wΔ v ≤ X'.ncard * (K.edgeSet.ncard - 1) := by
    have hsum_le := hQ'_min.sum_le_of_finite hQ_fin hQ_cov
    have hK₀_eq : K₀.edgeSet.ncard = K.edgeSet.ncard - 1 := by
      change K.edgeSet.ncard = K₀.edgeSet.ncard + 1 at hK_edge_eq; omega
    calc ∑ v ∈ hQ'_min.finite.toFinset, wΔ v
        ≤ ∑ v ∈ hQ_fin.toFinset, wΔ v := hsum_le
      _ ≤ K₀.edgeSet.ncard * X'.ncard := hQ_wt hQ_fin
      _ = X'.ncard * (K.edgeSet.ncard - 1) := by rw [mul_comm, hK₀_eq]
  exact ⟨Y'', hY''_fin, hY''_aut, hY''_trans, hY''_card.trans hwt_le⟩

end StepTwo

end Papers.arxiv_2306_11883
