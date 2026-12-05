module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10317.Defs

/-!
# Structural Digraph Lemmas, Weighted Rooted Forests (`lem:8`), and Directed Cycles (`lem:9`)

This module establishes:

1. Structural digraph lemmas for `IsDirectedCycle`, `IsRootedTree`, and `IsAttachedUnicyclic`
   (orientation, absence of sources/isolated vertices, arc count `|E| = |V|`, and deleting a
   cycle arc yields a rooted tree).
2. **Lemma 3.2** (`lem:8`): `polyReg` and `polyPd` formulas for vertex-weighted rooted forests.
3. **Lemma 3.3** (`lem:9`): `polyReg` and `polyPd` formulas for vertex-weighted directed cycles.

## Source correspondence (`main.tex`)

* Section 3 (`lem:8`, `lem:9`): `lem_8_weightedRootedForest`, `lem_8_weightedRootedTree`,
  `lem_9_weightedDirectedCycle`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

universe u

/-! ### 1. Structural digraph lemmas -/

section DigraphStructure

/-- Canonical enumeration `Fin D.arcCount ≃ {p : V × V // D.Adj p.1 p.2}` of the arcs of a
finite digraph `D`. -/
noncomputable def arcEquiv {V : Type*} [Fintype V] (D : Digraph V) :
    Fin D.arcCount ≃ {p : V × V // D.Adj p.1 p.2} := by
  classical
  have hcard : Fintype.card {p : V × V // D.Adj p.1 p.2} = D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Fintype.card_subtype]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- In a finite nontrivial rooted tree, every vertex belongs to `D.activeVertices`. -/
theorem isRootedTree_mem_activeVertices {V : Type*} [Fintype V] {D : Digraph V}
    (hT : D.IsRootedTree) (hne : ∃ u v : V, D.Adj u v) (v : V) : v ∈ D.activeVertices := by
  classical
  have : Nonempty V := let ⟨u, _, _⟩ := hne; ⟨u⟩
  obtain ⟨r, ⟨_, hreach⟩, _⟩ := hT.existsUnique_root
  by_cases hvr : v = r
  · subst hvr
    rcases hne with ⟨u, w, huw⟩
    have hneq : u ≠ w := hT.isRootedForest.isOriented.isLoopless.ne_of_adj huw
    have hx : ∃ x : V, x ≠ v := if h : u = v then ⟨w, fun h' ↦ hneq (h.trans h'.symm)⟩
      else ⟨u, h⟩
    obtain ⟨x, hxv⟩ := hx
    have hrx : Relation.ReflTransGen D.Adj v x := hreach x
    cases hrx using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hxv
    | head hvy _ => exact Digraph.mem_activeVertices_of_adj_left hvy
  · have hrv : Relation.ReflTransGen D.Adj r v := hreach v
    cases hrv with
    | refl => exact absurd rfl hvr
    | tail _ huv => exact Digraph.mem_activeVertices_of_adj_right huv

/-- Every vertex-attached unicyclic digraph `IsAttachedUnicyclic D C` is oriented. -/
theorem IsAttachedUnicyclic.isOriented {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) : D.IsOriented := by
  rcases h with ⟨h3, ⟨e, he⟩, hF, hsrc, _⟩
  intro u v huv hvu
  by_cases huc : u ∈ C <;> by_cases hvc : v ∈ C
  · have h1 : e ⟨v, hvc⟩ = e ⟨u, huc⟩ + 1 := (he ⟨u, huc⟩ ⟨v, hvc⟩).mp huv
    have h2 : e ⟨u, huc⟩ = e ⟨v, hvc⟩ + 1 := (he ⟨v, hvc⟩ ⟨u, huc⟩).mp hvu
    have hzero : ((2 : ℕ) : ZMod C.card) = 0 := by
      have heq : e ⟨u, huc⟩ = e ⟨u, huc⟩ + ((2 : ℕ) : ZMod C.card) := by
        rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc, ← h1, ← h2]
      exact add_left_cancel (a := e ⟨u, huc⟩) (by simpa [add_zero] using heq.symm)
    have : NeZero C.card := ⟨by omega⟩
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · exact (hsrc u huc).not_adj v ((deleteSetArcs_adj D C v u).mpr ⟨hvu, fun h' ↦ hvc h'.1⟩)
  · exact (hsrc v hvc).not_adj u ((deleteSetArcs_adj D C u v).mpr ⟨huv, fun h' ↦ huc h'.1⟩)
  · exact hF.isOriented ((deleteSetArcs_adj D C u v).mpr ⟨huv, fun h' ↦ huc h'.1⟩)
      ((deleteSetArcs_adj D C v u).mpr ⟨hvu, fun h' ↦ hvc h'.1⟩)

theorem IsAttachedUnicyclic.isLoopless {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) : D.IsLoopless :=
  h.isOriented.isLoopless

theorem IsAttachedUnicyclic.nonempty {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) : Nonempty V := by
  have hpos : 0 < C.card := by have := h.1; omega
  obtain ⟨c, _⟩ := Finset.card_pos.mp hpos
  exact ⟨c⟩

theorem IsAttachedUnicyclic.not_isSource {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) (v : V) : ¬ D.IsSource v := by
  rcases h with ⟨h3, ⟨e, he⟩, _, _, hnsrc⟩
  by_cases hv : v ∈ C
  · let u : C := e.symm (e ⟨v, hv⟩ - 1)
    have huv : D.Adj u.1 v := (he u ⟨v, hv⟩).mpr (by simp [u])
    intro hs; exact hs.not_adj u.1 huv
  · intro hs
    exact hnsrc v hv (hs.anti fun _ _ hadj ↦ ((deleteSetArcs_adj D C _ _).mp hadj).1)

theorem IsAttachedUnicyclic.mem_activeVertices {V : Type*} [Fintype V] {D : Digraph V}
    {C : Finset V} (h : IsAttachedUnicyclic D C) (v : V) : v ∈ D.activeVertices :=
  Digraph.mem_activeVertices_of_not_isSource (h.not_isSource v)

theorem IsAttachedUnicyclic.two_le_totalDegree_of_mem {V : Type*} [Fintype V] {D : Digraph V}
    {C : Finset V} (h : IsAttachedUnicyclic D C) {c : V} (hc : c ∈ C) :
    2 ≤ D.outDegree c + D.inDegree c := by
  rcases h with ⟨_, ⟨e, he⟩, _, _, _⟩
  let u : C := e.symm (e ⟨c, hc⟩ - 1)
  let w : C := e.symm (e ⟨c, hc⟩ + 1)
  have huc : D.Adj u.1 c := (he u ⟨c, hc⟩).mpr (by simp [u])
  have hcw : D.Adj c w.1 := (he ⟨c, hc⟩ w).mpr (by simp [w])
  have hin : 0 < D.inDegree c := Digraph.inDegree_pos_iff.mpr ⟨u.1, huc⟩
  have hout : 0 < D.outDegree c := Digraph.outDegree_pos_iff.mpr ⟨w.1, hcw⟩
  omega

theorem IsAttachedUnicyclic.eq_of_adj_right {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) {u₁ u₂ v : V} (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) :
    u₁ = u₂ := by
  rcases h with ⟨_, ⟨e, he⟩, hF, hsrc, _⟩
  by_cases hv : v ∈ C
  · have hu₁ : u₁ ∈ C := by
      by_contra hnot
      exact (hsrc v hv).not_adj u₁ ((deleteSetArcs_adj D C u₁ v).mpr ⟨h₁, fun h' ↦ hnot h'.1⟩)
    have hu₂ : u₂ ∈ C := by
      by_contra hnot
      exact (hsrc v hv).not_adj u₂ ((deleteSetArcs_adj D C u₂ v).mpr ⟨h₂, fun h' ↦ hnot h'.1⟩)
    have he₁ := (he ⟨u₁, hu₁⟩ ⟨v, hv⟩).mp h₁
    have he₂ := (he ⟨u₂, hu₂⟩ ⟨v, hv⟩).mp h₂
    have heq : e ⟨u₁, hu₁⟩ = e ⟨u₂, hu₂⟩ := add_right_cancel (he₁.symm.trans he₂)
    exact congrArg Subtype.val (e.injective heq)
  · exact hF.eq_of_adj_right
      ((deleteSetArcs_adj D C u₁ v).mpr ⟨h₁, fun h' ↦ hv h'.2⟩)
      ((deleteSetArcs_adj D C u₂ v).mpr ⟨h₂, fun h' ↦ hv h'.2⟩)

/-- Any connected attached unicyclic digraph has as many arcs as vertices. -/
theorem IsAttachedUnicyclic.arcCount_eq_card {V : Type*} [Fintype V] {D : Digraph V}
    {C : Finset V} (h : IsAttachedUnicyclic D C) : D.arcCount = Fintype.card V := by
  classical
  rcases h with ⟨_, ⟨e, he⟩, hF, hsrc, hnsrc⟩
  let cyc : Digraph V := ⟨fun u v ↦ D.Adj u v ∧ u ∈ C ∧ v ∈ C⟩
  have hsup : D = cyc ⊔ deleteSetArcs D C := by
    ext u v
    simp only [Digraph.sup_adj, deleteSetArcs_adj, cyc]
    exact ⟨fun huv ↦ by by_cases h' : u ∈ C ∧ v ∈ C <;> simp_all,
      fun h' ↦ h'.elim (fun a ↦ a.1) (fun a ↦ a.1)⟩
  have hdisj : Disjoint cyc (deleteSetArcs D C) := by
    rw [disjoint_iff]; ext u v
    simp only [Digraph.inf_adj, deleteSetArcs_adj, Digraph.bot_adj, iff_false, cyc]
    rintro ⟨⟨_, hu, hv⟩, ⟨_, hnot⟩⟩; exact hnot ⟨hu, hv⟩
  have hcyc_card : cyc.arcCount = C.card := by
    rw [Digraph.arcCount_eq_card_filter]
    refine (Finset.card_bij (fun (u : V) (hu : u ∈ C) ↦ (u, (e.symm (e ⟨u, hu⟩ + 1)).1))
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ heq ↦ congrArg Prod.fst heq) (fun p hp ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyc]
      exact ⟨(he ⟨u, hu⟩ _).mpr (by simp), hu, (e.symm (e ⟨u, hu⟩ + 1)).2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyc] at hp
      refine ⟨p.1, hp.2.1, Prod.ext rfl ?_⟩
      exact congrArg Subtype.val
        (e.symm_apply_eq.mpr ((he ⟨p.1, hp.2.1⟩ ⟨p.2, hp.2.2⟩).mp hp.1).symm)
  have hF_card : (deleteSetArcs D C).arcCount = Fintype.card V - C.card := by
    rw [hF.arcCount_eq_card_nonSources]
    have hfilt : (@Finset.filter V (fun v ↦ ¬ (deleteSetArcs D C).IsSource v)
        (Classical.decPred _) Finset.univ) = Finset.univ \ C := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun hnot hv ↦ hnot (hsrc v hv), fun hv ↦ hnsrc v hv⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hle : C.card ≤ Fintype.card V := Finset.card_le_univ C
  rw [hsup, Digraph.arcCount_sup_of_disjoint hdisj, hcyc_card, hF_card]
  omega

/-- Deleting a cycle arc `(u₀, v₀)` in an attached unicyclic digraph leaves `v₀` as the unique
source. -/
theorem IsAttachedUnicyclic.isSource_deleteArc_iff {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) {u₀ v₀ : C} (huv : D.Adj u₀.1 v₀.1) (v : V) :
    (D.deleteArc u₀.1 v₀.1).IsSource v ↔ v = v₀.1 := by
  constructor
  · intro hs
    by_contra hne
    exfalso
    exact h.not_isSource v fun x hxv ↦ hs.not_adj x
      ((Digraph.deleteArc_adj D u₀.1 v₀.1 x v).mpr ⟨hxv, fun ⟨_, heq⟩ ↦ hne heq⟩)
  · rintro rfl x hx
    rw [Digraph.deleteArc_adj] at hx
    exact hx.2 ⟨h.eq_of_adj_right hx.1 huv, rfl⟩

/-- Deleting a cycle arc `(u₀, v₀)` from a finite attached unicyclic digraph produces a rooted
tree. -/
theorem IsAttachedUnicyclic.isRootedTree_deleteArc {V : Type*} [Finite V] {D : Digraph V}
    {C : Finset V} (h : IsAttachedUnicyclic D C) (u₀ v₀ : C) (huv : D.Adj u₀.1 v₀.1) :
    (D.deleteArc u₀.1 v₀.1).IsRootedTree := by
  classical
  let _ := Fintype.ofFinite V
  have hor_D : D.IsOriented := h.isOriented
  have hcard_D : D.arcCount = Fintype.card V := h.arcCount_eq_card
  have hne_V : Nonempty V := h.nonempty
  have h_eq : ∀ {u₁ u₂ v : V}, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun h₁ h₂ ↦ h.eq_of_adj_right h₁ h₂
  rcases h with ⟨h3, ⟨e, he⟩, hF, _, hnsrc⟩
  let D' := D.deleteArc u₀.1 v₀.1
  have hor' : D'.IsOriented := hor_D.anti (Digraph.deleteArc_le D u₀.1 v₀.1)
  have hsub_in : ∀ v : V, (D'.inNeighborSet v).Subsingleton := fun v x₁ hx₁ x₂ hx₂ ↦
    h_eq ((Digraph.deleteArc_adj D u₀.1 v₀.1 x₁ v).mp hx₁).1
      ((Digraph.deleteArc_adj D u₀.1 v₀.1 x₂ v).mp hx₂).1
  have hreach_C : ∀ (k : ℕ), k < C.card → ∀ c : C,
      (e c - e v₀).val = k → Relation.ReflTransGen D'.Adj v₀.1 c.1 := by
    intro k
    induction k with
    | zero =>
        intro hk c hval
        have : NeZero C.card := ⟨by omega⟩
        have hz : e c - e v₀ = 0 := by
          rw [← ZMod.natCast_zmod_val (e c - e v₀), hval, Nat.cast_zero]
        have heq : c = v₀ := e.injective (sub_eq_zero.mp hz)
        subst heq; exact .refl
    | succ m ih =>
        intro hk c hval
        have : NeZero C.card := ⟨by omega⟩
        let c' : C := e.symm (e c - 1)
        have hcast : e c - e v₀ = ((m + 1 : ℕ) : ZMod C.card) := by
          rw [← hval, ZMod.natCast_zmod_val]
        have hval' : (e c' - e v₀).val = m := by
          have hsub : e c' - e v₀ = (m : ZMod C.card) := by
            simp only [c', Equiv.apply_symm_apply]
            calc e c - 1 - e v₀ = (e c - e v₀) - 1 := by ring
              _ = ((m + 1 : ℕ) : ZMod C.card) - 1 := by rw [hcast]
              _ = (m : ZMod C.card) := by push_cast; ring
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have ih' := ih (by omega) c' hval'
        have hc_ne : c.1 ≠ v₀.1 := fun heq ↦ by
          have heqc : c = v₀ := Subtype.ext heq
          subst heqc
          simp [ZMod.val_zero] at hval
        have hadj : D'.Adj c'.1 c.1 := (Digraph.deleteArc_adj D u₀.1 v₀.1 c'.1 c.1).mpr
          ⟨(he c' c).mpr (by simp [c']), fun ⟨_, hv⟩ ↦ hc_ne hv⟩
        exact ih'.tail hadj
  have hreach_all : ∀ v : V, Relation.ReflTransGen D'.Adj v₀.1 v := by
    have : IsTrans V (Relation.TransGen (deleteSetArcs D C).Adj) :=
      ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
    have : Std.Irrefl (Relation.TransGen (deleteSetArcs D C).Adj) := ⟨hF.isAcyclic⟩
    have hwf : WellFounded (fun a b ↦ Relation.TransGen (deleteSetArcs D C).Adj a b) :=
      Finite.wellFounded_of_trans_of_irrefl _
    intro v
    induction v using hwf.induction with
    | h v ih =>
      by_cases hv : v ∈ C
      · have : NeZero C.card := ⟨by omega⟩
        exact hreach_C (e ⟨v, hv⟩ - e v₀).val (ZMod.val_lt _) ⟨v, hv⟩ rfl
      · have hns : ¬ (deleteSetArcs D C).IsSource v := hnsrc v hv
        rw [Digraph.isSource_iff] at hns
        push Not at hns
        obtain ⟨x, hxv⟩ := hns
        have hxvD : D.Adj x v ∧ ¬ (x ∈ C ∧ v ∈ C) := (deleteSetArcs_adj D C x v).mp hxv
        have hxvD' : D'.Adj x v := (Digraph.deleteArc_adj D u₀.1 v₀.1 x v).mpr
          ⟨hxvD.1, fun ⟨hx', hv'⟩ ↦ hxvD.2 ⟨hx' ▸ u₀.2, hv' ▸ v₀.2⟩⟩
        exact (ih x (.single hxv)).tail hxvD'
  have hquasi : D'.IsQuasiStronglyConnected :=
    Digraph.isQuasiStronglyConnected_iff.mpr ⟨v₀.1, hreach_all⟩
  have hconn : D'.toSimpleGraphInclusive.Connected := ⟨hquasi.preconnected⟩
  have horient : D'.IsOrientationOf D'.toSimpleGraphInclusive := ⟨hor', rfl⟩
  have harc : D'.arcCount + 1 = Fintype.card V :=
    (Digraph.arcCount_deleteArc_add_one huv).trans hcard_D
  have hcard_edge :
      Nat.card D'.toSimpleGraphInclusive.edgeSet = D'.toSimpleGraphInclusive.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext e
    simp [SimpleGraph.mem_edgeFinset]
  have hedge : Nat.card D'.toSimpleGraphInclusive.edgeSet + 1 = Nat.card V := by
    rw [hcard_edge, ← horient.arcCount_eq_card_edgeFinset, harc, Nat.card_eq_fintype_card]
  have htree : D'.toSimpleGraphInclusive.IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hedge⟩
  exact ⟨⟨hor', htree⟩, hsub_in⟩

/-- Every directed cycle `D` is an attached unicyclic digraph on `Finset.univ`. -/
theorem IsDirectedCycle.isAttachedUnicyclic {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsDirectedCycle D) : IsAttachedUnicyclic D Finset.univ := by
  rcases h with ⟨h3, e, he⟩
  have hdel : deleteSetArcs D Finset.univ = ⊥ := by
    ext u v
    simp only [deleteSetArcs_adj, Finset.mem_univ, and_self, not_true_eq_false, and_false,
      Digraph.bot_adj]
  refine ⟨by simpa using h3, ⟨?_, ?_⟩, hdel ▸ Digraph.isRootedForest_bot,
    fun c _ ↦ hdel ▸ Digraph.isSource_bot c, fun v hv ↦ absurd (Finset.mem_univ v) hv⟩
  · let e₀ : ↥(Finset.univ : Finset V) ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, Finset.mem_univ v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    exact e₀.trans e
  · intro u v
    exact he u.1 v.1

end DigraphStructure

/-! ### 2. Lemma 3.2 (`lem:8`) and Lemma 3.3 (`lem:9`) -/

section Lemmas8And9

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem squarefreeFamilyIdeal_eq_span {V k : Type u} [Field k] {r : ℕ}
    (m : Fin r → Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) := rfl

private theorem polyReg_of_ideal_eq {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

/-- **Lemma 3.2** (`lem:8`, `main.tex:896-902`): projective dimension and regularity of the
weighted edge ideal of a vertex-weighted rooted forest without isolated vertices (assuming `w s = 1`
at sources per `main.tex:645,735` and `2 ≤ w v` for non-sources with `d(v) ≠ 1`). -/
theorem lem_8_weightedRootedForest {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} (hF : D.IsRootedForest) (hne : ∃ u v : V, D.Adj u v)
    (hact : ∀ v : V, v ∈ D.activeVertices) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_src : ∀ v : V, D.IsSource v → w v = 1)
    (hw_deg : ∀ v : V, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  classical
  let e := arcEquiv D
  have hr : 1 ≤ D.arcCount := Digraph.arcCount_pos_iff.mpr hne
  let m : Fin D.arcCount → Finset (MvPolynomial.PolarVar w) :=
    fun t ↦ arcPolarFinset w w (e t).1.1 (e t).1.2
  have hpol : MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D w) =
      TauCeti.squarefreeFamilyIdeal (k := k) m :=
    polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily hF.isOriented.isLoopless w w e
  have hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents
      (MvPolynomial.weightedEdgeIdeal k D w), ∀ v : V, α v ≤ max 1 (w v) := by
    rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k hF.isOriented hw_pos]
    rintro α ⟨u, v, huv, rfl⟩ x
    have hne_uv : u ≠ v := hF.isOriented.isLoopless.ne_of_adj huv
    rw [MvPolynomial.weightedEdgeExponent_apply]
    by_cases hux : u = x <;> by_cases hvx : v = x
    · exact absurd (hux.trans hvx.symm) hne_uv
    · simp only [hux, hvx, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
    · simp only [hux, hvx, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
    · simp [hux, hvx]
  let p : Fin D.arcCount → MvPolynomial.PolarVar w := fun t ↦
    let v := (e t).1.2
    ⟨v, ⟨if D.outDegree v + D.inDegree v = 1 then 0 else 1, by
      split_ifs with h1
      · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (w v))
      · have hns : ¬ D.IsSource v := fun hs ↦ hs.not_adj (e t).1.1 (e t).2
        exact lt_of_lt_of_le one_lt_two ((hw_deg v hns h1).trans (le_max_right 1 (w v)))⟩⟩
  have hpm : ∀ t, p t ∈ m t := fun t ↦ by
    dsimp [m]
    rw [mem_arcPolarFinset_iff]
    right
    refine ⟨rfl, ?_⟩
    dsimp [p]
    split_ifs with h1
    · exact hw_pos _
    · have hns : ¬ D.IsSource (e t).1.2 := fun hs ↦ hs.not_adj (e t).1.1 (e t).2
      exact hw_deg _ hns h1
  have hpriv : ∀ s t, s ≠ t → p t ∉ m s := by
    intro s t hst hmem
    dsimp [m] at hmem
    rw [mem_arcPolarFinset_iff] at hmem
    have hvv' : (e t).1.2 ≠ (e s).1.2 := fun heqv ↦ by
      have hequ : (e t).1.1 = (e s).1.1 :=
        hF.eq_of_adj_right (e t).2 (heqv ▸ (e s).2)
      have heeq : (e t).1 = (e s).1 := Prod.ext hequ heqv
      exact hst (e.injective (Subtype.ext heeq)).symm
    dsimp [p] at hmem
    by_cases h1 : D.outDegree (e t).1.2 + D.inDegree (e t).1.2 = 1
    · rcases hmem with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · have hout : 0 < D.outDegree (e t).1.2 :=
          Digraph.outDegree_pos_iff.mpr ⟨(e s).1.2, hvu ▸ (e s).2⟩
        have hin : 0 < D.inDegree (e t).1.2 :=
          Digraph.inDegree_pos_iff.mpr ⟨(e t).1.1, (e t).2⟩
        omega
      · exact hvv' hvv
    · simp only [h1, ↓reduceIte] at hmem
      rcases hmem with ⟨_, h0⟩ | ⟨hvv, _⟩
      · exact Nat.one_ne_zero h0
      · exact hvv' hvv
  have hbi : Finset.univ.biUnion m = Finset.univ := by
    ext ⟨v, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hsrc : D.IsSource v
    · obtain ⟨x, hx⟩ := Digraph.mem_activeVertices_iff.mp (hact v)
      have hvx : D.Adj v x := hx.elim id fun hxv ↦ absurd hxv (hsrc.not_adj x)
      refine ⟨e.symm ⟨(v, x), hvx⟩, ?_⟩
      dsimp [m]
      rw [mem_arcPolarFinset_iff, show (e (e.symm ⟨(v, x), hvx⟩)).1 = (v, x) by simp]
      left
      have hw1 : w v = 1 := hw_src v hsrc
      have hj0 : j.val < 1 := by simpa [hw1] using j.isLt
      exact ⟨rfl, Nat.lt_one_iff.mp hj0⟩
    · rw [Digraph.isSource_iff] at hsrc
      push Not at hsrc
      obtain ⟨u, huv⟩ := hsrc
      refine ⟨e.symm ⟨(u, v), huv⟩, ?_⟩
      dsimp [m]
      rw [mem_arcPolarFinset_iff, show (e (e.symm ⟨(u, v), huv⟩)).1 = (u, v) by simp]
      right
      exact ⟨rfl, lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos v))⟩
  have hcard : (Finset.univ.biUnion m).card = ∑ v : V, w v := by
    rw [hbi, Finset.card_univ, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.card_fin, Nat.max_eq_right (hw_pos v)]
  have ⟨hpd_sq, hreg_sq⟩ := TauCeti.polyPd_and_polyReg_ofIdealObj_privateVarSquarefree (k := k)
    hr m p hpm hpriv
  have ⟨_, hreg_pol, hpd_pol⟩ := lem_6_polarization_invariance (k := k) w
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w) hb
  have hreg_eq : TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k
      (MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D w))
      (TauCeti.isHomogeneous_polarizeIdeal w (MvPolynomial.weightedEdgeIdeal k D w))) =
      TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k
        (TauCeti.squarefreeFamilyIdeal (k := k) m)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
          (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) :=
    polyReg_of_ideal_eq _ _ hpol
  have hpd_eq : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k
      (MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D w))
      (TauCeti.isHomogeneous_polarizeIdeal w (MvPolynomial.weightedEdgeIdeal k D w))) =
      TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k
        (TauCeti.squarefreeFamilyIdeal (k := k) m)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
          (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) :=
    polyPd_of_ideal_eq _ _ hpol
  refine ⟨?_, ?_⟩
  · rw [← hreg_pol, hreg_eq, hreg_sq, hcard, Nat.cast_sum]
  · rw [← hpd_pol, hpd_eq, hpd_sq]

/-- Specialization of `lem:8` to a nontrivial rooted tree (no explicit `activeVertices`
hypothesis needed). -/
theorem lem_8_weightedRootedTree {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} (hT : D.IsRootedTree) (hne : ∃ u v : V, D.Adj u v) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_src : ∀ v : V, D.IsSource v → w v = 1)
    (hw_deg : ∀ v : V, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) :=
  lem_8_weightedRootedForest hT.isRootedForest hne (isRootedTree_mem_activeVertices hT hne)
    hw_pos hw_src hw_deg

/-- **Lemma 3.3** (`lem:9`, `main.tex:904-910`): projective dimension and regularity of the
weighted edge ideal of a vertex-weighted directed cycle with weights `w v ≥ 2`. -/
theorem lem_9_weightedDirectedCycle {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} (hC : IsDirectedCycle D) {w : V → ℕ} (hw : ∀ v : V, 2 ≤ w v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  classical
  have hU : IsAttachedUnicyclic D Finset.univ := hC.isAttachedUnicyclic
  have hw_pos : ∀ v : V, 1 ≤ w v := fun v ↦ le_trans (by omega) (hw v)
  have harc_D : D.arcCount = Fintype.card V := hU.arcCount_eq_card
  rcases hC with ⟨h3, e, he⟩
  let u₀ : V := e.symm (-1)
  let v₀ : V := e.symm 0
  have huv : D.Adj u₀ v₀ := (he u₀ v₀).mpr (by simp [u₀, v₀])
  have hu₀v₀_ne : u₀ ≠ v₀ := hU.isLoopless.ne_of_adj huv
  let D' := D.deleteArc u₀ v₀
  have hsrc_D' : ∀ v : V, D'.IsSource v ↔ v = v₀ :=
    hU.isSource_deleteArc_iff (u₀ := ⟨u₀, Finset.mem_univ _⟩)
      (v₀ := ⟨v₀, Finset.mem_univ _⟩) huv
  have hT' : D'.IsRootedTree := hU.isRootedTree_deleteArc ⟨u₀, Finset.mem_univ _⟩
    ⟨v₀, Finset.mem_univ _⟩ huv
  have harc' : D'.arcCount + 1 = Fintype.card V :=
    (Digraph.arcCount_deleteArc_add_one huv).trans harc_D
  have hne' : ∃ x y : V, D'.Adj x y :=
    Digraph.arcCount_pos_iff.mp (by omega)
  let e' := arcEquiv D'
  let m' : Fin D'.arcCount → Finset (MvPolynomial.PolarVar w) :=
    fun t ↦ arcPolarFinset w w (e' t).1.1 (e' t).1.2
  let U : Finset (MvPolynomial.PolarVar w) := arcPolarFinset w w u₀ v₀
  let K : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    Ideal.span {MvPolynomial.monomial (finsetExp U) (1 : k)}
  let J : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    TauCeti.squarefreeFamilyIdeal (k := k) m'
  have hJ_pol : MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D' w) = J :=
    polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily hT'.isRootedForest.isOriented.isLoopless
      w w e'
  have hI_split : MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D w) =
      K ⊔ J := by
    have hD_sup : D = (⟨fun x y ↦ x = u₀ ∧ y = v₀⟩ : Digraph V) ⊔ D' := by
      ext x y
      simp only [Digraph.sup_adj, Digraph.deleteArc_adj, D']
      exact ⟨fun hxy ↦ by by_cases h' : x = u₀ ∧ y = v₀ <;> simp_all,
        fun h' ↦ h'.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv) (fun a ↦ a.1)⟩
    have hK_pol : MvPolynomial.polarizeIdeal k w
        (MvPolynomial.weightedEdgeIdeal k ⟨fun x y ↦ x = u₀ ∧ y = v₀⟩ w) = K := by
      rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial, MvPolynomial.polarizeIdeal_span_monomial]
      congr 1; ext f
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨x, y, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
        rw [finsetExp_arcPolarFinset_eq hu₀v₀_ne]
      · rintro rfl
        exact ⟨_, ⟨u₀, v₀, ⟨rfl, rfl⟩, rfl⟩, by rw [finsetExp_arcPolarFinset_eq hu₀v₀_ne]⟩
    have hpol_sup : ∀ D₁ D₂ : Digraph V,
        MvPolynomial.polarizeIdeal k w
            (MvPolynomial.weightedEdgeIdeal k D₁ w ⊔ MvPolynomial.weightedEdgeIdeal k D₂ w) =
          MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D₁ w) ⊔
            MvPolynomial.polarizeIdeal k w (MvPolynomial.weightedEdgeIdeal k D₂ w) := by
      intro D₁ D₂
      rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        ← Ideal.span_union, ← Set.image_union,
        MvPolynomial.polarizeIdeal_span_monomial, MvPolynomial.polarizeIdeal_span_monomial,
        MvPolynomial.polarizeIdeal_span_monomial,
        Set.image_union, Ideal.span_union]
    rw [hD_sup, MvPolynomial.weightedEdgeIdeal_sup, hpol_sup, hK_pol, hJ_pol]
  let p₀ : MvPolynomial.PolarVar w :=
    ⟨v₀, ⟨1, lt_of_lt_of_le one_lt_two ((hw v₀).trans (le_max_right 1 (w v₀)))⟩⟩
  have hp₀U : p₀ ∈ U := by
    dsimp [U, p₀]
    rw [mem_arcPolarFinset_iff]
    exact Or.inr ⟨rfl, hw v₀⟩
  have hp₀_not_m' : ∀ t, p₀ ∉ m' t := by
    intro t hmem
    dsimp [m', p₀] at hmem
    rw [mem_arcPolarFinset_iff] at hmem
    dsimp at hmem
    rcases hmem with ⟨_, h0⟩ | ⟨hv, _⟩
    · exact Nat.one_ne_zero h0
    · have hsrc0 : D'.IsSource v₀ := (hsrc_D' v₀).mpr rfl
      exact hsrc0.not_adj (e' t).1.1 (hv ▸ (e' t).2)
  have hαJ : MvPolynomial.monomial (finsetExp U) (1 : k) ∉ J := by
    intro hmem
    have hJ_span : J = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : k)) ''
        Set.range fun t ↦ finsetExp (m' t)) := by
      rw [show J = TauCeti.squarefreeFamilyIdeal (k := k) m' from rfl,
        squarefreeFamilyIdeal_eq_span]
      congr 1; ext f
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      exact exists_congr fun t ↦ by rw [monomial_finsetExp_eq_squarefree]
    rw [hJ_span, MvPolynomial.mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨t, rfl⟩, hle⟩ := hmem (finsetExp U) (by simp)
    have hsub : m' t ⊆ U := (finsetExp_le_iff_subset _ _).mp hle
    have hmem_y : (⟨(e' t).1.2, ⟨1, lt_of_lt_of_le one_lt_two
        ((hw (e' t).1.2).trans (le_max_right 1 (w (e' t).1.2)))⟩⟩ : MvPolynomial.PolarVar w) ∈
        m' t := by
      dsimp [m']; rw [mem_arcPolarFinset_iff]; exact Or.inr ⟨rfl, hw _⟩
    have hinU := hsub hmem_y
    dsimp [U] at hinU; rw [mem_arcPolarFinset_iff] at hinU
    rcases hinU with ⟨_, h10⟩ | ⟨hyv₀, _⟩
    · exact Nat.one_ne_zero h10
    · dsimp at hyv₀
      exact ((hsrc_D' v₀).mpr rfl).not_adj (e' t).1.1 (hyv₀ ▸ (e' t).2)
  have hJv₀ : ∀ β ∈ MvPolynomial.minimalMonomialExponents J, β p₀ = 0 := by
    intro β hβ
    have hJ_span : J = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : k)) ''
        Set.range fun t ↦ finsetExp (m' t)) := by
      rw [show J = TauCeti.squarefreeFamilyIdeal (k := k) m' from rfl,
        squarefreeFamilyIdeal_eq_span]
      congr 1; ext f
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      exact exists_congr fun t ↦ by rw [monomial_finsetExp_eq_squarefree]
    obtain ⟨t, ht⟩ := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      hJ_span hβ
    rw [← ht, finsetExp_apply]
    exact ite_eq_right_iff.mpr fun hmem ↦ (hp₀_not_m' t hmem).elim
  have hαp₀ : 1 ≤ finsetExp U p₀ := by simp [finsetExp_apply, hp₀U]
  have hJmon : MvPolynomial.IsMonomialIdeal J := TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m'
  have hsplit := lem_1_bettiSplitting_principal (k := k) hJmon hαJ hαp₀ hJv₀
  have hKhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (finsetExp U))
  have hJhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k hJmon
  have hKJhom : (K ⊔ J).IsHomogeneous (TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k) :=
    hKhom.sup hJhom
  obtain ⟨hcor_reg, hcor_pd⟩ := cor_1_bettiSplitting_reg_pd hsplit
  -- Evaluate `J` via `lem_8_weightedRootedTree` with `w' v := if v = v₀ then 1 else w v`.
  let w' : V → ℕ := fun v ↦ if v = v₀ then 1 else w v
  have hw'_pos : ∀ v : V, 1 ≤ w' v := fun v ↦ by
    dsimp [w']; split_ifs
    · exact le_rfl
    · exact hw_pos v
  have hw'_src : ∀ v : V, D'.IsSource v → w' v = 1 := fun v hs ↦ by
    rw [(hsrc_D' v).mp hs]; simp [w']
  have hw'_deg : ∀ v : V, ¬ D'.IsSource v → D'.outDegree v + D'.inDegree v ≠ 1 → 2 ≤ w' v :=
    fun v hns _ ↦ by
      have hne : v ≠ v₀ := fun heq ↦ hns ((hsrc_D' v).mpr heq)
      simp [w', hne, hw v]
  have hIw' : MvPolynomial.weightedEdgeIdeal k D' w = MvPolynomial.weightedEdgeIdeal k D' w' :=
    MvPolynomial.weightedEdgeIdeal_congr_weight k D' fun v hns ↦ by
      have hne : v ≠ v₀ := fun heq ↦ hns ((hsrc_D' v).mpr heq)
      simp [w', hne]
  have ⟨hreg_D'w', hpd_D'w'⟩ := lem_8_weightedRootedTree (k := k) hT' hne' hw'_pos hw'_src hw'_deg
  have hbw : ∀ α ∈ MvPolynomial.minimalMonomialExponents
      (MvPolynomial.weightedEdgeIdeal k D' w), ∀ v : V, α v ≤ max 1 (w v) := by
    rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k
      hT'.isRootedForest.isOriented hw_pos]
    rintro α ⟨x, y, hxy, rfl⟩ z
    have hnexy : x ≠ y := hT'.isRootedForest.isOriented.isLoopless.ne_of_adj hxy
    rw [MvPolynomial.weightedEdgeExponent_apply]
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact absurd (hxz.trans hyz.symm) hnexy
    · simp only [hxz, hyz, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
    · simp only [hxz, hyz, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
    · simp [hxz, hyz]
  have ⟨_, hreg_Jpol, hpd_Jpol⟩ := lem_6_polarization_invariance (k := k) w
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w) hbw
  have hsum_w' : (∑ v : V, (w' v : ℤ)) = (∑ v : V, (w v : ℤ)) - ((w v₀ : ℤ) - 1) := by
    have : (∑ v : V, (w' v : ℤ)) + ((w v₀ : ℤ) - 1) = ∑ v : V, (w v : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (w' v : ℤ)) (Finset.mem_univ v₀),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ (w v : ℤ)) (Finset.mem_univ v₀)]
      have hsum_eq : ∑ v ∈ Finset.univ.erase v₀, (w' v : ℤ) =
          ∑ v ∈ Finset.univ.erase v₀, (w v : ℤ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [w', (Finset.mem_erase.mp hv).1]
      rw [hsum_eq]; simp [w']; ring
    linarith
  have harc'_Z : (D'.arcCount : ℤ) + 1 = Fintype.card V := by exact_mod_cast harc'
  have hreg_J : TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k J hJhom) =
      ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 3 - (w v₀ : ℤ) : ℤ)) : WithBot ℤ) := by
    have h1 := polyReg_of_ideal_eq (TauCeti.isHomogeneous_polarizeIdeal w _) hJhom hJ_pol
    have hw'hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w')
    rw [← h1, hreg_Jpol, polyReg_of_ideal_eq _ hw'hom hIw', hreg_D'w', hsum_w']
    congr 1; omega
  have hpd_J : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k J hJhom) =
      ((Fintype.card V - 2 : ℕ) : WithBot ℕ) := by
    have h1 := polyPd_of_ideal_eq (TauCeti.isHomogeneous_polarizeIdeal w _) hJhom hJ_pol
    have hw'hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D' w')
    rw [← h1, hpd_Jpol, polyPd_of_ideal_eq _ hw'hom hIw', hpd_D'w']
    congr 1; omega
  -- Evaluate `K` and `K ⊓ J = K * L`.
  have hU_card : U.card = 1 + w v₀ := by
    dsimp [U]
    let hv0 : 0 < max 1 (w u₀) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (w u₀))
    let S₂ := (Finset.univ : Finset (Fin (max 1 (w v₀)))).filter (fun j ↦ j.val < w v₀) |>.map
      ⟨fun j ↦ (⟨v₀, j⟩ : MvPolynomial.PolarVar w), fun _ _ h ↦ by cases h; rfl⟩
    have hUeq : arcPolarFinset w w u₀ v₀ = insert ⟨u₀, ⟨0, hv0⟩⟩ S₂ := rfl
    have hnot : (⟨u₀, ⟨0, hv0⟩⟩ : MvPolynomial.PolarVar w) ∉ S₂ := by
      simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro j _ heq
      exact hu₀v₀_ne (congrArg Sigma.fst heq).symm
    have hS₂_card : S₂.card = w v₀ := by
      rw [Finset.card_map]
      have hfilt : (Finset.univ : Finset (Fin (max 1 (w v₀)))).filter
          (fun j ↦ j.val < w v₀) = Finset.univ := by
        ext j; simp [lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos v₀))]
      rw [hfilt, Finset.card_univ, Fintype.card_fin, Nat.max_eq_right (hw_pos v₀)]
    rw [hUeq, Finset.card_insert_of_notMem hnot, hS₂_card, add_comm]
  let m'' : Fin D'.arcCount → Finset (MvPolynomial.PolarVar w) := fun t ↦ m' t \ U
  let L : Ideal (MvPolynomial (MvPolynomial.PolarVar w) k) :=
    TauCeti.squarefreeFamilyIdeal (k := k) m''
  have hLhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (MvPolynomial.PolarVar w) k
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m'')
  have hKL_hom : (K * L).IsHomogeneous (TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k) :=
    hKhom.mul hLhom
  have hKJ_eq : K ⊓ J = K * L := by
    rw [inf_comm]
    simpa [K, J, L, m'', monomial_finsetExp_eq_squarefree] using
      squarefreeFamilyIdeal_inf_span_squarefreeMonomial (k := k) m' U
  have ⟨hreg_K, hreg_KL, hpd_KL⟩ := lem_5_mul_monomial (k := k) (finsetExp U) hLhom hKhom hKL_hom
  let hp'' : Fin D'.arcCount → MvPolynomial.PolarVar w := fun t ↦
    ⟨(e' t).1.2, ⟨1, lt_of_lt_of_le one_lt_two
      ((hw (e' t).1.2).trans (le_max_right 1 (w (e' t).1.2)))⟩⟩
  have hp''_m : ∀ t, hp'' t ∈ m'' t := fun t ↦ by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · dsimp [m', hp'']; rw [mem_arcPolarFinset_iff]; exact Or.inr ⟨rfl, hw _⟩
    · dsimp [U, hp'']; rw [mem_arcPolarFinset_iff]; dsimp
      rintro (⟨_, h10⟩ | ⟨hv, _⟩)
      · exact Nat.one_ne_zero h10
      · exact ((hsrc_D' v₀).mpr rfl).not_adj (e' t).1.1 (hv ▸ (e' t).2)
  have hp''_priv : ∀ s t, s ≠ t → hp'' t ∉ m'' s := by
    intro s t hst hmem
    have hs' := (Finset.mem_sdiff.mp hmem).1
    dsimp [m', hp''] at hs'
    rw [mem_arcPolarFinset_iff] at hs'
    dsimp at hs'
    rcases hs' with ⟨_, h10⟩ | ⟨hvv, _⟩
    · exact Nat.one_ne_zero h10
    · have huu : (e' t).1.1 = (e' s).1.1 :=
        hT'.isRootedForest.eq_of_adj_right (e' t).2 (hvv ▸ (e' s).2)
      exact hst (e'.injective (Subtype.ext (Prod.ext huu hvv))).symm
  have hbi_m'' : Finset.univ.biUnion m'' = Finset.univ \ U := by
    ext ⟨v, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht⟩; exact (Finset.mem_sdiff.mp ht).2
    · intro hjU
      have hvv₀ : v ≠ v₀ := fun heqv ↦ by
        subst heqv
        apply hjU
        dsimp [U]; rw [mem_arcPolarFinset_iff]
        exact Or.inr ⟨rfl, lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos _))⟩
      have hns : ¬ D'.IsSource v := fun hs ↦ hvv₀ ((hsrc_D' v).mp hs)
      rw [Digraph.isSource_iff] at hns; push Not at hns; obtain ⟨u, huv'⟩ := hns
      refine ⟨e'.symm ⟨(u, v), huv'⟩, Finset.mem_sdiff.mpr ⟨?_, hjU⟩⟩
      dsimp [m']; rw [mem_arcPolarFinset_iff, show (e' (e'.symm ⟨(u, v), huv'⟩)).1 = (u, v) by simp]
      exact Or.inr ⟨rfl, lt_of_lt_of_eq j.isLt (Nat.max_eq_right (hw_pos _))⟩
  have hcard_m'' : (Finset.univ.biUnion m'').card = (∑ v : V, w v) - (1 + w v₀) := by
    have hU_sub : U ⊆ Finset.univ := Finset.subset_univ U
    have hcs := Finset.card_sdiff_add_card_eq_card hU_sub
    have htot : (Finset.univ : Finset (MvPolynomial.PolarVar w)).card = ∑ v : V, w v := by
      rw [Finset.card_univ, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Fintype.card_fin, Nat.max_eq_right (hw_pos v)]
    rw [← hbi_m'', hU_card, htot] at hcs
    omega
  have hr' : 1 ≤ D'.arcCount := Digraph.arcCount_pos_iff.mpr hne'
  have ⟨hpd_L, hreg_L⟩ := TauCeti.polyPd_and_polyReg_ofIdealObj_privateVarSquarefree (k := k)
    hr' m'' hp'' hp''_m hp''_priv
  have hsum_ge : 1 + w v₀ ≤ ∑ v : V, w v := by
    have hmem : v₀ ∈ Finset.univ := Finset.mem_univ v₀
    have h1 := Finset.add_sum_erase Finset.univ w hmem
    have hne_erase : (Finset.univ.erase v₀).Nonempty := by
      have : 2 ≤ (Finset.univ.erase v₀).card := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_univ]; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne_erase
    have h2 : w x ≤ ∑ y ∈ Finset.univ.erase v₀, w y :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
    have : 2 ≤ w x := hw x
    omega
  have hreg_KJ : TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k (K ⊓ J)
      (hKhom.inf hJhom)) =
      ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 : ℤ)) : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq (hKhom.inf hJhom) hKL_hom hKJ_eq, hreg_KL, hreg_L, hcard_m'',
      finsetExp_degree, hU_card]
    have h1 : (((∑ v : V, w v - (1 + w v₀) : ℕ) : ℤ) - (D'.arcCount : ℤ) + 1 : ℤ) +
        ((1 + w v₀ : ℕ) : ℤ) = (∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 := by
      rw [Nat.cast_sub hsum_ge, Nat.cast_sum]; push_cast; omega
    have h2 :
        ((((((∑ v : V, w v - (1 + w v₀) : ℕ) : ℤ) - (D'.arcCount : ℤ) + 1 : ℤ) : WithBot ℤ) +
            ((1 + w v₀ : ℕ) : WithBot ℤ)) =
          ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 : ℤ)) : WithBot ℤ)) := by
      change ((((∑ v : V, w v - (1 + w v₀) : ℕ) : ℤ) - (D'.arcCount : ℤ) + 1 : ℤ) :
          WithBot ℤ) + ((((1 + w v₀ : ℕ) : ℤ)) : WithBot ℤ) = _
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]; exact h1
    exact h2
  have hpd_KJ : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k (K ⊓ J)
      (hKhom.inf hJhom)) = ((Fintype.card V - 2 : ℕ) : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq (hKhom.inf hJhom) hKL_hom hKJ_eq, hpd_KL, hpd_L]
    congr 1; omega
  -- Combine via `cor:1` and `lem:6`.
  have hbw_D : ∀ α ∈ MvPolynomial.minimalMonomialExponents
      (MvPolynomial.weightedEdgeIdeal k D w), ∀ v : V, α v ≤ max 1 (w v) := by
    rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k hU.isOriented hw_pos]
    rintro α ⟨x, y, hxy, rfl⟩ z
    have hnexy : x ≠ y := hU.isLoopless.ne_of_adj hxy
    rw [MvPolynomial.weightedEdgeExponent_apply]
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact absurd (hxz.trans hyz.symm) hnexy
    · simp only [hxz, hyz, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
    · simp only [hxz, hyz, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
    · simp [hxz, hyz]
  have ⟨_, hreg_Dpol, hpd_Dpol⟩ := lem_6_polarization_invariance (k := k) w
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w) hbw_D
  have hcard_ge_two_more : (Fintype.card V : ℤ) + 1 ≤ ∑ v ∈ Finset.univ.erase v₀, (w v : ℤ) := by
    calc (Fintype.card V : ℤ) + 1
        ≤ ∑ _v ∈ Finset.univ.erase v₀, (2 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v₀),
            Finset.card_univ, Nat.cast_sub (by omega)]
          push_cast; linarith
      _ ≤ ∑ v ∈ Finset.univ.erase v₀, (w v : ℤ) :=
          Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hw v
  have hsum_tot : ∑ v : V, (w v : ℤ) = (w v₀ : ℤ) + ∑ v ∈ Finset.univ.erase v₀, (w v : ℤ) :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ (w v : ℤ)) (Finset.mem_univ v₀)).symm
  refine ⟨?_, ?_⟩
  · rw [← hreg_Dpol, polyReg_of_ideal_eq _ hKJhom hI_split, hcor_reg, hreg_K, hreg_J, hreg_KJ,
      finsetExp_degree, hU_card, harc_D]
    have hK_coe : ((1 + w v₀ : ℕ) : WithBot ℤ) = (((1 + w v₀ : ℕ) : ℤ) : WithBot ℤ) := rfl
    have hright : (((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 2 : ℤ) : WithBot ℤ) +
        ((-1 : ℤ) : WithBot ℤ) =
        ((((∑ v : V, (w v : ℤ)) - (Fintype.card V : ℤ) + 1 : ℤ)) : WithBot ℤ) := by
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]; ring
    rw [hK_coe, hright]
    refine max_eq_right (max_le (WithBot.coe_le_coe.mpr ?_) (WithBot.coe_le_coe.mpr ?_))
    · push_cast; omega
    · have := hw v₀; omega
  · have hK0 : TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar w) k K hKhom) = 0 := by
      have hu : MvPolynomial.monomial (finsetExp U) (1 : k) ∈
          TauCeti.mvPolynomialGrade (MvPolynomial.PolarVar w) k ((finsetExp U).degree : ℤ) :=
        TauCeti.monomial_mem_mvPolynomialGrade _ k _ 1
      have hu0 : MvPolynomial.monomial (finsetExp U) (1 : k) ≠ 0 :=
        MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
      exact TauCeti.polyPd_ofIdealObj_span_singleton hu hu0 hKhom
    rw [← hpd_Dpol, polyPd_of_ideal_eq _ hKJhom hI_split, hcor_pd, hpd_J, hK0, hpd_KJ, harc_D]
    have h1 : (((Fintype.card V - 2 : ℕ) : WithBot ℕ) + 1) =
        ((Fintype.card V - 1 : ℕ) : WithBot ℕ) := by
      rcases hn : Fintype.card V with _ | _ | m
      · omega
      · omega
      · rfl
    rw [h1]
    exact max_eq_right (max_le (WithBot.coe_le_coe.mpr (Nat.zero_le _))
      (WithBot.coe_le_coe.mpr (Nat.sub_le (Fintype.card V - 1) 1)))

end Lemmas8And9

end Papers.arxiv_2309_10317
