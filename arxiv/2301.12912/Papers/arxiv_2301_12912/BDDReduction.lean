module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2301_12912.BDDMergeIso

/-!
# Termination and Correctness of PBPO+ BDD Reduction (Lemma 5.1)

This module proves Lemma 5.1 of Overbeek and Endrullis, *"A PBPO+ Graph Rewriting Tutorial"*
(`arXiv:2301.12912`): exhaustive application of the `PBPO+` BDD reduction rules of Definition 16
terminates on every BDD, preserves the BDD invariants at every step, and reaches a reduced BDD
(and conversely, no rule applies to a reduced BDD).

We reuse `Cslib.Foundations.Relation.Termination` (`Relation.Terminating`, `Relation.SN`,
`Relation.Normal`, `Relation.Normalizable`, `Relation.Terminating.to_normalizing`) for the
abstract rewriting termination and normalization formulation.

## Main definitions

* `bddStep`: the restriction of `bddRawStep X` to the subtype of BDDs.

## Main results

* `bddRawStep_card_succ`: every reduction step decreases the vertex count by `1`.
* `bddRawStep_preserves_isBDD`: every reduction step preserves `IsBDD`.
* `bddRawStep_terminating_on_finite`, `lemma_5_1_termination`: strong normalization / termination
  on finite graphs and on BDDs (`Relation.Terminating`).
* `lemma_5_1_normal_iff_isReducedBDD`: a BDD is a normal form for `bddRawStep X` iff it is a
  reduced BDD (`IsReducedBDD`).
* `lemma_5_1`: Lemma 5.1 — exhaustive application of the Definition 16 rules terminates on every
  BDD and always yields a reduced BDD.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u

variable {X : Type u}

section VertexCountDecrease

private theorem natCard_subtype_ne {V : Type u} [Finite V] (b : V) :
    Nat.card { w : V // w ≠ b } + 1 = Nat.card V := by
  classical
  let e : ({ w : V // w ≠ b } ⊕ PUnit.{u + 1}) ≃ V :=
    { toFun := fun s ↦ match s with | .inl w => w.1 | .inr _ => b
      invFun := fun v ↦ if h : v = b then .inr PUnit.unit else .inl ⟨v, h⟩
      left_inv := fun s ↦ by
        cases s with
        | inl w => simp only [w.2, ↓reduceDIte]
        | inr u => cases u; simp only [↓reduceDIte]
      right_inv := fun v ↦ by
        by_cases h : v = b
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte] }
  have hcard := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_unique (α := PUnit.{u + 1})] at hcard
  exact hcard

private def isoVertexEquiv {L : Type u} [CompleteLattice L] {G H : LabeledGraph.{u, u} L}
    (e : G ≅ H) : G.graph.V ≃ H.graph.V where
  toFun := e.hom.toHom.toV
  invFun := e.inv.toHom.toV
  left_inv v := congrFun (congrArg (fun f : G ⟶ G ↦ f.toHom.toV) e.hom_inv_id) v
  right_inv v := congrFun (congrArg (fun f : H ⟶ H ↦ f.toHom.toV) e.inv_hom_id) v

/-- Every `PBPO+` step under Definition 16 decreases the vertex count of a finite graph by `1`. -/
theorem bddRawStep_card_succ {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    (hfin : Finite D.graph.V) (hstep : bddRawStep X D D') :
    Finite D'.graph.V ∧ Nat.card D'.graph.V + 1 = Nat.card D.graph.V := by
  have := hfin
  rcases (bddRawStep_cases_iff X).mp hstep with ⟨b, m, α, h⟩ | ⟨x₀, m, α, h⟩ | ⟨m, α, h⟩
  · obtain ⟨huv, _, _, _, _, ⟨e⟩⟩ := leafRule_step_iso h
    let eV := isoVertexEquiv e
    exact ⟨@Finite.of_equiv _ _ Subtype.finite eV.symm,
      (congrArg (· + 1) (Nat.card_congr eV)).trans
        (natCard_subtype_ne (m.toHom.toV (ULift.up 1)))⟩
  · obtain ⟨hxy, hzy, huy, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ :=
      mergeIsoRule_step_iso h
    let eV := isoVertexEquiv e
    exact ⟨@Finite.of_equiv _ _ Subtype.finite eV.symm,
      (congrArg (· + 1) (Nat.card_congr eV)).trans
        (natCard_subtype_ne (m.toHom.toV (ULift.up 1)))⟩
  · obtain ⟨hyx, _, _, _, _, _, _, _, ⟨e⟩⟩ := elimVacuousRule_step_iso h
    let eV := isoVertexEquiv e
    exact ⟨@Finite.of_equiv _ _ Subtype.finite eV.symm,
      (congrArg (· + 1) (Nat.card_congr eV)).trans
        (natCard_subtype_ne (m.toHom.toV (ULift.up 0)))⟩

end VertexCountDecrease

section BDDInvariance

private theorem leafResult_isBDD [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {b : Bool} {u v : D.graph.V} (huv : u ≠ v)
    (hlu : D.labelV u = .bool b) (hlv : D.labelV v = .bool b)
    (hleaf_u : IsLeaf D u) (hleaf_v : IsLeaf D v) :
    IsBDD (leafResult D u v huv) := by
  let R := leafResult D u v huv
  have hnot_root : ∀ w : D.graph.V, IsLeaf D w → ∀ w' : D.graph.V, w ≠ w' → ¬ IsRoot D w := by
    intro w hlw w' hne hr
    obtain ⟨p⟩ := hD.reachable_from_root hr w'
    cases p with
    | nil _ => exact hne rfl
    | cons e hs _ _ => exact (isLeaf_iff D w).mp hlw e hs
  have hru_ne : ∀ {r}, IsRoot D r → r ≠ u := fun hr h ↦
    hnot_root u hleaf_u v huv (h ▸ hr)
  have hrv_ne : ∀ {r}, IsRoot D r → r ≠ v := fun hr h ↦
    hnot_root v hleaf_v u huv.symm (h ▸ hr)
  have hsrc_eq : ∀ e : D.graph.E, R.graph.src e = ⟨D.graph.src e, (isLeaf_iff D v).mp hleaf_v e⟩ :=
    fun e ↦ mergeVertex_ne huv ((isLeaf_iff D v).mp hleaf_v e)
  have hleaf_iff : ∀ w : R.graph.V, IsLeaf R w ↔ IsLeaf D w.1 := fun w ↦ by
    simp only [isLeaf_iff]
    constructor
    · intro hl e hs
      exact hl e (by rw [hsrc_eq e]; exact Subtype.ext hs)
    · intro hl e hs
      rw [hsrc_eq e] at hs
      exact hl e (congrArg Subtype.val hs)
  have hint_iff : ∀ w : R.graph.V, IsInternal R w ↔ IsInternal D w.1 := fun w ↦ by
    rw [← not_isLeaf_iff_isInternal, ← not_isLeaf_iff_isInternal, hleaf_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hru⟩ := hD.unique_root
    have hrv : r ≠ v := hrv_ne hr
    have hru' : r ≠ u := hru_ne hr
    refine ⟨⟨r, hrv⟩, ?_, ?_⟩
    · refine (isRoot_iff R ⟨r, hrv⟩).mpr fun e ht ↦ ?_
      by_cases htv : D.graph.tgt e = v
      · change mergeVertex u v huv (D.graph.tgt e) = ⟨r, hrv⟩ at ht
        rw [htv, mergeVertex_eq] at ht
        exact hru' (congrArg Subtype.val ht).symm
      · change mergeVertex u v huv (D.graph.tgt e) = ⟨r, hrv⟩ at ht
        rw [mergeVertex_ne huv htv] at ht
        exact (isRoot_iff D r).mp hr e (congrArg Subtype.val ht)
    · intro ⟨w, hwv⟩ hw
      apply Subtype.ext
      by_contra hwr
      have hnr : ¬ IsRoot D w := fun h ↦ hwr (hru w h)
      rw [isRoot_iff] at hnr
      push Not at hnr
      obtain ⟨e, he⟩ := hnr
      refine (isRoot_iff R ⟨w, hwv⟩).mp hw e ?_
      change mergeVertex u v huv (D.graph.tgt e) = ⟨w, hwv⟩
      rw [he, mergeVertex_ne huv hwv]
  · intro w hw
    exact hD.leaf_label w.1 ((hleaf_iff w).mp hw)
  · intro e
    exact hD.edge_label e
  · intro w hw
    exact hD.internal_label w.1 ((hint_iff w).mp hw)
  · intro w hw bit
    obtain ⟨e, ⟨hes, hel⟩, heu⟩ := hD.internal_out w.1 ((hint_iff w).mp hw) bit
    refine ⟨e, ⟨by rw [hsrc_eq e]; exact Subtype.ext hes, hel⟩, fun e' ⟨he's, he'l⟩ ↦ ?_⟩
    rw [hsrc_eq e'] at he's
    exact heu e' ⟨congrArg Subtype.val he's, he'l⟩
  · have hlift : ∀ {a b' : R.graph.V} (p : DirGraph.Walk R.graph a b'),
        ∃ (c : D.graph.V) (q : DirGraph.Walk D.graph a.1 c),
          walkVarLabels R p = walkVarLabels D q := by
      intro a b' p
      induction p with
      | nil w =>
        exact ⟨w.1, .nil w.1, by rw [walkVarLabels_nil, walkVarLabels_nil]; rfl⟩
      | @cons a₁ a₂ a₃ e hs ht p₁ ih =>
        have hconsR := walkVarLabels_cons R e hs ht p₁
        have hs1 : D.graph.src e = a₁.1 := by
          have hs' := hs
          rw [hsrc_eq e] at hs'
          exact congrArg Subtype.val hs'
        by_cases htv : D.graph.tgt e = v
        · have ht' : mergeVertex u v huv (D.graph.tgt e) = a₂ := ht
          rw [htv, mergeVertex_eq] at ht'
          cases p₁ with
          | nil _ =>
            let eD : D.graph.E := e
            have hconsD := walkVarLabels_cons D eD hs1 htv (.nil v)
            refine ⟨v, .cons eD hs1 htv (.nil v), ?_⟩
            rw [hconsR, walkVarLabels_nil, hconsD, walkVarLabels_nil]
            have ha₂u : a₂.1 = u := (congrArg Subtype.val ht').symm
            change (match (D.labelV a₁.1).getVar with
                | some x => x :: match (D.labelV a₂.1).getVar with | some y => [y] | none => []
                | none => match (D.labelV a₂.1).getVar with | some y => [y] | none => []) = _
            rw [ha₂u, hlu, hlv]
            rfl
          | cons e' hs' _ _ =>
            rw [hsrc_eq e'] at hs'
            have hsu : D.graph.src e' = u :=
              (congrArg Subtype.val hs').trans (congrArg Subtype.val ht').symm
            exact ((isLeaf_iff D u).mp hleaf_u e' hsu).elim
        · have ht' : mergeVertex u v huv (D.graph.tgt e) = a₂ := ht
          rw [mergeVertex_ne huv htv] at ht'
          have ht1 : D.graph.tgt e = a₂.1 := congrArg Subtype.val ht'
          obtain ⟨c, q₁, hq₁⟩ := ih
          let eD : D.graph.E := e
          refine ⟨c, .cons eD hs1 ht1 q₁, ?_⟩
          rw [hconsR, walkVarLabels_cons, hq₁]
          rfl
    intro a b' p
    obtain ⟨c, q, hq⟩ := hlift p
    rw [hq]
    exact hD.nodup_vars q

private theorem mergeIsoResult_isBDD [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {x₀ : X} {x y z u : D.graph.V}
    (hxy : x ≠ y) (hzy : z ≠ y) (huy : u ≠ y) (hxz : x ≠ z) (hxu : x ≠ u)
    (hlx : D.labelV x = .var x₀) (hly : D.labelV y = .var x₀)
    {ex0 ex1 ey0 ey1 : D.graph.E}
    (hsx0 : D.graph.src ex0 = x) (htx0 : D.graph.tgt ex0 = z) (hlx0 : D.labelE ex0 = .bool false)
    (hsx1 : D.graph.src ex1 = x) (htx1 : D.graph.tgt ex1 = u) (hlx1 : D.labelE ex1 = .bool true)
    (hsy0 : D.graph.src ey0 = y) (hty0 : D.graph.tgt ey0 = z) (hly0 : D.labelE ey0 = .bool false)
    (hsy1 : D.graph.src ey1 = y) (hty1 : D.graph.tgt ey1 = u) (hly1 : D.labelE ey1 = .bool true)
    (hctx_src : ∀ e : D.graph.E, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 →
      D.graph.src e ≠ x ∧ D.graph.src e ≠ y) :
    IsBDD (mergeIsoResult D x y z u hxy hzy huy ex0 ex1 ey0 ey1) := by
  let R := mergeIsoResult D x y z u hxy hzy huy ex0 ex1 ey0 ey1
  have hout_x : ∀ e : D.graph.E, D.graph.src e = x → e = ex0 ∨ e = ex1 := fun e hs ↦ by
    obtain ⟨bit, hbit⟩ := hD.edge_label e
    cases bit
    · exact Or.inl ((hD.internal_out x ((isInternal_iff D x).mpr ⟨ex0, hsx0⟩) false).unique
        ⟨hs, hbit⟩ ⟨hsx0, hlx0⟩)
    · exact Or.inr ((hD.internal_out x ((isInternal_iff D x).mpr ⟨ex1, hsx1⟩) true).unique
        ⟨hs, hbit⟩ ⟨hsx1, hlx1⟩)
  have hout_y : ∀ e : D.graph.E, D.graph.src e = y → e = ey0 ∨ e = ey1 := fun e hs ↦ by
    obtain ⟨bit, hbit⟩ := hD.edge_label e
    cases bit
    · exact Or.inl ((hD.internal_out y ((isInternal_iff D y).mpr ⟨ey0, hsy0⟩) false).unique
        ⟨hs, hbit⟩ ⟨hsy0, hly0⟩)
    · exact Or.inr ((hD.internal_out y ((isInternal_iff D y).mpr ⟨ey1, hsy1⟩) true).unique
        ⟨hs, hbit⟩ ⟨hsy1, hly1⟩)
  have hnot_root_x : ¬ IsRoot D x := fun hrx ↦ by
    obtain ⟨p⟩ := hD.reachable_from_root hrx y
    cases p with
    | nil _ => exact hxy rfl
    | cons e hs ht q =>
      rcases hout_x e hs with rfl | rfl
      · have h0 := hD.acyclic (.cons ey0 hsy0 (hty0.trans (htx0.symm.trans ht)) q)
        cases h0
      · have h0 := hD.acyclic (.cons ey1 hsy1 (hty1.trans (htx1.symm.trans ht)) q)
        cases h0
  have hnot_root_y : ¬ IsRoot D y := fun hry ↦ by
    obtain ⟨p⟩ := hD.reachable_from_root hry x
    cases p with
    | nil _ => exact hxy rfl
    | cons e hs ht q =>
      rcases hout_y e hs with rfl | rfl
      · have h0 := hD.acyclic (.cons ex0 hsx0 (htx0.trans (hty0.symm.trans ht)) q)
        cases h0
      · have h0 := hD.acyclic (.cons ex1 hsx1 (htx1.trans (hty1.symm.trans ht)) q)
        cases h0
  have hnot_root_z : ¬ IsRoot D z := fun hrz ↦ (isRoot_iff D z).mp hrz ex0 htx0
  have hnot_root_u : ¬ IsRoot D u := fun hru ↦ (isRoot_iff D u).mp hru ex1 htx1
  have hsrc_inl : ∀ e' : { e : D.graph.E // e ≠ ex0 ∧ e ≠ ex1 ∧ e ≠ ey0 ∧ e ≠ ey1 },
      R.graph.src (.inl e') =
        ⟨D.graph.src e'.1, (hctx_src e'.1 e'.2.1 e'.2.2.1 e'.2.2.2.1 e'.2.2.2.2).2⟩ := fun e' ↦
    mergeVertex_ne hxy (hctx_src e'.1 e'.2.1 e'.2.2.1 e'.2.2.2.1 e'.2.2.2.2).2
  have hnot_src_inl_x : ∀ e' : { e : D.graph.E // e ≠ ex0 ∧ e ≠ ex1 ∧ e ≠ ey0 ∧ e ≠ ey1 },
      R.graph.src (.inl e') ≠ ⟨x, hxy⟩ := fun e' h ↦ by
    rw [hsrc_inl e'] at h
    exact (hctx_src e'.1 e'.2.1 e'.2.2.1 e'.2.2.2.1 e'.2.2.2.2).1 (congrArg Subtype.val h)
  have hleaf_iff_ne : ∀ w : R.graph.V, w.1 ≠ x → (IsLeaf R w ↔ IsLeaf D w.1) := fun w hwx ↦ by
    simp only [isLeaf_iff]
    constructor
    · intro hl e hs
      have h0 : e ≠ ex0 := fun h ↦ hwx (by rw [← hs, h, hsx0])
      have h1 : e ≠ ex1 := fun h ↦ hwx (by rw [← hs, h, hsx1])
      have h2 : e ≠ ey0 := fun h ↦ w.2 (by rw [← hs, h, hsy0])
      have h3 : e ≠ ey1 := fun h ↦ w.2 (by rw [← hs, h, hsy1])
      exact hl (.inl ⟨e, h0, h1, h2, h3⟩) (by rw [hsrc_inl]; exact Subtype.ext hs)
    · intro hl e hs
      cases e with
      | inl e' =>
        rw [hsrc_inl e'] at hs
        exact hl e'.1 (congrArg Subtype.val hs)
      | inr b => exact hwx (congrArg Subtype.val hs).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hru⟩ := hD.unique_root
    have hrx : r ≠ x := fun h ↦ hnot_root_x (h ▸ hr)
    have hry : r ≠ y := fun h ↦ hnot_root_y (h ▸ hr)
    have hrz : r ≠ z := fun h ↦ hnot_root_z (h ▸ hr)
    have hru' : r ≠ u := fun h ↦ hnot_root_u (h ▸ hr)
    refine ⟨⟨r, hry⟩, ?_, ?_⟩
    · refine (isRoot_iff R ⟨r, hry⟩).mpr fun e ht ↦ ?_
      cases e with
      | inl e' =>
        change mergeVertex x y hxy (D.graph.tgt e'.1) = ⟨r, hry⟩ at ht
        by_cases hty : D.graph.tgt e'.1 = y
        · rw [hty, mergeVertex_eq] at ht
          exact hrx (congrArg Subtype.val ht).symm
        · rw [mergeVertex_ne hxy hty] at ht
          exact (isRoot_iff D r).mp hr e'.1 (congrArg Subtype.val ht)
      | inr b =>
        rcases b with ⟨bit⟩
        cases bit
        · exact hrz (congrArg Subtype.val ht).symm
        · exact hru' (congrArg Subtype.val ht).symm
    · intro ⟨w, hwy⟩ hw
      apply Subtype.ext
      by_cases hwz : w = z
      · exfalso
        exact (isRoot_iff R ⟨w, hwy⟩).mp hw (.inr (ULift.up false)) (Subtype.ext hwz.symm)
      · by_cases hwu : w = u
        · exfalso
          exact (isRoot_iff R ⟨w, hwy⟩).mp hw (.inr (ULift.up true)) (Subtype.ext hwu.symm)
        · by_contra hwr
          have hnr : ¬ IsRoot D w := fun h ↦ hwr (hru w h)
          rw [isRoot_iff] at hnr
          push Not at hnr
          obtain ⟨e, he⟩ := hnr
          have h0 : e ≠ ex0 := fun h ↦ hwz (by rw [← he, h, htx0])
          have h1 : e ≠ ex1 := fun h ↦ hwu (by rw [← he, h, htx1])
          have h2 : e ≠ ey0 := fun h ↦ hwz (by rw [← he, h, hty0])
          have h3 : e ≠ ey1 := fun h ↦ hwu (by rw [← he, h, hty1])
          refine (isRoot_iff R ⟨w, hwy⟩).mp hw (.inl ⟨e, h0, h1, h2, h3⟩) ?_
          change mergeVertex x y hxy (D.graph.tgt e) = ⟨w, hwy⟩
          rw [he, mergeVertex_ne hxy hwy]
  · intro w hw
    by_cases hwx : w.1 = x
    · exfalso
      exact (isLeaf_iff R w).mp hw (.inr (ULift.up false)) (Subtype.ext hwx.symm)
    · exact hD.leaf_label w.1 ((hleaf_iff_ne w hwx).mp hw)
  · intro e
    cases e with
    | inl e' => exact hD.edge_label e'.1
    | inr b => exact ⟨b.down, rfl⟩
  · intro w hw
    by_cases hwx : w.1 = x
    · exact ⟨x₀, by change D.labelV w.1 = .var x₀; rw [hwx, hlx]⟩
    · have hint : IsInternal D w.1 :=
        not_isLeaf_iff_isInternal.mp (fun hl ↦ not_isLeaf_iff_isInternal.mpr hw
          ((hleaf_iff_ne w hwx).mpr hl))
      exact hD.internal_label w.1 hint
  · intro w hw bit
    by_cases hwx : w.1 = x
    · refine ⟨.inr (ULift.up bit), ⟨Subtype.ext hwx.symm, rfl⟩, fun e' ⟨he's, he'l⟩ ↦ ?_⟩
      cases e' with
      | inl e'' =>
        exact (hnot_src_inl_x e'' (he's.trans (Subtype.ext hwx))).elim
      | inr b' =>
        rcases b' with ⟨bit'⟩
        change BDDLabel.bool bit' = BDDLabel.bool bit at he'l
        cases he'l
        rfl
    · have hint : IsInternal D w.1 :=
        not_isLeaf_iff_isInternal.mp (fun hl ↦ not_isLeaf_iff_isInternal.mpr hw
          ((hleaf_iff_ne w hwx).mpr hl))
      obtain ⟨e, ⟨hes, hel⟩, heu⟩ := hD.internal_out w.1 hint bit
      have h0 : e ≠ ex0 := fun h ↦ hwx (by rw [← hes, h, hsx0])
      have h1 : e ≠ ex1 := fun h ↦ hwx (by rw [← hes, h, hsx1])
      have h2 : e ≠ ey0 := fun h ↦ w.2 (by rw [← hes, h, hsy0])
      have h3 : e ≠ ey1 := fun h ↦ w.2 (by rw [← hes, h, hsy1])
      refine ⟨.inl ⟨e, h0, h1, h2, h3⟩,
        ⟨by rw [hsrc_inl]; exact Subtype.ext hes, hel⟩, fun e' ⟨he's, he'l⟩ ↦ ?_⟩
      cases e' with
      | inl e'' =>
        rw [hsrc_inl e''] at he's
        exact congrArg Sum.inl (Subtype.ext (heu e''.1 ⟨congrArg Subtype.val he's, he'l⟩))
      | inr b' =>
        exact (hwx (congrArg Subtype.val he's).symm).elim
  · have hlift : ∀ {a b : R.graph.V} (p : DirGraph.Walk R.graph a b) (a' : D.graph.V),
        mergeVertex x y hxy a' = a →
        ∃ (b' : D.graph.V) (q : DirGraph.Walk D.graph a' b'),
          walkVarLabels R p = walkVarLabels D q := by
      intro a b p
      induction p with
      | nil w =>
        intro a' ha'
        refine ⟨a', .nil a', ?_⟩
        rw [walkVarLabels_nil, walkVarLabels_nil]
        by_cases hay : a' = y
        · subst hay
          rw [mergeVertex_eq] at ha'
          have hxw : x = w.1 := congrArg Subtype.val ha'
          change (match (D.labelV w.1).getVar with | some v => [v] | none => []) = _
          rw [← hxw, hlx, hly]
          rfl
        · rw [mergeVertex_ne hxy hay] at ha'
          have haw : a' = w.1 := congrArg Subtype.val ha'
          change (match (D.labelV w.1).getVar with | some v => [v] | none => []) = _
          rw [haw]
          rfl
      | @cons a₁ a₂ a₃ e hs ht p₁ ih =>
        intro a' ha'
        have hconsR := walkVarLabels_cons R e hs ht p₁
        cases e with
        | inl e' =>
          have hs' := hs
          rw [hsrc_inl e'] at hs'
          have hse : D.graph.src e'.1 = a₁.1 := congrArg Subtype.val hs'
          have ha₁_ne_x : a₁.1 ≠ x := by
            rw [← hse]
            exact (hctx_src e'.1 e'.2.1 e'.2.2.1 e'.2.2.2.1 e'.2.2.2.2).1
          have ha'_eq : a' = a₁.1 := by
            by_cases hay : a' = y
            · subst hay
              rw [mergeVertex_eq] at ha'
              exact (ha₁_ne_x (congrArg Subtype.val ha').symm).elim
            · rw [mergeVertex_ne hxy hay] at ha'
              exact congrArg Subtype.val ha'
          obtain ⟨b', q₁, hq₁⟩ := ih (D.graph.tgt e'.1) ht
          refine ⟨b', .cons e'.1 (hse.trans ha'_eq.symm) rfl q₁, ?_⟩
          rw [hconsR, walkVarLabels_cons, hq₁]
          change (match (D.labelV a₁.1).getVar with
              | some v => v :: walkVarLabels D q₁ | none => walkVarLabels D q₁) = _
          rw [ha'_eq]
          rfl
        | inr bit =>
          have ha₁_x : a₁.1 = x := (congrArg Subtype.val hs).symm
          have ha'_xy : a' = x ∨ a' = y := by
            by_cases hay : a' = y
            · exact Or.inr hay
            · rw [mergeVertex_ne hxy hay] at ha'
              exact Or.inl ((congrArg Subtype.val ha').trans ha₁_x)
          rcases bit with ⟨bit⟩
          cases bit
          · have htz : mergeVertex x y hxy z = a₂ :=
              (mergeVertex_ne hxy hzy).trans ht
            obtain ⟨b', q₁, hq₁⟩ := ih z htz
            rcases ha'_xy with rfl | rfl
            · refine ⟨b', .cons ex0 hsx0 htx0 q₁, ?_⟩
              rw [hconsR, walkVarLabels_cons, hq₁]
              change (match (D.labelV a₁.1).getVar with
                  | some v => v :: walkVarLabels D q₁ | none => walkVarLabels D q₁) = _
              rw [ha₁_x]
              rfl
            · refine ⟨b', .cons ey0 hsy0 hty0 q₁, ?_⟩
              rw [hconsR, walkVarLabels_cons, hq₁]
              change (match (D.labelV a₁.1).getVar with
                  | some v => v :: walkVarLabels D q₁ | none => walkVarLabels D q₁) = _
              rw [ha₁_x, hlx, hly]
              rfl
          · have htu : mergeVertex x y hxy u = a₂ :=
              (mergeVertex_ne hxy huy).trans ht
            obtain ⟨b', q₁, hq₁⟩ := ih u htu
            rcases ha'_xy with rfl | rfl
            · refine ⟨b', .cons ex1 hsx1 htx1 q₁, ?_⟩
              rw [hconsR, walkVarLabels_cons, hq₁]
              change (match (D.labelV a₁.1).getVar with
                  | some v => v :: walkVarLabels D q₁ | none => walkVarLabels D q₁) = _
              rw [ha₁_x]
              rfl
            · refine ⟨b', .cons ey1 hsy1 hty1 q₁, ?_⟩
              rw [hconsR, walkVarLabels_cons, hq₁]
              change (match (D.labelV a₁.1).getVar with
                  | some v => v :: walkVarLabels D q₁ | none => walkVarLabels D q₁) = _
              rw [ha₁_x, hlx, hly]
              rfl
    intro a b p
    obtain ⟨b', q, hq⟩ := hlift p a.1 (mergeVertex_ne hxy a.2)
    rw [hq]
    exact hD.nodup_vars q

private theorem elimVacuousResult_isBDD [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {x y : D.graph.V} (hyx : y ≠ x) {e0 e1 : D.graph.E}
    (hs0 : D.graph.src e0 = x) (ht0 : D.graph.tgt e0 = y)
    (hs1 : D.graph.src e1 = x) (ht1 : D.graph.tgt e1 = y)
    (hctx_src : ∀ e : D.graph.E, e ≠ e0 → e ≠ e1 → D.graph.src e ≠ x) :
    IsBDD (elimVacuousResult D x y hyx e0 e1) := by
  let R := elimVacuousResult D x y hyx e0 e1
  have hsrc_eq : ∀ e' : R.graph.E,
      R.graph.src e' = ⟨D.graph.src e'.1, hctx_src e'.1 e'.2.1 e'.2.2⟩ := fun e' ↦
    mergeVertex_ne hyx (hctx_src e'.1 e'.2.1 e'.2.2)
  have hleaf_iff : ∀ w : R.graph.V, IsLeaf R w ↔ IsLeaf D w.1 := fun w ↦ by
    simp only [isLeaf_iff]
    constructor
    · intro hl e hs
      have h0 : e ≠ e0 := fun h ↦ w.2 (by rw [← hs, h, hs0])
      have h1 : e ≠ e1 := fun h ↦ w.2 (by rw [← hs, h, hs1])
      let eR : R.graph.E := ⟨e, h0, h1⟩
      exact hl eR (by rw [hsrc_eq eR]; exact Subtype.ext hs)
    · intro hl e' hs
      rw [hsrc_eq e'] at hs
      exact hl e'.1 (congrArg Subtype.val hs)
  have hint_iff : ∀ w : R.graph.V, IsInternal R w ↔ IsInternal D w.1 := fun w ↦ by
    rw [← not_isLeaf_iff_isInternal, ← not_isLeaf_iff_isInternal, hleaf_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hru⟩ := hD.unique_root
    by_cases hrx : r = x
    · subst hrx
      refine ⟨⟨y, hyx⟩, ?_, ?_⟩
      · refine (isRoot_iff R ⟨y, hyx⟩).mpr fun e' ht ↦ ?_
        change mergeVertex y r hyx (D.graph.tgt e'.1) = ⟨y, hyx⟩ at ht
        by_cases htx : D.graph.tgt e'.1 = r
        · exact (isRoot_iff D r).mp hr e'.1 htx
        · rw [mergeVertex_ne hyx htx] at ht
          have hty : D.graph.tgt e'.1 = y := congrArg Subtype.val ht
          have hsne : D.graph.src e'.1 ≠ r := hctx_src e'.1 e'.2.1 e'.2.2
          obtain ⟨p⟩ := hD.reachable_from_root hr (D.graph.src e'.1)
          generalize hsrc_e' : D.graph.src e'.1 = s at hsne p
          cases p with
          | nil _ => exact hsne rfl
          | cons f hsf htf q =>
            have hfy : D.graph.tgt f = y := by
              by_cases hf0 : f = e0
              · rw [hf0, ht0]
              · by_cases hf1 : f = e1
                · rw [hf1, ht1]
                · exact (hctx_src f hf0 hf1 hsf).elim
            have hq' : DirGraph.Walk D.graph y s :=
              (hfy.symm.trans htf) ▸ q
            have hcyc := hD.acyclic (hq'.snoc e'.1 hsrc_e' hty)
            rw [DirGraph.Walk.length_snoc] at hcyc
            omega
      · intro ⟨w, hwx⟩ hw
        apply Subtype.ext
        change w = y
        by_contra hwy
        have hnr : ¬ IsRoot D w := fun h ↦ hwx (hru w h)
        rw [isRoot_iff] at hnr
        push Not at hnr
        obtain ⟨e, he⟩ := hnr
        have h0 : e ≠ e0 := fun h ↦ hwy (by rw [← he, h, ht0])
        have h1 : e ≠ e1 := fun h ↦ hwy (by rw [← he, h, ht1])
        refine (isRoot_iff R ⟨w, hwx⟩).mp hw ⟨e, h0, h1⟩ ?_
        change mergeVertex y r hyx (D.graph.tgt e) = ⟨w, hwx⟩
        rw [he, mergeVertex_ne hyx hwx]
    · have hry : r ≠ y := fun h ↦ (isRoot_iff D r).mp hr e0 (ht0.trans h.symm)
      refine ⟨⟨r, hrx⟩, ?_, ?_⟩
      · refine (isRoot_iff R ⟨r, hrx⟩).mpr fun e' ht ↦ ?_
        change mergeVertex y x hyx (D.graph.tgt e'.1) = ⟨r, hrx⟩ at ht
        by_cases htx : D.graph.tgt e'.1 = x
        · rw [htx, mergeVertex_eq] at ht
          exact hry (congrArg Subtype.val ht).symm
        · rw [mergeVertex_ne hyx htx] at ht
          exact (isRoot_iff D r).mp hr e'.1 (congrArg Subtype.val ht)
      · intro ⟨w, hwx⟩ hw
        apply Subtype.ext
        change w = r
        by_cases hwy : w = y
        · exfalso
          have hnrx : ¬ IsRoot D x := fun h ↦ hrx (hru x h).symm
          rw [isRoot_iff] at hnrx
          push Not at hnrx
          obtain ⟨e, he⟩ := hnrx
          have h0 : e ≠ e0 := fun h ↦ hyx (by rw [← ht0, ← h, he])
          have h1 : e ≠ e1 := fun h ↦ hyx (by rw [← ht1, ← h, he])
          refine (isRoot_iff R ⟨w, hwx⟩).mp hw ⟨e, h0, h1⟩ ?_
          change mergeVertex y x hyx (D.graph.tgt e) = ⟨w, hwx⟩
          rw [he, mergeVertex_eq]
          exact Subtype.ext hwy.symm
        · by_contra hwr
          have hnr : ¬ IsRoot D w := fun h ↦ hwr (hru w h)
          rw [isRoot_iff] at hnr
          push Not at hnr
          obtain ⟨e, he⟩ := hnr
          have h0 : e ≠ e0 := fun h ↦ hwy (by rw [← he, h, ht0])
          have h1 : e ≠ e1 := fun h ↦ hwy (by rw [← he, h, ht1])
          refine (isRoot_iff R ⟨w, hwx⟩).mp hw ⟨e, h0, h1⟩ ?_
          change mergeVertex y x hyx (D.graph.tgt e) = ⟨w, hwx⟩
          rw [he, mergeVertex_ne hyx hwx]
  · intro w hw
    exact hD.leaf_label w.1 ((hleaf_iff w).mp hw)
  · intro e'
    exact hD.edge_label e'.1
  · intro w hw
    exact hD.internal_label w.1 ((hint_iff w).mp hw)
  · intro w hw bit
    obtain ⟨e, ⟨hes, hel⟩, heu⟩ := hD.internal_out w.1 ((hint_iff w).mp hw) bit
    have h0 : e ≠ e0 := fun h ↦ w.2 (by rw [← hes, h, hs0])
    have h1 : e ≠ e1 := fun h ↦ w.2 (by rw [← hes, h, hs1])
    let eR : R.graph.E := ⟨e, h0, h1⟩
    refine ⟨eR, ⟨by rw [hsrc_eq eR]; exact Subtype.ext hes, hel⟩, fun e' ⟨he's, he'l⟩ ↦ ?_⟩
    rw [hsrc_eq e'] at he's
    exact Subtype.ext (heu e'.1 ⟨congrArg Subtype.val he's, he'l⟩)
  · have hlift : ∀ {a b : R.graph.V} (p : DirGraph.Walk R.graph a b),
        ∃ q : DirGraph.Walk D.graph a.1 b.1, (walkVarLabels R p).Sublist (walkVarLabels D q) := by
      intro a b p
      induction p with
      | nil w =>
        exact ⟨.nil w.1, by rw [walkVarLabels_nil, walkVarLabels_nil]; exact List.Sublist.refl _⟩
      | @cons a₁ a₂ a₃ e' hs ht p₁ ih =>
        have hconsR := walkVarLabels_cons R e' hs ht p₁
        have hs1 : D.graph.src e'.1 = a₁.1 := by
          have hs' := hs
          rw [hsrc_eq e'] at hs'
          exact congrArg Subtype.val hs'
        obtain ⟨q₁, hsub₁⟩ := ih
        by_cases htx : D.graph.tgt e'.1 = x
        · have ht' : mergeVertex y x hyx (D.graph.tgt e'.1) = a₂ := ht
          rw [htx, mergeVertex_eq] at ht'
          have ha₂y : y = a₂.1 := congrArg Subtype.val ht'
          let q : DirGraph.Walk D.graph a₁.1 a₃.1 :=
            .cons e'.1 hs1 htx (.cons e0 hs0 (ht0.trans ha₂y) q₁)
          refine ⟨q, ?_⟩
          rw [hconsR]
          simp only [q, walkVarLabels_cons]
          have hsub_mid : (walkVarLabels R p₁).Sublist
              (match (D.labelV x).getVar with
               | some vx => vx :: walkVarLabels D q₁
               | none => walkVarLabels D q₁) := by
            cases (D.labelV x).getVar with
            | none => exact hsub₁
            | some vx => exact List.Sublist.cons vx hsub₁
          change (match (D.labelV a₁.1).getVar with
              | some v => v :: walkVarLabels R p₁ | none => walkVarLabels R p₁).Sublist _
          cases (D.labelV a₁.1).getVar with
          | none => exact hsub_mid
          | some va => exact List.Sublist.cons_cons va hsub_mid
        · have ht' : mergeVertex y x hyx (D.graph.tgt e'.1) = a₂ := ht
          rw [mergeVertex_ne hyx htx] at ht'
          have ht1 : D.graph.tgt e'.1 = a₂.1 := congrArg Subtype.val ht'
          refine ⟨.cons e'.1 hs1 ht1 q₁, ?_⟩
          rw [hconsR, walkVarLabels_cons]
          change (match (D.labelV a₁.1).getVar with
              | some v => v :: walkVarLabels R p₁ | none => walkVarLabels R p₁).Sublist _
          cases (D.labelV a₁.1).getVar with
          | none => exact hsub₁
          | some va => exact List.Sublist.cons_cons va hsub₁
    intro a b p
    obtain ⟨q, hsub⟩ := hlift p
    exact (hD.nodup_vars q).sublist hsub

/-- Lemma 5.1 (invariance): every `PBPO+` reduction step from a BDD yields a BDD. -/
theorem bddRawStep_preserves_isBDD [Finite X] {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) (hstep : bddRawStep X D D') : IsBDD D' := by
  rcases (bddRawStep_cases_iff X).mp hstep with ⟨b, m, α, h⟩ | ⟨x₀, m, α, h⟩ | ⟨m, α, h⟩
  · obtain ⟨huv, hlu, hlv, hleaf_u, hleaf_v, ⟨e⟩⟩ := leafRule_step_iso h
    exact (leafResult_isBDD hD huv hlu hlv hleaf_u hleaf_v).of_iso e.symm
  · obtain ⟨hxy, hzy, huy, hxz, hxu, _, hlx, hly, hsx0, htx0, hlx0, hsx1, htx1, hlx1,
        hsy0, hty0, hly0, hsy1, hty1, hly1, hctx_src, ⟨e⟩⟩ := mergeIsoRule_step_iso h
    exact (mergeIsoResult_isBDD hD hxy hzy huy hxz hxu hlx hly hsx0 htx0 hlx0 hsx1 htx1 hlx1
      hsy0 hty0 hly0 hsy1 hty1 hly1 hctx_src).of_iso e.symm
  · obtain ⟨hyx, hs0, ht0, _, hs1, ht1, _, hctx_src, ⟨e⟩⟩ := elimVacuousRule_step_iso h
    exact (elimVacuousResult_isBDD hD hyx hs0 ht0 hs1 ht1 hctx_src).of_iso e.symm

/-- Multi-step preservation of `IsBDD` along `Relation.ReflTransGen (bddRawStep X)`. -/
theorem bddRawStep_reflTransGen_preserves_isBDD [Finite X]
    {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) (hsteps : Relation.ReflTransGen (bddRawStep X) D D') : IsBDD D' := by
  induction hsteps with
  | refl => exact hD
  | tail _ hstep ih => exact bddRawStep_preserves_isBDD ih hstep

end BDDInvariance

section NormalFormsAndReduction

private theorem hasIsoSubgraph_of_leaves {D : LabeledGraph.{u, u} (BDDLabel X)}
    {b : Bool} {u v : D.graph.V} (hlu : D.labelV u = .bool b) (hlv : D.labelV v = .bool b)
    (hleaf_u : IsLeaf D u) (hleaf_v : IsLeaf D v) :
    HasIsoSubgraph D u v := by
  have huniqV : ∀ (a : D.graph.V), IsLeaf D a →
      ∀ w : (D.rootedSubgraph a).graph.V, w = ⟨a, ⟨.nil a⟩⟩ := fun a hla ⟨w, ⟨p⟩⟩ ↦ by
    cases p with
    | nil _ => rfl
    | cons e hs _ _ => exact ((isLeaf_iff D a).mp hla e hs).elim
  have hemptyE : ∀ (a : D.graph.V), IsLeaf D a →
      ∀ e : (D.rootedSubgraph a).graph.E, False := fun a hla ⟨e, ⟨p⟩⟩ ↦ by
    cases p with
    | nil _ => exact (isLeaf_iff D _).mp hla e rfl
    | cons f hs _ _ => exact (isLeaf_iff D _).mp hla f hs
  let eV : (D.rootedSubgraph u).graph.V ≃ (D.rootedSubgraph v).graph.V :=
    { toFun := fun _ ↦ ⟨v, ⟨.nil v⟩⟩
      invFun := fun _ ↦ ⟨u, ⟨.nil u⟩⟩
      left_inv := fun w ↦ (huniqV u hleaf_u w).symm
      right_inv := fun w ↦ (huniqV v hleaf_v w).symm }
  let eE : (D.rootedSubgraph u).graph.E ≃ (D.rootedSubgraph v).graph.E :=
    { toFun := fun e ↦ (hemptyE u hleaf_u e).elim
      invFun := fun e ↦ (hemptyE v hleaf_v e).elim
      left_inv := fun e ↦ (hemptyE u hleaf_u e).elim
      right_inv := fun e ↦ (hemptyE v hleaf_v e).elim }
  have hsrc : ∀ e, eV ((D.rootedSubgraph u).graph.src e) =
      (D.rootedSubgraph v).graph.src (eE e) := fun e ↦ (hemptyE u hleaf_u e).elim
  have htgt : ∀ e, eV ((D.rootedSubgraph u).graph.tgt e) =
      (D.rootedSubgraph v).graph.tgt (eE e) := fun e ↦ (hemptyE u hleaf_u e).elim
  have hlabV : ∀ w, (D.rootedSubgraph u).labelV w = (D.rootedSubgraph v).labelV (eV w) := fun w ↦ by
    have hw := huniqV u hleaf_u w
    rw [hw]
    exact hlu.trans hlv.symm
  have hlabE : ∀ e, (D.rootedSubgraph u).labelE e = (D.rootedSubgraph v).labelE (eE e) :=
    fun e ↦ (hemptyE u hleaf_u e).elim
  exact (hasIsoSubgraph_iff D u v).mpr
    ⟨LabeledGraph.isoOfEquiv eV eE hsrc htgt hlabV hlabE,
      LabeledGraph.isoOfEquiv_hom_toV eV eE hsrc htgt hlabV hlabE _⟩

private theorem hasIsoSubgraph_of_mergeIso {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {x₀ : X} {x y z u : D.graph.V} (hxy : x ≠ y)
    (hlx : D.labelV x = .var x₀) (hly : D.labelV y = .var x₀)
    {ex0 ex1 ey0 ey1 : D.graph.E}
    (hsx0 : D.graph.src ex0 = x) (htx0 : D.graph.tgt ex0 = z) (hlx0 : D.labelE ex0 = .bool false)
    (hsx1 : D.graph.src ex1 = x) (htx1 : D.graph.tgt ex1 = u) (hlx1 : D.labelE ex1 = .bool true)
    (hsy0 : D.graph.src ey0 = y) (hty0 : D.graph.tgt ey0 = z) (hly0 : D.labelE ey0 = .bool false)
    (hsy1 : D.graph.src ey1 = y) (hty1 : D.graph.tgt ey1 = u) (hly1 : D.labelE ey1 = .bool true)
    (hctx_src : ∀ e : D.graph.E, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 →
      D.graph.src e ≠ x ∧ D.graph.src e ≠ y) :
    HasIsoSubgraph D x y := by
  classical
  have hout_x : ∀ e : D.graph.E, D.graph.src e = x → e = ex0 ∨ e = ex1 := fun e hs ↦ by
    by_contra h
    push Not at h
    have h2 : e ≠ ey0 := fun heq ↦ hxy (by rw [← hs, heq, hsy0])
    have h3 : e ≠ ey1 := fun heq ↦ hxy (by rw [← hs, heq, hsy1])
    exact (hctx_src e h.1 h.2 h2 h3).1 hs
  have hout_y : ∀ e : D.graph.E, D.graph.src e = y → e = ey0 ∨ e = ey1 := fun e hs ↦ by
    by_contra h
    push Not at h
    have h0 : e ≠ ex0 := fun heq ↦ hxy (by rw [← hsx0, ← heq, hs])
    have h1 : e ≠ ex1 := fun heq ↦ hxy (by rw [← hsx1, ← heq, hs])
    exact (hctx_src e h0 h1 h.1 h.2).2 hs
  have hno_walk_xy : ∀ p : DirGraph.Walk D.graph x y, False := fun p ↦ by
    cases p with
    | nil _ => exact hxy rfl
    | cons e hs ht q =>
      rcases hout_x e hs with rfl | rfl
      · have h0 := hD.acyclic (.cons ey0 hsy0 (hty0.trans (htx0.symm.trans ht)) q)
        cases h0
      · have h0 := hD.acyclic (.cons ey1 hsy1 (hty1.trans (htx1.symm.trans ht)) q)
        cases h0
  have hno_walk_yx : ∀ p : DirGraph.Walk D.graph y x, False := fun p ↦ by
    cases p with
    | nil _ => exact hxy rfl
    | cons e hs ht q =>
      rcases hout_y e hs with rfl | rfl
      · have h0 := hD.acyclic (.cons ex0 hsx0 (htx0.trans (hty0.symm.trans ht)) q)
        cases h0
      · have h0 := hD.acyclic (.cons ex1 hsx1 (htx1.trans (hty1.symm.trans ht)) q)
        cases h0
  have hwalk_xy : ∀ {w : D.graph.V}, w ≠ x → Nonempty (DirGraph.Walk D.graph x w) →
      Nonempty (DirGraph.Walk D.graph y w) := fun hwx ⟨p⟩ ↦ by
    cases p with
    | nil _ => exact (hwx rfl).elim
    | cons e hs ht q =>
      rcases hout_x e hs with rfl | rfl
      · exact ⟨.cons ey0 hsy0 (hty0.trans (htx0.symm.trans ht)) q⟩
      · exact ⟨.cons ey1 hsy1 (hty1.trans (htx1.symm.trans ht)) q⟩
  have hwalk_yx : ∀ {w : D.graph.V}, w ≠ y → Nonempty (DirGraph.Walk D.graph y w) →
      Nonempty (DirGraph.Walk D.graph x w) := fun hwy ⟨p⟩ ↦ by
    cases p with
    | nil _ => exact (hwy rfl).elim
    | cons e hs ht q =>
      rcases hout_y e hs with rfl | rfl
      · exact ⟨.cons ex0 hsx0 (htx0.trans (hty0.symm.trans ht)) q⟩
      · exact ⟨.cons ex1 hsx1 (htx1.trans (hty1.symm.trans ht)) q⟩
  have hex01 : ex0 ≠ ex1 := fun h ↦ by rw [h, hlx1] at hlx0; cases hlx0
  have hey01 : ey0 ≠ ey1 := fun h ↦ by rw [h, hly1] at hly0; cases hly0
  have hne_y_of_walk_x : ∀ w : (D.rootedSubgraph x).graph.V, w.1 ≠ y := fun w h ↦
    w.2.elim fun p ↦ hno_walk_xy (h ▸ p)
  have hne_x_of_walk_y : ∀ w : (D.rootedSubgraph y).graph.V, w.1 ≠ x := fun w h ↦
    w.2.elim fun p ↦ hno_walk_yx (h ▸ p)
  let toV : (D.rootedSubgraph x).graph.V → (D.rootedSubgraph y).graph.V := fun w ↦
    if h : w.1 = x then ⟨y, ⟨.nil y⟩⟩ else ⟨w.1, hwalk_xy h w.2⟩
  let invV : (D.rootedSubgraph y).graph.V → (D.rootedSubgraph x).graph.V := fun w ↦
    if h : w.1 = y then ⟨x, ⟨.nil x⟩⟩ else ⟨w.1, hwalk_yx h w.2⟩
  have htoV_x : ∀ w : (D.rootedSubgraph x).graph.V, w.1 = x → (toV w).1 = y := fun w h ↦ by
    simp only [toV, h, ↓reduceDIte]
  have htoV_ne : ∀ w : (D.rootedSubgraph x).graph.V, w.1 ≠ x → (toV w).1 = w.1 := fun w h ↦ by
    simp only [toV, h, ↓reduceDIte]
  have hinvV_y : ∀ w : (D.rootedSubgraph y).graph.V, w.1 = y → (invV w).1 = x := fun w h ↦ by
    simp only [invV, h, ↓reduceDIte]
  have hinvV_ne : ∀ w : (D.rootedSubgraph y).graph.V, w.1 ≠ y → (invV w).1 = w.1 := fun w h ↦ by
    simp only [invV, h, ↓reduceDIte]
  let eV : (D.rootedSubgraph x).graph.V ≃ (D.rootedSubgraph y).graph.V :=
    { toFun := toV
      invFun := invV
      left_inv := fun w ↦ by
        apply Subtype.ext
        by_cases hwx : w.1 = x
        · exact (hinvV_y (toV w) (htoV_x w hwx)).trans hwx.symm
        · have hne : (toV w).1 ≠ y := (htoV_ne w hwx).symm ▸ hne_y_of_walk_x w
          exact (hinvV_ne (toV w) hne).trans (htoV_ne w hwx)
      right_inv := fun w ↦ by
        apply Subtype.ext
        by_cases hwy : w.1 = y
        · exact (htoV_x (invV w) (hinvV_y w hwy)).trans hwy.symm
        · have hne : (invV w).1 ≠ x := (hinvV_ne w hwy).symm ▸ hne_x_of_walk_y w
          exact (htoV_ne (invV w) hne).trans (hinvV_ne w hwy) }
  let toE : (D.rootedSubgraph x).graph.E → (D.rootedSubgraph y).graph.E := fun e ↦
    if h0 : e.1 = ex0 then ⟨ey0, ⟨hsy0.symm ▸ .nil y⟩⟩
    else if h1 : e.1 = ex1 then ⟨ey1, ⟨hsy1.symm ▸ .nil y⟩⟩
    else ⟨e.1, hwalk_xy (fun hs ↦ (hout_x e.1 hs).elim h0 h1) e.2⟩
  let invE : (D.rootedSubgraph y).graph.E → (D.rootedSubgraph x).graph.E := fun e ↦
    if h0 : e.1 = ey0 then ⟨ex0, ⟨hsx0.symm ▸ .nil x⟩⟩
    else if h1 : e.1 = ey1 then ⟨ex1, ⟨hsx1.symm ▸ .nil x⟩⟩
    else ⟨e.1, hwalk_yx (fun hs ↦ (hout_y e.1 hs).elim h0 h1) e.2⟩
  have htoE_0 : ∀ e : (D.rootedSubgraph x).graph.E, e.1 = ex0 → (toE e).1 = ey0 := fun e h ↦ by
    simp only [toE, h, ↓reduceDIte]
  have htoE_1 : ∀ e : (D.rootedSubgraph x).graph.E, e.1 ≠ ex0 → e.1 = ex1 → (toE e).1 = ey1 :=
    fun e _ h1 ↦ by simp only [toE, h1, hex01.symm, ↓reduceDIte]
  have htoE_ne : ∀ e : (D.rootedSubgraph x).graph.E, e.1 ≠ ex0 → e.1 ≠ ex1 → (toE e).1 = e.1 :=
    fun e h0 h1 ↦ by simp only [toE, h0, h1, ↓reduceDIte]
  have hinvE_0 : ∀ e : (D.rootedSubgraph y).graph.E, e.1 = ey0 → (invE e).1 = ex0 := fun e h ↦ by
    simp only [invE, h, ↓reduceDIte]
  have hinvE_1 : ∀ e : (D.rootedSubgraph y).graph.E, e.1 ≠ ey0 → e.1 = ey1 → (invE e).1 = ex1 :=
    fun e _ h1 ↦ by simp only [invE, h1, hey01.symm, ↓reduceDIte]
  have hinvE_ne : ∀ e : (D.rootedSubgraph y).graph.E, e.1 ≠ ey0 → e.1 ≠ ey1 → (invE e).1 = e.1 :=
    fun e h0 h1 ↦ by simp only [invE, h0, h1, ↓reduceDIte]
  have hne_ey_of_walk_x : ∀ e : (D.rootedSubgraph x).graph.E, e.1 ≠ ey0 ∧ e.1 ≠ ey1 := fun e ↦
    ⟨fun h ↦ hne_y_of_walk_x ⟨D.graph.src e.1, e.2⟩ (by change D.graph.src e.1 = y; rw [h, hsy0]),
     fun h ↦ hne_y_of_walk_x ⟨D.graph.src e.1, e.2⟩ (by change D.graph.src e.1 = y; rw [h, hsy1])⟩
  have hne_ex_of_walk_y : ∀ e : (D.rootedSubgraph y).graph.E, e.1 ≠ ex0 ∧ e.1 ≠ ex1 := fun e ↦
    ⟨fun h ↦ hne_x_of_walk_y ⟨D.graph.src e.1, e.2⟩ (by change D.graph.src e.1 = x; rw [h, hsx0]),
     fun h ↦ hne_x_of_walk_y ⟨D.graph.src e.1, e.2⟩ (by change D.graph.src e.1 = x; rw [h, hsx1])⟩
  let eE : (D.rootedSubgraph x).graph.E ≃ (D.rootedSubgraph y).graph.E :=
    { toFun := toE
      invFun := invE
      left_inv := fun e ↦ by
        apply Subtype.ext
        by_cases h0 : e.1 = ex0
        · exact (hinvE_0 (toE e) (htoE_0 e h0)).trans h0.symm
        · by_cases h1 : e.1 = ex1
          · have ht := htoE_1 e h0 h1
            exact (hinvE_1 (toE e) (ht.symm ▸ hey01.symm) ht).trans h1.symm
          · have ht := htoE_ne e h0 h1
            obtain ⟨hy0, hy1⟩ := hne_ey_of_walk_x e
            exact (hinvE_ne (toE e) (ht.symm ▸ hy0) (ht.symm ▸ hy1)).trans ht
      right_inv := fun e ↦ by
        apply Subtype.ext
        by_cases h0 : e.1 = ey0
        · exact (htoE_0 (invE e) (hinvE_0 e h0)).trans h0.symm
        · by_cases h1 : e.1 = ey1
          · have hi := hinvE_1 e h0 h1
            exact (htoE_1 (invE e) (hi.symm ▸ hex01.symm) hi).trans h1.symm
          · have hi := hinvE_ne e h0 h1
            obtain ⟨hx0, hx1⟩ := hne_ex_of_walk_y e
            exact (htoE_ne (invE e) (hi.symm ▸ hx0) (hi.symm ▸ hx1)).trans hi }
  have hsrc : ∀ e, eV ((D.rootedSubgraph x).graph.src e) =
      (D.rootedSubgraph y).graph.src (eE e) := fun e ↦ by
    apply Subtype.ext
    change (toV ((D.rootedSubgraph x).graph.src e)).1 = D.graph.src (toE e).1
    by_cases h0 : e.1 = ex0
    · rw [htoE_0 e h0, hsy0]
      exact htoV_x _ (by change D.graph.src e.1 = x; rw [h0, hsx0])
    · by_cases h1 : e.1 = ex1
      · rw [htoE_1 e h0 h1, hsy1]
        exact htoV_x _ (by change D.graph.src e.1 = x; rw [h1, hsx1])
      · have hsx : D.graph.src e.1 ≠ x := fun hs ↦ (hout_x e.1 hs).elim h0 h1
        rw [htoE_ne e h0 h1]
        exact htoV_ne _ hsx
  have htgt : ∀ e, eV ((D.rootedSubgraph x).graph.tgt e) =
      (D.rootedSubgraph y).graph.tgt (eE e) := fun e ↦ by
    apply Subtype.ext
    change (toV ((D.rootedSubgraph x).graph.tgt e)).1 = D.graph.tgt (toE e).1
    have htx : D.graph.tgt e.1 ≠ x := fun ht ↦
      e.2.elim fun p ↦ by
        have hcyc := hD.acyclic (p.snoc e.1 rfl ht)
        rw [DirGraph.Walk.length_snoc] at hcyc
        omega
    rw [htoV_ne _ htx]
    change D.graph.tgt e.1 = D.graph.tgt (toE e).1
    by_cases h0 : e.1 = ex0
    · rw [htoE_0 e h0, h0, htx0, hty0]
    · by_cases h1 : e.1 = ex1
      · rw [htoE_1 e h0 h1, h1, htx1, hty1]
      · rw [htoE_ne e h0 h1]
  have hlabV : ∀ w, (D.rootedSubgraph x).labelV w = (D.rootedSubgraph y).labelV (eV w) := fun w ↦ by
    change D.labelV w.1 = D.labelV (toV w).1
    by_cases hwx : w.1 = x
    · rw [htoV_x w hwx, hwx, hlx, hly]
    · rw [htoV_ne w hwx]
  have hlabE : ∀ e, (D.rootedSubgraph x).labelE e = (D.rootedSubgraph y).labelE (eE e) := fun e ↦ by
    change D.labelE e.1 = D.labelE (toE e).1
    by_cases h0 : e.1 = ex0
    · rw [htoE_0 e h0, h0, hlx0, hly0]
    · by_cases h1 : e.1 = ex1
      · rw [htoE_1 e h0 h1, h1, hlx1, hly1]
      · rw [htoE_ne e h0 h1]
  refine (hasIsoSubgraph_iff D x y).mpr
    ⟨LabeledGraph.isoOfEquiv eV eE hsrc htgt hlabV hlabE, ?_⟩
  refine (LabeledGraph.isoOfEquiv_hom_toV eV eE hsrc htgt hlabV hlabE _).trans ?_
  exact Subtype.ext (htoV_x ⟨x, ⟨.nil x⟩⟩ rfl)

/-- If a BDD `D` is not reduced, then at least one `PBPO+` rule of Definition 16 applies to `D`. -/
theorem exists_bddRawStep_of_not_isReducedBDD [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) (hnot : ¬ IsReducedBDD D) : ∃ D', bddRawStep X D D' := by
  by_cases hvac : ∃ (v : D.graph.V) (e₀ e₁ : D.graph.E),
      D.graph.src e₀ = v ∧ D.labelE e₀ = .bool false ∧
      D.graph.src e₁ = v ∧ D.labelE e₁ = .bool true ∧
      D.graph.tgt e₀ = D.graph.tgt e₁
  · obtain ⟨v, e₀, e₁, hs0, hl0, hs1, hl1, ht⟩ := hvac
    obtain ⟨m, α, D', hstep⟩ :=
      elimVacuousRule_exists_step hD hs0 rfl hl0 hs1 ht.symm hl1
    exact ⟨D', (bddRawStep_cases_iff X).mpr (Or.inr (Or.inr ⟨m, α, hstep⟩))⟩
  · have hnovac : ∀ (v : D.graph.V) (e₀ e₁ : D.graph.E),
        D.graph.src e₀ = v → D.labelE e₀ = .bool false →
        D.graph.src e₁ = v → D.labelE e₁ = .bool true →
        D.graph.tgt e₀ ≠ D.graph.tgt e₁ := fun v e₀ e₁ hs0 hl0 hs1 hl1 ht ↦
      hvac ⟨v, e₀, e₁, hs0, hl0, hs1, hl1, ht⟩
    have hiso_ex : ∃ u v : D.graph.V, HasIsoSubgraph D u v ∧ u ≠ v := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hD, hall, hnovac⟩
    have hind : ∀ n : ℕ, ∀ u v : D.graph.V,
        IsBDD.depth D u = n → HasIsoSubgraph D u v → u ≠ v →
        ∃ D', bddRawStep X D D' := by
      intro n
      refine Nat.strongRecOn n fun n ih u v hn hiso huv ↦ ?_
      rcases (hasIsoSubgraph_iff D u v).mp hiso with ⟨e, hroot⟩
      have hlabV := ((LabeledGraph.isIso_iff e.hom).mp inferInstance).2.2.1
      have hlab_uv : D.labelV u = D.labelV v := by
        have h := hlabV ⟨u, ⟨.nil u⟩⟩
        rw [hroot] at h
        exact h
      by_cases hleaf_u : IsLeaf D u
      · obtain ⟨b, hlu⟩ := hD.leaf_label u hleaf_u
        have hlv : D.labelV v = .bool b := hlab_uv.symm.trans hlu
        have hleaf_v : IsLeaf D v := hD.isLeaf_of_labelV_bool hlv
        obtain ⟨m, α, hstep⟩ := leafRule_exists_step huv hlu hlv hleaf_u hleaf_v
        exact ⟨leafResult D u v huv, (bddRawStep_cases_iff X).mpr (Or.inl ⟨b, m, α, hstep⟩)⟩
      · have hu_int : IsInternal D u := not_isLeaf_iff_isInternal.mp hleaf_u
        obtain ⟨x₀, hlx⟩ := hD.internal_label u hu_int
        have hly : D.labelV v = .var x₀ := hlab_uv.symm.trans hlx
        have hv_int : IsInternal D v := hD.isInternal_of_labelV_var hly
        obtain ⟨eu0, ⟨hsu0, hlu0⟩, _⟩ := hD.internal_out u hu_int false
        obtain ⟨eu1, ⟨hsu1, hlu1⟩, _⟩ := hD.internal_out u hu_int true
        obtain ⟨ev0, ⟨hsv0, hlv0⟩, _⟩ := hD.internal_out v hv_int false
        obtain ⟨ev1, ⟨hsv1, hlv1⟩, _⟩ := hD.internal_out v hv_int true
        by_cases h0 : D.graph.tgt eu0 = D.graph.tgt ev0
        · by_cases h1 : D.graph.tgt eu1 = D.graph.tgt ev1
          · have hzu : D.graph.tgt eu0 ≠ D.graph.tgt eu1 :=
              hnovac u eu0 eu1 hsu0 hlu0 hsu1 hlu1
            obtain ⟨m, α, D', hstep⟩ := mergeIsoRule_exists_step hD huv hzu hlx hly
              hsu0 rfl hlu0 hsu1 rfl hlu1 hsv0 h0.symm hlv0 hsv1 h1.symm hlv1
            exact ⟨D', (bddRawStep_cases_iff X).mpr (Or.inr (Or.inl ⟨x₀, m, α, hstep⟩))⟩
          · exact ih (IsBDD.depth D (D.graph.tgt eu1))
              (hn ▸ hD.depth_lt_of_edge eu1 hsu1 rfl)
              (D.graph.tgt eu1) (D.graph.tgt ev1) rfl
              (hD.hasIsoSubgraph_child hiso hsu1 hlu1 hsv1 hlv1) h1
        · exact ih (IsBDD.depth D (D.graph.tgt eu0))
            (hn ▸ hD.depth_lt_of_edge eu0 hsu0 rfl)
            (D.graph.tgt eu0) (D.graph.tgt ev0) rfl
            (hD.hasIsoSubgraph_child hiso hsu0 hlu0 hsv0 hlv0) h0
    obtain ⟨u, v, hiso, huv⟩ := hiso_ex
    exact hind (IsBDD.depth D u) u v rfl hiso huv

/-- No `PBPO+` rule of Definition 16 applies to a reduced BDD. -/
theorem normal_of_isReducedBDD {D : LabeledGraph.{u, u} (BDDLabel X)} (hred : IsReducedBDD D) :
    Relation.Normal (bddRawStep X) D := by
  rw [Relation.normal_iff]
  intro D' hstep
  rcases (bddRawStep_cases_iff X).mp hstep with ⟨b, m, α, h⟩ | ⟨x₀, m, α, h⟩ | ⟨m, α, h⟩
  · obtain ⟨huv, hlu, hlv, hleaf_u, hleaf_v, _⟩ := leafRule_step_iso h
    exact huv (hred.no_iso_subgraphs _ _ (hasIsoSubgraph_of_leaves hlu hlv hleaf_u hleaf_v))
  · obtain ⟨hxy, _, _, _, _, _, hlx, hly, hsx0, htx0, hlx0, hsx1, htx1, hlx1,
        hsy0, hty0, hly0, hsy1, hty1, hly1, hctx_src, _⟩ := mergeIsoRule_step_iso h
    exact hxy (hred.no_iso_subgraphs _ _
      (hasIsoSubgraph_of_mergeIso hred.isBDD hxy hlx hly hsx0 htx0 hlx0 hsx1 htx1 hlx1
        hsy0 hty0 hly0 hsy1 hty1 hly1 hctx_src))
  · obtain ⟨_, hs0, ht0, hl0, hs1, ht1, hl1, _, _⟩ := elimVacuousRule_step_iso h
    exact hred.no_vacuous _ _ _ hs0 hl0 hs1 hl1 (ht0.trans ht1.symm)

/-- A BDD is a normal form for the `PBPO+` reduction rules of Definition 16 if and only if it is
reduced. -/
theorem lemma_5_1_normal_iff_isReducedBDD [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) : Relation.Normal (bddRawStep X) D ↔ IsReducedBDD D := by
  constructor
  · intro hnorm
    by_contra hnot
    obtain ⟨D', hstep⟩ := exists_bddRawStep_of_not_isReducedBDD hD hnot
    exact (Relation.normal_iff _ _).mp hnorm D' hstep
  · exact normal_of_isReducedBDD

end NormalFormsAndReduction

section Lemma51

/-- The `PBPO+` BDD reduction relation restricted to the subtype of BDDs. -/
def bddStep (X : Type u) :
    { D : LabeledGraph.{u, u} (BDDLabel X) // IsBDD D } →
    { D : LabeledGraph.{u, u} (BDDLabel X) // IsBDD D } → Prop :=
  fun D D' ↦ bddRawStep X D.1 D'.1

/-- The `PBPO+` BDD reduction rules terminate on all finite labeled graphs. -/
theorem bddRawStep_terminating_on_finite (X : Type u) :
    Relation.Terminating
      (fun (D D' : { G : LabeledGraph.{u, u} (BDDLabel X) // Finite G.graph.V }) ↦
        bddRawStep X D.1 D'.1) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun D ↦ Nat.card D.1.graph.V)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro D' D hstep
  have hdec := (bddRawStep_card_succ D.2 hstep).2
  change Nat.card D'.1.graph.V < Nat.card D.1.graph.V
  omega

/-- Lemma 5.1 (termination): the `PBPO+` BDD reduction relation terminates on all BDDs. -/
theorem lemma_5_1_termination (X : Type u) [Finite X] :
    Relation.Terminating (bddStep X) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun D ↦ Nat.card D.1.graph.V)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro D' D hstep
  have hdec := (bddRawStep_card_succ D.2.finite_vertices hstep).2
  change Nat.card D'.1.graph.V < Nat.card D.1.graph.V
  omega

/-- Every BDD is strongly normalizing (`Relation.SN`) under the unrestricted `bddRawStep X`. -/
theorem lemma_5_1_sn [Finite X] {D : LabeledGraph.{u, u} (BDDLabel X)} (hD : IsBDD D) :
    Relation.SN (bddRawStep X) D := by
  have hsn : Relation.SN (bddStep X) ⟨D, hD⟩ := (lemma_5_1_termination X).apply ⟨D, hD⟩
  have haux : ∀ x : { G : LabeledGraph.{u, u} (BDDLabel X) // IsBDD G },
      Relation.SN (bddStep X) x → Relation.SN (bddRawStep X) x.1 := by
    intro x hx
    induction hx with
    | intro a _ ih =>
      refine Relation.SN.intro fun y hy ↦ ?_
      exact ih ⟨y, bddRawStep_preserves_isBDD a.2 hy⟩ hy
  exact haux ⟨D, hD⟩ hsn

/-- Lemma 5.1: exhaustive application of the `PBPO+` rules of Definition 16 terminates on every
BDD (`Relation.Terminating (bddStep X)`), every BDD normalizes to a reduced BDD, and every
maximal reduction from a BDD ends in a reduced BDD. -/
theorem lemma_5_1 (X : Type u) [Finite X] :
    Relation.Terminating (bddStep X) ∧
    (∀ D : LabeledGraph.{u, u} (BDDLabel X), IsBDD D →
      ∃ D' : LabeledGraph.{u, u} (BDDLabel X),
        Relation.ReflTransGen (bddRawStep X) D D' ∧
        Relation.Normal (bddRawStep X) D' ∧
        IsReducedBDD D') ∧
    (∀ D D' : LabeledGraph.{u, u} (BDDLabel X), IsBDD D →
      Relation.ReflTransGen (bddRawStep X) D D' →
      Relation.Normal (bddRawStep X) D' →
      IsReducedBDD D') := by
  refine ⟨lemma_5_1_termination X, ?_, ?_⟩
  · intro D hD
    obtain ⟨D', hsteps, hnorm⟩ := (lemma_5_1_sn hD).normalizable
    have hD' : IsBDD D' := bddRawStep_reflTransGen_preserves_isBDD hD hsteps
    exact ⟨D', hsteps, hnorm, (lemma_5_1_normal_iff_isReducedBDD hD').mp hnorm⟩
  · intro D D' hD hsteps hnorm
    exact (lemma_5_1_normal_iff_isReducedBDD
      (bddRawStep_reflTransGen_preserves_isBDD hD hsteps)).mp hnorm

end Lemma51

end Papers.arxiv_2301_12912
