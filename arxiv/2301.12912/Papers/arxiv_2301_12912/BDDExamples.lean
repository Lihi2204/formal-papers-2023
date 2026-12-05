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

public import Papers.arxiv_2301_12912.BDDReduction
import Mathlib.Tactic.FinCases

/-!
# Worked BDD Reduction Examples and Witnesses (Section 5, Example 9)

This module formalizes the concrete binary decision diagram (BDD) reduction examples from Section 5
of Overbeek and Endrullis, *"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`), serving as
unconditional, non-degenerate joint witnesses for Definition 15, Definition 16, and Lemma 5.1.

## Main definitions

* `bddAndTree`, `bddAndStep1`, `bddAndStep2`, `bddAndReduced`: the 7-vertex truth-table BDD and
  4-vertex reduced BDD for `f(p, q) = p ∧ q` (Section 5 opening example).
* `ex9D0`, `ex9D1`, `ex9D2`, `ex9D3`, `ex9Reduced`: the 7-vertex BDD for `f(p, q) = q` with two
  isomorphic `q`-subtrees and its bottom-up reduction sequence (Example 9).

## Main results

* `bddAndTree_isBDD`, `bddAndReduced_isReducedBDD`, `section_5_and_bdd_reduction`: explicit
  three-step `PBPO+` reduction (`LEAF_false`, `elim-vacuous`, `LEAF_false`) of `bddAndTree` to the
  verified reduced normal form `bddAndReduced`.
* `ex9D0_isBDD`, `ex9Reduced_isReducedBDD`, `example_9_bdd_reduction`: explicit four-step
  bottom-up `PBPO+` reduction exercising all three Definition 16 rule schemas (`LEAF_false`,
  `LEAF_true`, `MERGE-ISO_q`, and `elim-vacuous`) to `ex9Reduced`.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

section BDDExamples

private theorem pbpoStep_of_iso_rhs {C : Type*} [Category C] {ρ : PBPORule C}
    {G_L G_R G_R' : C} {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'}
    (h : PBPOStep ρ m α G_R) (e : G_R ≅ G_R') : PBPOStep ρ m α G_R' := by
  rcases (pbpoStep_iff ρ m α G_R).mp h with ⟨hsm, G_K, gL, u', u, gR, w, hpb, hu, hpo⟩
  refine (pbpoStep_iff ρ m α G_R').mpr
    ⟨hsm, G_K, gL, u', u, gR ≫ e.hom, w ≫ e.hom, hpb, hu, ?_⟩
  exact hpo.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simp) (by simp)

private theorem bddRawStep_of_iso_rhs {X : Type} {D D' D'' : LabeledGraph.{0, 0} (BDDLabel X)}
    (h : bddRawStep X D D') (e : D' ≅ D'') : bddRawStep X D D'' := by
  rcases (bddRawStep_cases_iff X).mp h with ⟨b, m, α, hs⟩ | ⟨x₀, m, α, hs⟩ | ⟨m, α, hs⟩
  · exact (bddRawStep_cases_iff X).mpr (Or.inl ⟨b, m, α, pbpoStep_of_iso_rhs hs e⟩)
  · exact (bddRawStep_cases_iff X).mpr (Or.inr (Or.inl ⟨x₀, m, α, pbpoStep_of_iso_rhs hs e⟩))
  · exact (bddRawStep_cases_iff X).mpr (Or.inr (Or.inr ⟨m, α, pbpoStep_of_iso_rhs hs e⟩))

private theorem mergeVertex_val_eq_ite {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (w : α) : (mergeVertex u v huv w).1 = if w = v then u else w := by
  by_cases h : w = v
  · rw [h, mergeVertex_eq]; simp
  · rw [mergeVertex_ne huv h]; simp [h]

/-- Helper: verify `nodup_vars` for any `BDDLabel (Fin 2)` graph whose edges respect variable
order `0 < 1 < leaves`. -/
private theorem nodup_vars_of_var_order {D : LabeledGraph.{0, 0} (BDDLabel (Fin 2))}
    (hvar0 : ∀ e : D.graph.E, D.labelV (D.graph.src e) = .var 0 →
      D.labelV (D.graph.tgt e) ≠ .var 0)
    (hvar1 : ∀ e : D.graph.E, D.labelV (D.graph.src e) = .var 1 →
      ∀ x : Fin 2, D.labelV (D.graph.tgt e) ≠ .var x)
    (hleaf : ∀ e : D.graph.E, ∀ b : Bool, D.labelV (D.graph.src e) ≠ .bool b)
    (hsupp : ∀ v : D.graph.V,
      (∃ x : Fin 2, D.labelV v = .var x) ∨ (∃ b : Bool, D.labelV v = .bool b)) :
    ∀ {a b : D.graph.V} (p : DirGraph.Walk D.graph a b), (walkVarLabels D p).Nodup := by
  have hwalk_of_var1 : ∀ {a b : D.graph.V} (p : DirGraph.Walk D.graph a b),
      D.labelV a = .var 1 → walkVarLabels D p = [1] := by
    intro a b p ha
    cases p with
    | nil _ => rw [walkVarLabels_nil, ha]; rfl
    | cons e hs ht q =>
      rw [← hs] at ha
      cases q with
      | nil _ =>
        rw [walkVarLabels_cons, walkVarLabels_nil, ← hs, ha]
        rcases hsupp (D.graph.tgt e) with ⟨x, hx⟩ | ⟨b, hb⟩
        · exact (hvar1 e ha x hx).elim
        · rw [← ht, hb]; rfl
      | cons e' hs' _ _ =>
        rcases hsupp (D.graph.tgt e) with ⟨x, hx⟩ | ⟨b, hb⟩
        · exact (hvar1 e ha x hx).elim
        · rw [ht, ← hs'] at hb
          exact (hleaf e' b hb).elim
  have hwalk_of_bool : ∀ {a b : D.graph.V} (p : DirGraph.Walk D.graph a b),
      ∀ c : Bool, D.labelV a = .bool c → walkVarLabels D p = [] := by
    intro a b p c ha
    cases p with
    | nil _ => rw [walkVarLabels_nil, ha]; rfl
    | cons e hs _ _ =>
      rw [← hs] at ha
      exact (hleaf e c ha).elim
  intro a b p
  rcases hsupp a with ⟨x, hx⟩ | ⟨c, hc⟩
  · fin_cases x
    · have hx0 : D.labelV a = .var 0 := hx
      cases p with
      | nil _ => rw [walkVarLabels_nil, hx0]; exact List.nodup_singleton 0
      | cons e hs ht q =>
        rw [walkVarLabels_cons, hx0]
        change (0 :: walkVarLabels D q).Nodup
        rw [← hs] at hx0
        rcases hsupp (D.graph.tgt e) with ⟨y, hy⟩ | ⟨c, hc⟩
        · fin_cases y
          · exact (hvar0 e hx0 hy).elim
          · have hy1 : D.labelV (D.graph.tgt e) = .var 1 := hy
            rw [ht] at hy1
            rw [hwalk_of_var1 q hy1]
            decide
        · rw [ht] at hc
          rw [hwalk_of_bool q c hc]
          exact List.nodup_singleton 0
    · rw [hwalk_of_var1 p hx]
      exact List.nodup_singleton 1
  · rw [hwalk_of_bool p c hc]
    exact List.nodup_nil

/-- Factored constructor for `IsBDD` on finite 2-variable BDDs specified by a parent-edge map,
an edge-bit map, and a per-vertex specification (leaf bit vs. internal variable and `0`/`1`
outgoing edges). -/
private theorem isBDD_of_fin2_spec
    (D : LabeledGraph.{0, 0} (BDDLabel (Fin 2)))
    [DecidableEq D.graph.V] [DecidableEq D.graph.E]
    (r : D.graph.V)
    (parent : D.graph.V → D.graph.E)
    (edgeBit : D.graph.E → Bool)
    (vertSpec : D.graph.V → Bool ⊕ (Fin 2 × D.graph.E × D.graph.E))
    (hlabelE : ∀ e, D.labelE e = .bool (edgeBit e))
    (hlabelV : ∀ w, D.labelV w = match vertSpec w with
      | .inl b => .bool b
      | .inr (x, _, _) => .var x)
    (hroot : ∀ e, D.graph.tgt e ≠ r)
    (huniq : ∀ w, w ≠ r → D.graph.tgt (parent w) = w)
    (hvert_int : ∀ w, (match vertSpec w with
      | .inl _ => true
      | .inr (_, e0, e1) => decide (D.graph.src e0 = w ∧ edgeBit e0 = false ∧
          D.graph.src e1 = w ∧ edgeBit e1 = true)) = true)
    (hvert_uniq : ∀ w e, D.graph.src e = w → (match vertSpec w with
      | .inl _ => false
      | .inr (_, e0, e1) => decide (e = if edgeBit e then e1 else e0)) = true)
    (hord : ∀ e, (match vertSpec (D.graph.src e), vertSpec (D.graph.tgt e) with
      | .inr (x, _, _), .inr (y, _, _) => decide (x < y)
      | _, _ => true) = true) :
    IsBDD D := by
  have hvert' : ∀ w : D.graph.V,
      ((∀ e : D.graph.E, D.graph.src e ≠ w) ∧ ∃ b : Bool, D.labelV w = .bool b) ∨
      ((∃ x : Fin 2, D.labelV w = .var x) ∧
        ∀ bit : Bool, ∃! e : D.graph.E, D.graph.src e = w ∧ D.labelE e = .bool bit) := by
    intro w
    cases hspec : vertSpec w with
    | inl b =>
      refine Or.inl ⟨fun e hs ↦ ?_, b, by simpa [hspec] using hlabelV w⟩
      have h := hvert_uniq w e hs
      rw [hspec] at h
      exact Bool.false_ne_true h
    | inr t =>
      rcases t with ⟨x, e0, e1⟩
      have hv := hvert_int w
      rw [hspec] at hv
      rcases of_decide_eq_true hv with ⟨hs0, hb0, hs1, hb1⟩
      refine Or.inr ⟨⟨x, by simpa [hspec] using hlabelV w⟩, fun bit ↦ ?_⟩
      cases bit with
      | false =>
        refine ⟨e0, ⟨hs0, by rw [hlabelE, hb0]⟩, fun e' ⟨hs', hl'⟩ ↦ ?_⟩
        have hbe' : edgeBit e' = false := by rw [hlabelE] at hl'; injection hl'
        have hu := hvert_uniq w e' hs'
        rw [hspec] at hu
        simpa [hbe'] using of_decide_eq_true hu
      | true =>
        refine ⟨e1, ⟨hs1, by rw [hlabelE, hb1]⟩, fun e' ⟨hs', hl'⟩ ↦ ?_⟩
        have hbe' : edgeBit e' = true := by rw [hlabelE] at hl'; injection hl'
        have hu := hvert_uniq w e' hs'
        rw [hspec] at hu
        simpa [hbe'] using of_decide_eq_true hu
  have hvar0 : ∀ e : D.graph.E, D.labelV (D.graph.src e) = .var 0 →
      D.labelV (D.graph.tgt e) ≠ .var 0 := by
    intro e hs ht
    have ho := hord e
    rw [hlabelV] at hs ht
    cases h1 : vertSpec (D.graph.src e) with
    | inl _ => rw [h1] at hs; cases hs
    | inr t1 =>
      rcases t1 with ⟨x, _, _⟩
      cases h2 : vertSpec (D.graph.tgt e) with
      | inl _ => rw [h2] at ht; cases ht
      | inr t2 =>
        rcases t2 with ⟨y, _, _⟩
        rw [h1] at hs; rw [h2] at ht; rw [h1, h2] at ho
        injection hs with hs; injection ht with ht
        have hlt : x < y := of_decide_eq_true ho
        rw [hs, ht] at hlt
        exact lt_irrefl _ hlt
  have hvar1 : ∀ e : D.graph.E, D.labelV (D.graph.src e) = .var 1 →
      ∀ x : Fin 2, D.labelV (D.graph.tgt e) ≠ .var x := by
    intro e hs x ht
    have ho := hord e
    rw [hlabelV] at hs ht
    cases h1 : vertSpec (D.graph.src e) with
    | inl _ => rw [h1] at hs; cases hs
    | inr t1 =>
      rcases t1 with ⟨a, _, _⟩
      cases h2 : vertSpec (D.graph.tgt e) with
      | inl _ => rw [h2] at ht; cases ht
      | inr t2 =>
        rcases t2 with ⟨b, _, _⟩
        rw [h1] at hs; rw [h2] at ht; rw [h1, h2] at ho
        injection hs with hs
        have hlt : a < b := of_decide_eq_true ho
        rw [hs] at hlt
        exact absurd hlt (by omega)
  refine ⟨⟨r, (isRoot_iff D r).mpr hroot, fun w hw ↦ by
      by_contra hne
      exact (isRoot_iff D w).mp hw (parent w) (huniq w hne)⟩,
    fun w hw ↦ by
      rcases hvert' w with ⟨_, hb⟩ | ⟨_, hout⟩
      · exact hb
      · obtain ⟨e, ⟨hs, _⟩, _⟩ := hout false
        exact ((isLeaf_iff D w).mp hw e hs).elim,
    fun e ↦ ⟨edgeBit e, hlabelE e⟩,
    fun w hw ↦ by
      rcases hvert' w with ⟨hno, _⟩ | ⟨hx, _⟩
      · obtain ⟨e, he⟩ := (isInternal_iff D w).mp hw
        exact (hno e he).elim
      · exact hx,
    fun w hw bit ↦ by
      rcases hvert' w with ⟨hno, _⟩ | ⟨_, hout⟩
      · obtain ⟨e, he⟩ := (isInternal_iff D w).mp hw
        exact (hno e he).elim
      · exact hout bit,
    nodup_vars_of_var_order hvar0 hvar1
      (fun e b h ↦ by
        rcases hvert' (D.graph.src e) with ⟨hno, _⟩ | ⟨⟨x, hx⟩, _⟩
        · exact hno e rfl
        · rw [hx] at h; cases h)
      (fun v ↦ by
        rcases hvert' v with ⟨_, hb⟩ | ⟨hx, _⟩
        · exact Or.inr hb
        · exact Or.inl hx)⟩

/-- Factored constructor for `IsReducedBDD` and `Relation.Normal` on finite 2-variable BDDs whose
vertices carry pairwise distinct labels and non-vacuous internal branches. -/
private theorem isReducedBDD_of_fin2_spec
    (D : LabeledGraph.{0, 0} (BDDLabel (Fin 2)))
    [DecidableEq D.graph.V] [DecidableEq D.graph.E]
    (r : D.graph.V)
    (parent : D.graph.V → D.graph.E)
    (edgeBit : D.graph.E → Bool)
    (vertSpec : D.graph.V → Bool ⊕ (Fin 2 × D.graph.E × D.graph.E))
    (hlabelE : ∀ e, D.labelE e = .bool (edgeBit e))
    (hlabelV : ∀ w, D.labelV w = match vertSpec w with
      | .inl b => .bool b
      | .inr (x, _, _) => .var x)
    (hroot : ∀ e, D.graph.tgt e ≠ r)
    (huniq : ∀ w, w ≠ r → D.graph.tgt (parent w) = w)
    (hvert_int : ∀ w, (match vertSpec w with
      | .inl _ => true
      | .inr (_, e0, e1) => decide (D.graph.src e0 = w ∧ edgeBit e0 = false ∧
          D.graph.src e1 = w ∧ edgeBit e1 = true)) = true)
    (hvert_uniq : ∀ w e, D.graph.src e = w → (match vertSpec w with
      | .inl _ => false
      | .inr (_, e0, e1) => decide (e = if edgeBit e then e1 else e0)) = true)
    (hord : ∀ e, (match vertSpec (D.graph.src e), vertSpec (D.graph.tgt e) with
      | .inr (x, _, _), .inr (y, _, _) => decide (x < y)
      | _, _ => true) = true)
    (hinj : ∀ u v, (match vertSpec u, vertSpec v with
      | .inl a, .inl b => a == b
      | .inr (x, _, _), .inr (y, _, _) => x == y
      | _, _ => false) = true → u = v)
    (hnonvac : ∀ w, (match vertSpec w with
      | .inl _ => true
      | .inr (_, e0, e1) => decide (D.graph.tgt e0 ≠ D.graph.tgt e1)) = true) :
    IsReducedBDD D ∧ Relation.Normal (bddRawStep (Fin 2)) D := by
  have hBDD : IsBDD D := isBDD_of_fin2_spec D r parent edgeBit vertSpec hlabelE hlabelV hroot
    huniq hvert_int hvert_uniq hord
  have hred : IsReducedBDD D := by
    refine ⟨hBDD, fun u v hiso ↦ ?_, fun x e₀ e₁ hs0 hl0 hs1 hl1 ↦ ?_⟩
    · obtain ⟨e, hroot⟩ := (hasIsoSubgraph_iff D u v).mp hiso
      have hlab := ((LabeledGraph.isIso_iff e.hom).mp inferInstance).2.2.1 ⟨u, ⟨.nil u⟩⟩
      rw [hroot] at hlab
      change D.labelV u = D.labelV v at hlab
      rw [hlabelV u, hlabelV v] at hlab
      apply hinj u v
      cases hu : vertSpec u with
      | inl a =>
        cases hv : vertSpec v with
        | inl b => rw [hu, hv] at hlab; injection hlab with hlab; simp [hlab]
        | inr t => rcases t with ⟨_, _, _⟩; rw [hu, hv] at hlab; cases hlab
      | inr t1 =>
        rcases t1 with ⟨a, _, _⟩
        cases hv : vertSpec v with
        | inl b => rw [hu, hv] at hlab; cases hlab
        | inr t2 =>
          rcases t2 with ⟨b, _, _⟩
          rw [hu, hv] at hlab
          injection hlab with hlab
          simp [hlab]
    · cases hspec : vertSpec x with
      | inl b =>
        have h := hvert_uniq x e₀ hs0
        rw [hspec] at h
        exact (Bool.false_ne_true h).elim
      | inr t =>
        rcases t with ⟨_, f0, f1⟩
        have hb0 : edgeBit e₀ = false := by rw [hlabelE] at hl0; injection hl0
        have hb1 : edgeBit e₁ = true := by rw [hlabelE] at hl1; injection hl1
        have hu0 := hvert_uniq x e₀ hs0
        have hu1 := hvert_uniq x e₁ hs1
        rw [hspec] at hu0 hu1
        have he0 : e₀ = f0 := by simpa [hb0] using of_decide_eq_true hu0
        have he1 : e₁ = f1 := by simpa [hb1] using of_decide_eq_true hu1
        rw [he0, he1]
        have hn := hnonvac x
        rw [hspec] at hn
        exact of_decide_eq_true hn
  exact ⟨hred, normal_of_isReducedBDD hred⟩

/-- Section 5 opening example: the 7-vertex decision-tree BDD for `f(p, q) = p ∧ q`, with
variables `0 = p` and `1 = q`. -/
abbrev bddAndTree : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 7
      E := Fin 6
      src e := match e.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
      tgt e := match e.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 6 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 | 2 => .var 1 | 3 | 4 | 5 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Intermediate 6-vertex graph after merging the two `0`-leaves `3` and `4` of `bddAndTree`. -/
abbrev bddAndStep1 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 6
      E := Fin 6
      src e := match e.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
      tgt e := match e.val with | 0 => 1 | 1 => 2 | 2 | 3 => 3 | 4 => 4 | _ => 5 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 | 2 => .var 1 | 3 | 4 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Intermediate 5-vertex graph after eliminating the vacuous `q`-node `1` from `bddAndStep1`. -/
abbrev bddAndStep2 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 5
      E := Fin 4
      src e := match e.val with | 0 | 1 => 0 | _ => 1
      tgt e := match e.val with | 0 => 2 | 1 => 1 | 2 => 3 | _ => 4 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 => .var 1 | 2 | 3 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Section 5 opening example: the 4-vertex reduced BDD for `f(p, q) = p ∧ q`. -/
abbrev bddAndReduced : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 4
      E := Fin 4
      src e := match e.val with | 0 | 1 => 0 | _ => 1
      tgt e := match e.val with | 0 | 2 => 2 | 1 => 1 | _ => 3 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 => .var 1 | 2 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- `bddAndTree` satisfies Definition 15 (`IsBDD`). -/
theorem bddAndTree_isBDD : IsBDD bddAndTree :=
  isBDD_of_fin2_spec bddAndTree 0 (fun w ↦ ⟨w.val - 1, by omega⟩) (fun e ↦ e.val % 2 != 0)
    (fun w ↦ match w.val with
      | 0 => .inr (0, 0, 1) | 1 => .inr (1, 2, 3) | 2 => .inr (1, 4, 5)
      | 3 | 4 | 5 => .inl false | _ => .inl true)
    (fun e ↦ by fin_cases e <;> rfl) (fun w ↦ by fin_cases w <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `bddAndReduced` is a reduced BDD (Definition 15) and a normal form under Definition 16. -/
theorem bddAndReduced_isReducedBDD :
    IsReducedBDD bddAndReduced ∧ Relation.Normal (bddRawStep (Fin 2)) bddAndReduced :=
  isReducedBDD_of_fin2_spec bddAndReduced 0
    (fun w ↦ match w.val with | 1 => 1 | 2 => 0 | _ => 3) (fun e ↦ e.val % 2 != 0)
    (fun w ↦ match w.val with
      | 0 => .inr (0, 0, 1) | 1 => .inr (1, 2, 3) | 2 => .inl false | _ => .inl true)
    (fun e ↦ by fin_cases e <;> rfl) (fun w ↦ by fin_cases w <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Section 5 opening example & Joint Non-Vacuity Witness for Lemma 5.1: `bddAndTree` is a
non-reduced BDD that reduces in three `PBPO+` steps (`LEAF_false`, `elim-vacuous`, `LEAF_false`) to
the reduced BDD `bddAndReduced`. -/
theorem section_5_and_bdd_reduction :
    IsBDD bddAndTree ∧
    ¬ IsReducedBDD bddAndTree ∧
    Relation.ReflTransGen (bddRawStep (Fin 2)) bddAndTree bddAndReduced ∧
    Relation.Normal (bddRawStep (Fin 2)) bddAndReduced ∧
    IsReducedBDD bddAndReduced := by
  have hstep1 : bddRawStep (Fin 2) bddAndTree bddAndStep1 := by
    have hl3 : IsLeaf bddAndTree 3 :=
      (isLeaf_iff bddAndTree 3).mpr (fun e h ↦ by fin_cases e <;> simp_all)
    have hl4 : IsLeaf bddAndTree 4 :=
      (isLeaf_iff bddAndTree 4).mpr (fun e h ↦ by fin_cases e <;> simp_all)
    obtain ⟨m, α, hs⟩ := leafRule_exists_step (b := false) (by decide : (3 : Fin 7) ≠ 4)
      rfl rfl hl3 hl4
    let e1V : (leafResult bddAndTree 3 4 (by decide)).graph.V ≃ bddAndStep1.graph.V :=
      { toFun := fun v ↦ match v.1.val with
          | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 5 => 4 | _ => 5
        invFun := fun v ↦ match v.val with
          | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
          | 3 => ⟨3, by decide⟩ | 4 => ⟨5, by decide⟩ | _ => ⟨6, by decide⟩
        left_inv := fun ⟨(v : Fin 7), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
        right_inv := fun v ↦ by fin_cases v <;> rfl }
    have hsrc1 : ∀ e : Fin 6,
        e1V ((leafResult bddAndTree 3 4 (by decide)).graph.src e) = bddAndStep1.graph.src e :=
      fun e ↦ by
        change (match (mergeVertex (3 : Fin 7) 4 (by decide) (bddAndTree.graph.src e)).1.val with
          | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 5 => 4 | _ => 5) = bddAndStep1.graph.src e
        rw [mergeVertex_val_eq_ite]
        fin_cases e <;> rfl
    have htgt1 : ∀ e : Fin 6,
        e1V ((leafResult bddAndTree 3 4 (by decide)).graph.tgt e) = bddAndStep1.graph.tgt e :=
      fun e ↦ by
        change (match (mergeVertex (3 : Fin 7) 4 (by decide) (bddAndTree.graph.tgt e)).1.val with
          | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 5 => 4 | _ => 5) = bddAndStep1.graph.tgt e
        rw [mergeVertex_val_eq_ite]
        fin_cases e <;> rfl
    let e1 : leafResult bddAndTree 3 4 (by decide) ≅ bddAndStep1 :=
      LabeledGraph.isoOfEquiv e1V (Equiv.refl _) hsrc1 htgt1
        (fun ⟨(v : Fin 7), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl)
        (fun (e : Fin 6) ↦ by fin_cases e <;> rfl)
    exact bddRawStep_of_iso_rhs ((bddRawStep_cases_iff (Fin 2)).mpr (Or.inl ⟨false, m, α, hs⟩)) e1
  have hBDD1 : IsBDD bddAndStep1 := bddRawStep_preserves_isBDD bddAndTree_isBDD hstep1
  have hstep2 : bddRawStep (Fin 2) bddAndStep1 bddAndStep2 := by
    obtain ⟨m, α, D₂, hs⟩ := elimVacuousRule_exists_step hBDD1 (x := (1 : Fin 6)) (y := (3 : Fin 6))
      (e0 := (2 : Fin 6)) (e1 := (3 : Fin 6)) rfl rfl rfl rfl rfl rfl
    obtain ⟨hyx, hs0, ht0, hl0, hs1, ht1, hl1, _, ⟨eD2⟩⟩ := elimVacuousRule_step_iso hs
    have hme0 : m.toHom.toE (ULift.up 0) = 2 := by
      have ht : bddAndStep1.graph.tgt (m.toHom.toE (ULift.up 0)) =
          bddAndStep1.graph.tgt (m.toHom.toE (ULift.up 1)) := ht0.trans ht1.symm
      have hs' : bddAndStep1.graph.src (m.toHom.toE (ULift.up 0)) =
          bddAndStep1.graph.src (m.toHom.toE (ULift.up 1)) := hs0.trans hs1.symm
      generalize m.toHom.toE (ULift.up 0) = e0 at ht hs' hl0
      generalize m.toHom.toE (ULift.up 1) = e1 at ht hs' hl1
      fin_cases e0 <;> fin_cases e1 <;>
        first | rfl | (cases hl0; done) | (cases hl1; done) |
          exact absurd hs' (by decide) | exact absurd ht (by decide)
    have hme1 : m.toHom.toE (ULift.up 1) = 3 := by
      have ht : bddAndStep1.graph.tgt (m.toHom.toE (ULift.up 0)) =
          bddAndStep1.graph.tgt (m.toHom.toE (ULift.up 1)) := ht0.trans ht1.symm
      have hs' : bddAndStep1.graph.src (m.toHom.toE (ULift.up 0)) =
          bddAndStep1.graph.src (m.toHom.toE (ULift.up 1)) := hs0.trans hs1.symm
      rw [hme0] at ht hs'
      generalize m.toHom.toE (ULift.up 1) = e1 at ht hs' hl1
      fin_cases e1 <;>
        first | rfl | (cases hl1; done) | exact absurd hs' (by decide)
    have hmx : m.toHom.toV (ULift.up 0) = 1 := by rw [hme0] at hs0; exact hs0.symm
    have hmy : m.toHom.toV (ULift.up 1) = 3 := by rw [hme0] at ht0; exact ht0.symm
    let R₂ := elimVacuousResult bddAndStep1 (m.toHom.toV (ULift.up 0)) (m.toHom.toV (ULift.up 1))
      hyx (m.toHom.toE (ULift.up 0)) (m.toHom.toE (ULift.up 1))
    let e2V : R₂.graph.V ≃ bddAndStep2.graph.V :=
      { toFun := fun v ↦ match v.1.val with
          | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
        invFun := fun v ↦ match v.val with
          | 0 => ⟨0, by rw [hmx]; decide⟩ | 1 => ⟨2, by rw [hmx]; decide⟩
          | 2 => ⟨3, by rw [hmx]; decide⟩ | 3 => ⟨4, by rw [hmx]; decide⟩
          | _ => ⟨5, by rw [hmx]; decide⟩
        left_inv := fun ⟨(v : Fin 6), hv⟩ ↦ by
          rw [hmx] at hv; fin_cases v <;> first | exact absurd rfl hv | rfl
        right_inv := fun v ↦ by fin_cases v <;> rfl }
    let e2E : R₂.graph.E ≃ bddAndStep2.graph.E :=
      { toFun := fun e ↦ match e.1.val with | 0 => 0 | 1 => 1 | 4 => 2 | _ => 3
        invFun := fun e ↦ match e.val with
          | 0 => ⟨0, by rw [hme0, hme1]; decide⟩ | 1 => ⟨1, by rw [hme0, hme1]; decide⟩
          | 2 => ⟨4, by rw [hme0, hme1]; decide⟩ | _ => ⟨5, by rw [hme0, hme1]; decide⟩
        left_inv := fun ⟨(e : Fin 6), he⟩ ↦ by
          rw [hme0, hme1] at he; fin_cases e <;>
            first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
        right_inv := fun e ↦ by fin_cases e <;> rfl }
    have hmv : ∀ v : Fin 6, (mergeVertex (m.toHom.toV (ULift.up 1))
        (m.toHom.toV (ULift.up 0)) hyx v).1 = if v = 1 then 3 else v := fun v ↦ by
      rw [mergeVertex_val_eq_ite, hmx, hmy]
    have hsrc2 : ∀ e : R₂.graph.E, e2V (R₂.graph.src e) = bddAndStep2.graph.src (e2E e) :=
      fun ⟨(e : Fin 6), he⟩ ↦ by
        rw [hme0, hme1] at he
        change (match (mergeVertex (m.toHom.toV (ULift.up 1)) (m.toHom.toV (ULift.up 0)) hyx
          (bddAndStep1.graph.src e)).1.val with
          | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4) = bddAndStep2.graph.src (e2E ⟨e, _⟩)
        rw [hmv]
        fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
    have htgt2 : ∀ e : R₂.graph.E, e2V (R₂.graph.tgt e) = bddAndStep2.graph.tgt (e2E e) :=
      fun ⟨(e : Fin 6), he⟩ ↦ by
        rw [hme0, hme1] at he
        change (match (mergeVertex (m.toHom.toV (ULift.up 1)) (m.toHom.toV (ULift.up 0)) hyx
          (bddAndStep1.graph.tgt e)).1.val with
          | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4) = bddAndStep2.graph.tgt (e2E ⟨e, _⟩)
        rw [hmv]
        fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
    let e2 : R₂ ≅ bddAndStep2 :=
      LabeledGraph.isoOfEquiv e2V e2E hsrc2 htgt2
        (fun ⟨(v : Fin 6), hv⟩ ↦ by
          rw [hmx] at hv
          change bddAndStep1.labelV v = bddAndStep2.labelV (match v.val with
            | 0 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4)
          fin_cases v <;> first | exact absurd rfl hv | rfl)
        (fun ⟨(e : Fin 6), he⟩ ↦ by
          rw [hme0, hme1] at he
          change bddAndStep1.labelE e = bddAndStep2.labelE (match e.val with
            | 0 => 0 | 1 => 1 | 4 => 2 | _ => 3)
          fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl)
    exact bddRawStep_of_iso_rhs ((bddRawStep_cases_iff (Fin 2)).mpr (Or.inr (Or.inr ⟨m, α, hs⟩)))
      (eD2.trans e2)
  have hstep3 : bddRawStep (Fin 2) bddAndStep2 bddAndReduced := by
    have hl2 : IsLeaf bddAndStep2 2 :=
      (isLeaf_iff bddAndStep2 2).mpr (fun e h ↦ by fin_cases e <;> simp_all)
    have hl3 : IsLeaf bddAndStep2 3 :=
      (isLeaf_iff bddAndStep2 3).mpr (fun e h ↦ by fin_cases e <;> simp_all)
    obtain ⟨m, α, hs⟩ := leafRule_exists_step (b := false) (by decide : (2 : Fin 5) ≠ 3)
      rfl rfl hl2 hl3
    let e3V : (leafResult bddAndStep2 2 3 (by decide)).graph.V ≃ bddAndReduced.graph.V :=
      { toFun := fun v ↦ match v.1.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
        invFun := fun v ↦ match v.val with
          | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
          | 2 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩
        left_inv := fun ⟨(v : Fin 5), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
        right_inv := fun v ↦ by fin_cases v <;> rfl }
    have hsrc3 : ∀ e : Fin 4,
        e3V ((leafResult bddAndStep2 2 3 (by decide)).graph.src e) = bddAndReduced.graph.src e :=
      fun e ↦ by
        change (match (mergeVertex (2 : Fin 5) 3 (by decide) (bddAndStep2.graph.src e)).1.val with
          | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) = bddAndReduced.graph.src e
        rw [mergeVertex_val_eq_ite]
        fin_cases e <;> rfl
    have htgt3 : ∀ e : Fin 4,
        e3V ((leafResult bddAndStep2 2 3 (by decide)).graph.tgt e) = bddAndReduced.graph.tgt e :=
      fun e ↦ by
        change (match (mergeVertex (2 : Fin 5) 3 (by decide) (bddAndStep2.graph.tgt e)).1.val with
          | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3) = bddAndReduced.graph.tgt e
        rw [mergeVertex_val_eq_ite]
        fin_cases e <;> rfl
    let e3 : leafResult bddAndStep2 2 3 (by decide) ≅ bddAndReduced :=
      LabeledGraph.isoOfEquiv e3V (Equiv.refl _) hsrc3 htgt3
        (fun ⟨(v : Fin 5), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl)
        (fun (e : Fin 4) ↦ by fin_cases e <;> rfl)
    exact bddRawStep_of_iso_rhs ((bddRawStep_cases_iff (Fin 2)).mpr (Or.inl ⟨false, m, α, hs⟩)) e3
  have hnotred : ¬ IsReducedBDD bddAndTree := fun hred ↦
    (Relation.normal_iff _ _).mp (normal_of_isReducedBDD hred) _ hstep1
  refine ⟨bddAndTree_isBDD, hnotred,
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2) hstep3,
    bddAndReduced_isReducedBDD.2, bddAndReduced_isReducedBDD.1⟩

/-- Example 9 starting BDD (`f(p, q) = q`): two `q`-nodes (`1` and `2`) with isomorphic subtrees
from the start, demonstrating bottom-up reduction using `LEAF_false`, `LEAF_true`, `MERGE-ISO_q`,
and `elim-vacuous`. -/
abbrev ex9D0 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 7
      E := Fin 6
      src e := match e.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
      tgt e := match e.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 6 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 | 2 => .var 1 | 3 | 5 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Example 9 after `LEAF_false` merges leaves `3` and `5`. -/
abbrev ex9D1 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 6
      E := Fin 6
      src e := match e.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
      tgt e := match e.val with | 0 => 1 | 1 => 2 | 2 | 4 => 3 | 3 => 4 | _ => 5 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 | 2 => .var 1 | 3 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Example 9 after `LEAF_true` merges leaves `4` and `5`. -/
abbrev ex9D2 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 5
      E := Fin 6
      src e := match e.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
      tgt e := match e.val with | 0 => 1 | 1 => 2 | 2 | 4 => 3 | _ => 4 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 | 2 => .var 1 | 3 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Example 9 after `MERGE-ISO_q` merges internal nodes `1` and `2`. -/
abbrev ex9D3 : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 4
      E := Fin 4
      src e := match e.val with | 0 | 1 => 0 | _ => 1
      tgt e := match e.val with | 0 | 1 => 1 | 2 => 2 | _ => 3 }
  labelV v := match v.val with
    | 0 => .var 0 | 1 => .var 1 | 2 => .bool false | _ => .bool true
  labelE e := if e.val % 2 = 0 then .bool false else .bool true

/-- Example 9 final reduced BDD for `f(p, q) = q` after `elim-vacuous` removes `p`. -/
abbrev ex9Reduced : LabeledGraph.{0, 0} (BDDLabel (Fin 2)) where
  graph :=
    { V := Fin 3
      E := Fin 2
      src _ := 0
      tgt e := if e = 0 then 1 else 2 }
  labelV v := match v.val with | 0 => .var 1 | 1 => .bool false | _ => .bool true
  labelE e := if e = 0 then .bool false else .bool true

/-- `ex9D0` is a BDD (Definition 15). -/
theorem ex9D0_isBDD : IsBDD ex9D0 :=
  isBDD_of_fin2_spec ex9D0 0 (fun w ↦ ⟨w.val - 1, by omega⟩) (fun e ↦ e.val % 2 != 0)
    (fun w ↦ match w.val with
      | 0 => .inr (0, 0, 1) | 1 => .inr (1, 2, 3) | 2 => .inr (1, 4, 5)
      | 3 | 5 => .inl false | _ => .inl true)
    (fun e ↦ by fin_cases e <;> rfl) (fun w ↦ by fin_cases w <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `ex9Reduced` is a reduced BDD (Definition 15) and a normal form under Definition 16. -/
theorem ex9Reduced_isReducedBDD :
    IsReducedBDD ex9Reduced ∧ Relation.Normal (bddRawStep (Fin 2)) ex9Reduced :=
  isReducedBDD_of_fin2_spec ex9Reduced 0
    (fun w ↦ if w = 1 then 0 else 1) (fun e ↦ e != 0)
    (fun w ↦ match w.val with
      | 0 => .inr (1, 0, 1) | 1 => .inl false | _ => .inl true)
    (fun e ↦ by fin_cases e <;> rfl) (fun w ↦ by fin_cases w <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ex9_step1 :
    ∃ (m : (leafRule false).L ⟶ ex9D0) (α : ex9D0 ⟶ (leafRule false).L'),
      PBPOStep (leafRule false) m α ex9D1 := by
  have hl3 : IsLeaf ex9D0 3 :=
    (isLeaf_iff ex9D0 3).mpr (fun e h ↦ by fin_cases e <;> simp_all)
  have hl5 : IsLeaf ex9D0 5 :=
    (isLeaf_iff ex9D0 5).mpr (fun e h ↦ by fin_cases e <;> simp_all)
  obtain ⟨m, α, hs⟩ := leafRule_exists_step (b := false) (by decide : (3 : Fin 7) ≠ 5)
    rfl rfl hl3 hl5
  let eV : (leafResult ex9D0 3 5 (by decide)).graph.V ≃ ex9D1.graph.V :=
    { toFun := fun v ↦ match v.1.val with
        | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
      invFun := fun v ↦ match v.val with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
        | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | _ => ⟨6, by decide⟩
      left_inv := fun ⟨(v : Fin 7), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  have hsrc : ∀ e : Fin 6,
      eV ((leafResult ex9D0 3 5 (by decide)).graph.src e) = ex9D1.graph.src e := fun e ↦ by
    change (match (mergeVertex (3 : Fin 7) 5 (by decide) (ex9D0.graph.src e)).1.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5) = ex9D1.graph.src e
    rw [mergeVertex_val_eq_ite]; fin_cases e <;> rfl
  have htgt : ∀ e : Fin 6,
      eV ((leafResult ex9D0 3 5 (by decide)).graph.tgt e) = ex9D1.graph.tgt e := fun e ↦ by
    change (match (mergeVertex (3 : Fin 7) 5 (by decide) (ex9D0.graph.tgt e)).1.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5) = ex9D1.graph.tgt e
    rw [mergeVertex_val_eq_ite]; fin_cases e <;> rfl
  let e : leafResult ex9D0 3 5 (by decide) ≅ ex9D1 :=
    LabeledGraph.isoOfEquiv eV (Equiv.refl _) hsrc htgt
      (fun ⟨(v : Fin 7), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl)
      (fun (e : Fin 6) ↦ by fin_cases e <;> rfl)
  exact ⟨m, α, pbpoStep_of_iso_rhs hs e⟩

private theorem ex9_step2 :
    ∃ (m : (leafRule true).L ⟶ ex9D1) (α : ex9D1 ⟶ (leafRule true).L'),
      PBPOStep (leafRule true) m α ex9D2 := by
  have hl4 : IsLeaf ex9D1 4 :=
    (isLeaf_iff ex9D1 4).mpr (fun e h ↦ by fin_cases e <;> simp_all)
  have hl5 : IsLeaf ex9D1 5 :=
    (isLeaf_iff ex9D1 5).mpr (fun e h ↦ by fin_cases e <;> simp_all)
  obtain ⟨m, α, hs⟩ := leafRule_exists_step (b := true) (by decide : (4 : Fin 6) ≠ 5)
    rfl rfl hl4 hl5
  let eV : (leafResult ex9D1 4 5 (by decide)).graph.V ≃ ex9D2.graph.V :=
    { toFun := fun v ↦ match v.1.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4
      invFun := fun v ↦ match v.val with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
        | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
      left_inv := fun ⟨(v : Fin 6), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  have hsrc : ∀ e : Fin 6,
      eV ((leafResult ex9D1 4 5 (by decide)).graph.src e) = ex9D2.graph.src e := fun e ↦ by
    change (match (mergeVertex (4 : Fin 6) 5 (by decide) (ex9D1.graph.src e)).1.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4) = ex9D2.graph.src e
    rw [mergeVertex_val_eq_ite]; fin_cases e <;> rfl
  have htgt : ∀ e : Fin 6,
      eV ((leafResult ex9D1 4 5 (by decide)).graph.tgt e) = ex9D2.graph.tgt e := fun e ↦ by
    change (match (mergeVertex (4 : Fin 6) 5 (by decide) (ex9D1.graph.tgt e)).1.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4) = ex9D2.graph.tgt e
    rw [mergeVertex_val_eq_ite]; fin_cases e <;> rfl
  let e : leafResult ex9D1 4 5 (by decide) ≅ ex9D2 :=
    LabeledGraph.isoOfEquiv eV (Equiv.refl _) hsrc htgt
      (fun ⟨(v : Fin 6), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl)
      (fun (e : Fin 6) ↦ by fin_cases e <;> rfl)
  exact ⟨m, α, pbpoStep_of_iso_rhs hs e⟩

private theorem ex9_step3_iso_12 {x y z u : Fin 5} (hxy : x ≠ y) (hzy : z ≠ y) (huy : u ≠ y)
    {ex0 ex1 ey0 ey1 : Fin 6} (hmx : x = 1) (hmy : y = 2) (hmz : z = 3) (hmu : u = 4)
    (hex0 : ex0 = 2) (hex1 : ex1 = 3) (hey0 : ey0 = 4) (hey1 : ey1 = 5) :
    Nonempty (mergeIsoResult ex9D2 x y z u hxy hzy huy ex0 ex1 ey0 ey1 ≅ ex9D3) := by
  subst hmx hmy hmz hmu hex0 hex1 hey0 hey1
  let R₃ := mergeIsoResult ex9D2 1 2 3 4 hxy hzy huy 2 3 4 5
  let eV : R₃.graph.V ≃ ex9D3.graph.V :=
    { toFun := fun v ↦ match v.1.val with | 0 => 0 | 1 => 1 | 3 => 2 | _ => 3
      invFun := fun v ↦ match v.val with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
      left_inv := fun ⟨(v : Fin 5), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  let eE : R₃.graph.E ≃ ex9D3.graph.E :=
    { toFun := fun e ↦ match e with
        | Sum.inl ⟨e', _⟩ => if e' = 0 then 0 else 1
        | Sum.inr b => if b.down then 3 else 2
      invFun := fun e ↦ match e.val with
        | 0 => Sum.inl ⟨0, by decide⟩ | 1 => Sum.inl ⟨1, by decide⟩
        | 2 => Sum.inr (ULift.up false) | _ => Sum.inr (ULift.up true)
      left_inv := fun e ↦ by
        rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
        · fin_cases e' <;>
            first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
              exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
        · cases b <;> rfl
      right_inv := fun e ↦ by fin_cases e <;> rfl }
  have hmv : ∀ v : Fin 5, (mergeVertex (1 : Fin 5) 2 hxy v).1 = if v = 2 then 1 else v :=
    mergeVertex_val_eq_ite hxy
  refine ⟨LabeledGraph.isoOfEquiv eV eE ?_ ?_ ?_ ?_⟩
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change (match (mergeVertex (1 : Fin 5) 2 hxy (ex9D2.graph.src e')).1.val with
        | 0 => 0 | 1 => 1 | 3 => 2 | _ => 3) = ex9D3.graph.src (if e' = 0 then 0 else 1)
      rw [hmv]
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
          exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
    · cases b <;> rfl
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change (match (mergeVertex (1 : Fin 5) 2 hxy (ex9D2.graph.tgt e')).1.val with
        | 0 => 0 | 1 => 1 | 3 => 2 | _ => 3) = ex9D3.graph.tgt (if e' = 0 then 0 else 1)
      rw [hmv]
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
          exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
    · cases b <;> rfl
  · intro ⟨(v : Fin 5), hv⟩
    change ex9D2.labelV v = ex9D3.labelV (match v.val with | 0 => 0 | 1 => 1 | 3 => 2 | _ => 3)
    fin_cases v <;> first | exact absurd rfl hv | rfl
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change ex9D2.labelE e' = ex9D3.labelE (if e' = 0 then 0 else 1)
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.2.1
    · cases b
      · change BDDLabel.bool false = ex9D3.labelE 2; rfl
      · change BDDLabel.bool true = ex9D3.labelE 3; rfl

private theorem ex9_step3_iso_21 {x y z u : Fin 5} (hxy : x ≠ y) (hzy : z ≠ y) (huy : u ≠ y)
    {ex0 ex1 ey0 ey1 : Fin 6} (hmx : x = 2) (hmy : y = 1) (hmz : z = 3) (hmu : u = 4)
    (hex0 : ex0 = 4) (hex1 : ex1 = 5) (hey0 : ey0 = 2) (hey1 : ey1 = 3) :
    Nonempty (mergeIsoResult ex9D2 x y z u hxy hzy huy ex0 ex1 ey0 ey1 ≅ ex9D3) := by
  subst hmx hmy hmz hmu hex0 hex1 hey0 hey1
  let R₃ := mergeIsoResult ex9D2 2 1 3 4 hxy hzy huy 4 5 2 3
  let eV : R₃.graph.V ≃ ex9D3.graph.V :=
    { toFun := fun v ↦ match v.1.val with | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3
      invFun := fun v ↦ match v.val with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
      left_inv := fun ⟨(v : Fin 5), hv⟩ ↦ by fin_cases v <;> first | exact absurd rfl hv | rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  let eE : R₃.graph.E ≃ ex9D3.graph.E :=
    { toFun := fun e ↦ match e with
        | Sum.inl ⟨e', _⟩ => if e' = 0 then 0 else 1
        | Sum.inr b => if b.down then 3 else 2
      invFun := fun e ↦ match e.val with
        | 0 => Sum.inl ⟨0, by decide⟩ | 1 => Sum.inl ⟨1, by decide⟩
        | 2 => Sum.inr (ULift.up false) | _ => Sum.inr (ULift.up true)
      left_inv := fun e ↦ by
        rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
        · fin_cases e' <;>
            first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
              exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
        · cases b <;> rfl
      right_inv := fun e ↦ by fin_cases e <;> rfl }
  have hmv : ∀ v : Fin 5, (mergeVertex (2 : Fin 5) 1 hxy v).1 = if v = 1 then 2 else v :=
    mergeVertex_val_eq_ite hxy
  refine ⟨LabeledGraph.isoOfEquiv eV eE ?_ ?_ ?_ ?_⟩
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change (match (mergeVertex (2 : Fin 5) 1 hxy (ex9D2.graph.src e')).1.val with
        | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3) = ex9D3.graph.src (if e' = 0 then 0 else 1)
      rw [hmv]
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
          exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
    · cases b <;> rfl
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change (match (mergeVertex (2 : Fin 5) 1 hxy (ex9D2.graph.tgt e')).1.val with
        | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3) = ex9D3.graph.tgt (if e' = 0 then 0 else 1)
      rw [hmv]
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.1 |
          exact absurd rfl he'.2.2.1 | exact absurd rfl he'.2.2.2
    · cases b <;> rfl
  · intro ⟨(v : Fin 5), hv⟩
    change ex9D2.labelV v = ex9D3.labelV (match v.val with | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3)
    fin_cases v <;> first | exact absurd rfl hv | rfl
  · intro e
    rcases e with ⟨(e' : Fin 6), he'⟩ | ⟨⟨b⟩⟩
    · change ex9D2.labelE e' = ex9D3.labelE (if e' = 0 then 0 else 1)
      fin_cases e' <;>
        first | rfl | exact absurd rfl he'.1 | exact absurd rfl he'.2.2.1
    · cases b
      · change BDDLabel.bool false = ex9D3.labelE 2; rfl
      · change BDDLabel.bool true = ex9D3.labelE 3; rfl

private theorem ex9_step3 (hBDD2 : IsBDD ex9D2) :
    ∃ (m : (mergeIsoRule (1 : Fin 2)).L ⟶ ex9D2)
      (α : ex9D2 ⟶ (mergeIsoRule (1 : Fin 2)).L'),
      PBPOStep (mergeIsoRule (1 : Fin 2)) m α ex9D3 := by
  obtain ⟨m, α, D₃, hs⟩ := mergeIsoRule_exists_step hBDD2 (x₀ := (1 : Fin 2))
    (x := (1 : Fin 5)) (y := (2 : Fin 5)) (z := (3 : Fin 5)) (u := (4 : Fin 5))
    (by decide) (by decide) rfl rfl
    (ex0 := (2 : Fin 6)) (ex1 := (3 : Fin 6)) (ey0 := (4 : Fin 6)) (ey1 := (5 : Fin 6))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hxy, hzy, huy, _, _, _, hlx, hly, hsx0, htx0, hlx0, hsx1, htx1, hlx1,
    hsy0, hty0, hly0, hsy1, hty1, hly1, _, ⟨eD3⟩⟩ := mergeIsoRule_step_iso hs
  have hmx_or : (m.toHom.toV (ULift.up 0) = 1 ∧ m.toHom.toV (ULift.up 1) = 2) ∨
      (m.toHom.toV (ULift.up 0) = 2 ∧ m.toHom.toV (ULift.up 1) = 1) := by
    have hne : m.toHom.toV (ULift.up 0) ≠ m.toHom.toV (ULift.up 1) := hxy
    generalize m.toHom.toV (ULift.up 0) = vx at hlx hne
    generalize m.toHom.toV (ULift.up 1) = vy at hly hne
    fin_cases vx <;> fin_cases vy <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
        (cases hlx; done) | (cases hly; done) | exact absurd rfl hne
  have hmz : m.toHom.toV (ULift.up 2) = 3 := by
    have hx := hmx_or
    generalize m.toHom.toE (ULift.up 0) = e0 at hsx0 htx0 hlx0
    fin_cases e0 <;>
      first | (rw [← htx0]; rfl) | (cases hlx0; done) |
        (rcases hx with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> rw [hx0] at hsx0 <;> exact absurd hsx0 (by decide))
  have hmu : m.toHom.toV (ULift.up 3) = 4 := by
    have hx := hmx_or
    generalize m.toHom.toE (ULift.up 1) = e1 at hsx1 htx1 hlx1
    fin_cases e1 <;>
      first | (rw [← htx1]; rfl) | (cases hlx1; done) |
        (rcases hx with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> rw [hx0] at hsx1 <;> exact absurd hsx1 (by decide))
  have hR3iso : Nonempty (mergeIsoResult ex9D2 (m.toHom.toV (ULift.up 0))
      (m.toHom.toV (ULift.up 1)) (m.toHom.toV (ULift.up 2)) (m.toHom.toV (ULift.up 3))
      hxy hzy huy (m.toHom.toE (ULift.up 0)) (m.toHom.toE (ULift.up 1))
      (m.toHom.toE (ULift.up 2)) (m.toHom.toE (ULift.up 3)) ≅ ex9D3) := by
    rcases hmx_or with ⟨hmx, hmy⟩ | ⟨hmx, hmy⟩
    · have hex0 : m.toHom.toE (ULift.up 0) = 2 := by
        rw [hmx] at hsx0; generalize m.toHom.toE (ULift.up 0) = e at hsx0 hlx0
        fin_cases e <;> first | rfl | exact absurd hsx0 (by decide) | cases hlx0
      have hex1 : m.toHom.toE (ULift.up 1) = 3 := by
        rw [hmx] at hsx1; generalize m.toHom.toE (ULift.up 1) = e at hsx1 hlx1
        fin_cases e <;> first | rfl | exact absurd hsx1 (by decide) | cases hlx1
      have hey0 : m.toHom.toE (ULift.up 2) = 4 := by
        rw [hmy] at hsy0; generalize m.toHom.toE (ULift.up 2) = e at hsy0 hly0
        fin_cases e <;> first | rfl | exact absurd hsy0 (by decide) | cases hly0
      have hey1 : m.toHom.toE (ULift.up 3) = 5 := by
        rw [hmy] at hsy1; generalize m.toHom.toE (ULift.up 3) = e at hsy1 hly1
        fin_cases e <;> first | rfl | exact absurd hsy1 (by decide) | cases hly1
      exact ex9_step3_iso_12 hxy hzy huy hmx hmy hmz hmu hex0 hex1 hey0 hey1
    · have hex0 : m.toHom.toE (ULift.up 0) = 4 := by
        rw [hmx] at hsx0; generalize m.toHom.toE (ULift.up 0) = e at hsx0 hlx0
        fin_cases e <;> first | rfl | exact absurd hsx0 (by decide) | cases hlx0
      have hex1 : m.toHom.toE (ULift.up 1) = 5 := by
        rw [hmx] at hsx1; generalize m.toHom.toE (ULift.up 1) = e at hsx1 hlx1
        fin_cases e <;> first | rfl | exact absurd hsx1 (by decide) | cases hlx1
      have hey0 : m.toHom.toE (ULift.up 2) = 2 := by
        rw [hmy] at hsy0; generalize m.toHom.toE (ULift.up 2) = e at hsy0 hly0
        fin_cases e <;> first | rfl | exact absurd hsy0 (by decide) | cases hly0
      have hey1 : m.toHom.toE (ULift.up 3) = 3 := by
        rw [hmy] at hsy1; generalize m.toHom.toE (ULift.up 3) = e at hsy1 hly1
        fin_cases e <;> first | rfl | exact absurd hsy1 (by decide) | cases hly1
      exact ex9_step3_iso_21 hxy hzy huy hmx hmy hmz hmu hex0 hex1 hey0 hey1
  obtain ⟨eR3⟩ := hR3iso
  exact ⟨m, α, pbpoStep_of_iso_rhs hs (eD3.trans eR3)⟩

private theorem ex9_step4 (hBDD3 : IsBDD ex9D3) :
    ∃ (m : (elimVacuousRule (X := Fin 2)).L ⟶ ex9D3)
      (α : ex9D3 ⟶ (elimVacuousRule (X := Fin 2)).L'),
      PBPOStep (elimVacuousRule (X := Fin 2)) m α ex9Reduced := by
  obtain ⟨m, α, D₄, hs⟩ := elimVacuousRule_exists_step hBDD3 (x := (0 : Fin 4)) (y := (1 : Fin 4))
    (e0 := (0 : Fin 4)) (e1 := (1 : Fin 4)) rfl rfl rfl rfl rfl rfl
  obtain ⟨hyx, hs0, ht0, hl0, hs1, ht1, hl1, _, ⟨eD4⟩⟩ := elimVacuousRule_step_iso hs
  have hme0 : m.toHom.toE (ULift.up 0) = 0 := by
    have hs' := hs0.trans hs1.symm
    have ht' := ht0.trans ht1.symm
    generalize m.toHom.toE (ULift.up 0) = e0 at hs' ht' hl0
    generalize m.toHom.toE (ULift.up 1) = e1 at hs' ht' hl1
    fin_cases e0 <;> fin_cases e1 <;>
      first | rfl | (cases hl0; done) | (cases hl1; done) |
        exact absurd hs' (by decide) | exact absurd ht' (by decide)
  have hme1 : m.toHom.toE (ULift.up 1) = 1 := by
    have hs' := hs0.trans hs1.symm
    have ht' := ht0.trans ht1.symm
    rw [hme0] at hs' ht'
    generalize m.toHom.toE (ULift.up 1) = e1 at hs' ht' hl1
    fin_cases e1 <;>
      first | rfl | (cases hl1; done) | exact absurd hs' (by decide)
  have hmx : m.toHom.toV (ULift.up 0) = 0 := by rw [hme0] at hs0; exact hs0.symm
  have hmy : m.toHom.toV (ULift.up 1) = 1 := by rw [hme0] at ht0; exact ht0.symm
  let R₄ := elimVacuousResult ex9D3 (m.toHom.toV (ULift.up 0)) (m.toHom.toV (ULift.up 1))
    hyx (m.toHom.toE (ULift.up 0)) (m.toHom.toE (ULift.up 1))
  let e4V : R₄.graph.V ≃ ex9Reduced.graph.V :=
    { toFun := fun v ↦ match v.1.val with | 1 => 0 | 2 => 1 | _ => 2
      invFun := fun v ↦ match v.val with
        | 0 => ⟨1, by rw [hmx]; decide⟩ | 1 => ⟨2, by rw [hmx]; decide⟩
        | _ => ⟨3, by rw [hmx]; decide⟩
      left_inv := fun ⟨(v : Fin 4), hv⟩ ↦ by
        rw [hmx] at hv; fin_cases v <;> first | exact absurd rfl hv | rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  let e4E : R₄.graph.E ≃ ex9Reduced.graph.E :=
    { toFun := fun e ↦ if e.1 = 2 then 0 else 1
      invFun := fun e ↦ match e.val with
        | 0 => ⟨2, by rw [hme0, hme1]; decide⟩ | _ => ⟨3, by rw [hme0, hme1]; decide⟩
      left_inv := fun ⟨(e : Fin 4), he⟩ ↦ by
        rw [hme0, hme1] at he; fin_cases e <;>
          first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
      right_inv := fun e ↦ by fin_cases e <;> rfl }
  have hmv : ∀ v : Fin 4, (mergeVertex (m.toHom.toV (ULift.up 1))
      (m.toHom.toV (ULift.up 0)) hyx v).1 = if v = 0 then 1 else v := fun v ↦ by
    rw [mergeVertex_val_eq_ite, hmx, hmy]
  have hsrc4 : ∀ e : R₄.graph.E, e4V (R₄.graph.src e) = ex9Reduced.graph.src (e4E e) :=
    fun ⟨(e : Fin 4), he⟩ ↦ by
      rw [hme0, hme1] at he
      change (match (mergeVertex (m.toHom.toV (ULift.up 1)) (m.toHom.toV (ULift.up 0)) hyx
        (ex9D3.graph.src e)).1.val with | 1 => 0 | 2 => 1 | _ => 2) =
        ex9Reduced.graph.src (e4E ⟨e, _⟩)
      rw [hmv]
      fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
  have htgt4 : ∀ e : R₄.graph.E, e4V (R₄.graph.tgt e) = ex9Reduced.graph.tgt (e4E e) :=
    fun ⟨(e : Fin 4), he⟩ ↦ by
      rw [hme0, hme1] at he
      change (match (mergeVertex (m.toHom.toV (ULift.up 1)) (m.toHom.toV (ULift.up 0)) hyx
        (ex9D3.graph.tgt e)).1.val with | 1 => 0 | 2 => 1 | _ => 2) =
        ex9Reduced.graph.tgt (e4E ⟨e, _⟩)
      rw [hmv]
      fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl
  let e4 : R₄ ≅ ex9Reduced :=
    LabeledGraph.isoOfEquiv e4V e4E hsrc4 htgt4
      (fun ⟨(v : Fin 4), hv⟩ ↦ by
        rw [hmx] at hv
        change ex9D3.labelV v = ex9Reduced.labelV (match v.val with | 1 => 0 | 2 => 1 | _ => 2)
        fin_cases v <;> first | exact absurd rfl hv | rfl)
      (fun ⟨(e : Fin 4), he⟩ ↦ by
        rw [hme0, hme1] at he
        change ex9D3.labelE e = ex9Reduced.labelE (if e = 2 then 0 else 1)
        fin_cases e <;> first | exact absurd rfl he.1 | exact absurd rfl he.2 | rfl)
  exact ⟨m, α, pbpoStep_of_iso_rhs hs (eD4.trans e4)⟩

/-- Example 9: explicit four-step bottom-up `PBPO+` reduction exercising all three rule schemas
(`LEAF_false`, `LEAF_true`, `MERGE-ISO_q`, and `elim-vacuous`) from `ex9D0` to `ex9Reduced`. -/
theorem example_9_bdd_reduction :
    IsBDD ex9D0 ∧
    (∃ (m : (leafRule false).L ⟶ ex9D0) (α : ex9D0 ⟶ (leafRule false).L'),
      PBPOStep (leafRule false) m α ex9D1) ∧
    (∃ (m : (leafRule true).L ⟶ ex9D1) (α : ex9D1 ⟶ (leafRule true).L'),
      PBPOStep (leafRule true) m α ex9D2) ∧
    (∃ (m : (mergeIsoRule (1 : Fin 2)).L ⟶ ex9D2) (α : ex9D2 ⟶ (mergeIsoRule (1 : Fin 2)).L'),
      PBPOStep (mergeIsoRule (1 : Fin 2)) m α ex9D3) ∧
    (∃ (m : (elimVacuousRule (X := Fin 2)).L ⟶ ex9D3)
      (α : ex9D3 ⟶ (elimVacuousRule (X := Fin 2)).L'),
      PBPOStep (elimVacuousRule (X := Fin 2)) m α ex9Reduced) ∧
    Relation.ReflTransGen (bddRawStep (Fin 2)) ex9D0 ex9Reduced ∧
    IsReducedBDD ex9Reduced := by
  have hs1 := ex9_step1
  have hr1 : bddRawStep (Fin 2) ex9D0 ex9D1 := by
    obtain ⟨m, α, hs⟩ := hs1
    exact (bddRawStep_cases_iff (Fin 2)).mpr (Or.inl ⟨false, m, α, hs⟩)
  have hs2 := ex9_step2
  have hr2 : bddRawStep (Fin 2) ex9D1 ex9D2 := by
    obtain ⟨m, α, hs⟩ := hs2
    exact (bddRawStep_cases_iff (Fin 2)).mpr (Or.inl ⟨true, m, α, hs⟩)
  have hBDD2 : IsBDD ex9D2 :=
    bddRawStep_preserves_isBDD (bddRawStep_preserves_isBDD ex9D0_isBDD hr1) hr2
  have hs3 := ex9_step3 hBDD2
  have hr3 : bddRawStep (Fin 2) ex9D2 ex9D3 := by
    obtain ⟨m, α, hs⟩ := hs3
    exact (bddRawStep_cases_iff (Fin 2)).mpr (Or.inr (Or.inl ⟨(1 : Fin 2), m, α, hs⟩))
  have hBDD3 : IsBDD ex9D3 := bddRawStep_preserves_isBDD hBDD2 hr3
  have hs4 := ex9_step4 hBDD3
  have hr4 : bddRawStep (Fin 2) ex9D3 ex9Reduced := by
    obtain ⟨m, α, hs⟩ := hs4
    exact (bddRawStep_cases_iff (Fin 2)).mpr (Or.inr (Or.inr ⟨m, α, hs⟩))
  exact ⟨ex9D0_isBDD, hs1, hs2, hs3, hs4,
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hr1) hr2) hr3) hr4,
    ex9Reduced_isReducedBDD.1⟩

end BDDExamples

end Papers.arxiv_2301_12912
