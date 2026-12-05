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

public import Papers.arxiv_2301_12912.BDDLattice
import Mathlib.Tactic.IntervalCases

/-!
# PBPO+ BDD Reduction Rules: `LEAF_b` and `elim-vacuous` (Definition 16)

This module formalizes the generic pushout/pullback helpers and the `LEAF_b` (`b ∈ Bool`) and
`elim-vacuous` `PBPO+` reduction rules from Definition 16 of Overbeek and Endrullis,
*"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`). The remaining rule schema
`MERGE-ISO_{x_i}` and the assembled rule system live in `BDDMergeIso.lean`.

## Main definitions

* `mergeVertex`: vertex-redirection map merging two distinct vertices.
* `leafRule b`, `leafResult`: the `LEAF_b` `PBPO+` rule and its quotient-free canonical result.
* `elimVacuousRule`, `elimVacuousResult`: the `elim-vacuous` `PBPO+` rule and its canonical
  result.

## Main results

* `isPushout_mergeTwo`, `isPushout_empty_left`, `isPushout_empty_sum`,
  `isPullback_subtype_pred`: reusable pushout/pullback lemmas in `Type u`.
* `leafRule_step_iso`, `leafRule_exists_step`: exact characterization and applicability of
  `LEAF_b`.
* `elimVacuousRule_step_iso`, `elimVacuousRule_exists_step`: exact characterization and
  applicability of `elim-vacuous`.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u

section GenericHelpers

/-- Vertex-redirect map merging `b` into `a` (for `a ≠ b`). -/
@[expose]
noncomputable def mergeVertex {V : Type u} (a b : V) (hab : a ≠ b) (v : V) :
    { w : V // w ≠ b } := by
  classical
  exact if h : v = b then ⟨a, hab⟩ else ⟨v, h⟩

@[simp]
theorem mergeVertex_eq {V : Type u} {a b : V} (hab : a ≠ b) :
    mergeVertex a b hab b = ⟨a, hab⟩ := by
  classical
  simp only [mergeVertex, dite_true]

theorem mergeVertex_ne {V : Type u} {a b v : V} (hab : a ≠ b) (hv : v ≠ b) :
    mergeVertex a b hab v = ⟨v, hv⟩ := by
  classical
  simp only [mergeVertex, hv, ↓reduceDIte]

/-- Generic pushout in `Type u` for merging two distinct elements `a ≠ b` in `V` along a
surjective map `r : K → R`. -/
theorem isPushout_mergeTwo {K R V : Type u} (u : K → V) (r : K → R)
    (a b : V) (hab : a ≠ b) (k₁ k₂ : K) (hu₁ : u k₁ = a) (hu₂ : u k₂ = b) (hr12 : r k₁ = r k₂)
    (hsurj : Function.Surjective r)
    (wR : R → { w : V // w ≠ b })
    (hcomm : ∀ k : K, mergeVertex a b hab (u k) = wR (r k)) :
    IsPushout (TypeCat.ofHom u) (TypeCat.ofHom r)
      (TypeCat.ofHom (mergeVertex a b hab)) (TypeCat.ofHom wR) := by
  rw [isPushout_iff_universal]
  refine ⟨by
      ext k
      exact congrArg Subtype.val (hcomm k),
    fun {W} f₁ f₂ hw ↦ ?_⟩
  have hfcomm : ∀ k : K, f₁ (u k) = f₂ (r k) := fun k ↦ by
    simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply] using
      ConcreteCategory.congr_hom hw k
  have hfab : f₁ a = f₁ b := by
    rw [← hu₁, ← hu₂, hfcomm k₁, hfcomm k₂, hr12]
  let d : { w : V // w ≠ b } ⟶ W := TypeCat.ofHom fun p ↦ f₁ p.1
  have hd_gR : ∀ v : V, d (mergeVertex a b hab v) = f₁ v := fun v ↦ by
    by_cases hv : v = b
    · subst hv
      simp only [d, TypeCat.ofHom_apply, mergeVertex_eq, hfab]
    · simp only [d, TypeCat.ofHom_apply, mergeVertex_ne hab hv]
  have hd_wR : ∀ y : R, d (wR y) = f₂ y := fun y ↦ by
    obtain ⟨k, rfl⟩ := hsurj y
    rw [← hcomm k, hd_gR, hfcomm k]
  refine ⟨d, ⟨by ext v; exact hd_gR v, by ext y; exact hd_wR y⟩, fun y ⟨hy₁, _⟩ ↦ ?_⟩
  ext ⟨w, hw⟩
  have h1 := ConcreteCategory.congr_hom hy₁ w
  have h2 : y ⟨w, hw⟩ = f₁ w := by
    simpa only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, mergeVertex_ne hab hw] using h1
  exact h2

/-- Generic pushout in `Type u` over `PEmpty` with right leg `PEmpty`. -/
theorem isPushout_empty_left {V : Type u} (u : PEmpty.{u + 1} → V)
    (r : PEmpty.{u + 1} → PEmpty.{u + 1}) :
    IsPushout (TypeCat.ofHom u) (TypeCat.ofHom r)
      (TypeCat.ofHom (id : V → V)) (TypeCat.ofHom PEmpty.elim) := by
  rw [isPushout_iff_universal]
  refine ⟨by ext x; exact PEmpty.elim x, fun {W} f₁ _ _ ↦ ?_⟩
  refine ⟨f₁, ⟨by ext x; rfl, by ext x; exact PEmpty.elim x⟩, fun y ⟨hy₁, _⟩ ↦ ?_⟩
  ext x
  exact ConcreteCategory.congr_hom hy₁ x

/-- Generic pushout in `Type u` over `PEmpty` into a disjoint sum `A ⊕ B`. -/
theorem isPushout_empty_sum {A B : Type u} (u : PEmpty.{u + 1} → A)
    (r : PEmpty.{u + 1} → B) :
    IsPushout (TypeCat.ofHom u) (TypeCat.ofHom r)
      (TypeCat.ofHom (Sum.inl : A → A ⊕ B)) (TypeCat.ofHom (Sum.inr : B → A ⊕ B)) := by
  rw [isPushout_iff_universal]
  refine ⟨by ext x; exact PEmpty.elim x, fun {W} f₁ f₂ _ ↦ ?_⟩
  let d : (A ⊕ B) ⟶ W := TypeCat.ofHom (Sum.elim f₁ f₂)
  refine ⟨d, ⟨by ext x; rfl, by ext y; rfl⟩, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  ext x
  cases x with
  | inl a => exact ConcreteCategory.congr_hom hy₁ a
  | inr b => exact ConcreteCategory.congr_hom hy₂ b

/-- Generic pullback in `Type u` along an injective map `l' : K' → L'` via subtype preimage. -/
theorem isPullback_subtype_pred {D K' L' : Type u} (α : D → L') (l' : K' → L')
    (hl' : Function.Injective l') (P : D → Prop)
    (hP : ∀ d : D, P d ↔ α d ∈ Set.range l')
    (u' : { d : D // P d } → K')
    (hu' : ∀ d : { d : D // P d }, l' (u' d) = α d.1) :
    IsPullback (TypeCat.ofHom (Subtype.val : { d : D // P d } → D)) (TypeCat.ofHom u')
      (TypeCat.ofHom α) (TypeCat.ofHom l') := by
  rw [Types.isPullback_iff]
  refine ⟨by ext d; exact (hu' d).symm,
    fun x y ⟨h₁, _⟩ ↦ Subtype.ext (by simpa only [TypeCat.ofHom_apply] using h₁),
    fun d k hdk ↦ ?_⟩
  have hd : P d := (hP d).mpr ⟨k, hdk.symm⟩
  refine ⟨⟨d, hd⟩, rfl, ?_⟩
  simp only [TypeCat.ofHom_apply]
  exact hl' ((hu' ⟨d, hd⟩).trans hdk)

end GenericHelpers

section LeafRule

noncomputable section

variable {X : Type u}

/-- Pattern `L` of `LEAF_b`: two discrete vertices labeled `.bool b`. -/
@[expose]
def leafL (b : Bool) : LabeledGraph.{u, u} (BDDLabel X) where
  graph := ⟨ULift (Fin 2), PEmpty, PEmpty.elim, PEmpty.elim⟩
  labelV _ := .bool b
  labelE := PEmpty.elim

/-- Context type `L'` of `LEAF_b`: vertices `0, 1` labeled `.bool b`, context `2` labeled `⊤`,
and three `⊤`-labeled edges `2 → 2`, `2 → 0`, `2 → 1`. -/
@[expose]
def leafL' (b : Bool) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 3)
      E := ULift (Fin 3)
      src _ := ULift.up 2
      tgt e := match e.down.val with
        | 0 => ULift.up 2
        | 1 => ULift.up 0
        | _ => ULift.up 1 }
  labelV v := match v.down.val with
    | 0 => .bool b
    | 1 => .bool b
    | _ => ⊤
  labelE _ := ⊤

/-- Replacement `R` of `LEAF_b`: a single vertex labeled `.bool b`. -/
@[expose]
def leafR (b : Bool) : LabeledGraph.{u, u} (BDDLabel X) where
  graph := DirGraph.singleVertex
  labelV _ := .bool b
  labelE := PEmpty.elim

/-- Context typing `t_L : leafL b ⟶ leafL' b`. -/
@[expose]
def leafTL (b : Bool) : leafL (X := X) b ⟶ leafL' b where
  toHom := ⟨fun v ↦ ULift.up ⟨v.down.val, by omega⟩, PEmpty.elim,
    fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV v := by
    rcases v with ⟨⟨i, hi⟩⟩
    interval_cases i <;> exact le_rfl
  le_labelE e := PEmpty.elim e

/-- Replacement morphism `r : leafL b ⟶ leafR b` merging the two leaves. -/
@[expose]
def leafRMor (b : Bool) : leafL (X := X) b ⟶ leafR b where
  toHom := ⟨fun _ ↦ PUnit.unit, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV _ := le_rfl
  le_labelE e := PEmpty.elim e

/-- Definition 16 (`LEAF_b`): `PBPO+` rule identifying two identically labeled leaves. -/
@[expose]
def leafRule (b : Bool) : PBPORule (LabeledGraph.{u, u} (BDDLabel X)) where
  L := leafL b
  L' := leafL' b
  K := leafL b
  K' := leafL' b
  R := leafR b
  l := 𝟙 _
  r := leafRMor b
  tL := leafTL b
  tK := leafTL b
  l' := 𝟙 _
  isPullback := IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩

/-- Canonical quotient-free result of merging vertex `v` into vertex `u` (`u ≠ v`). -/
@[expose]
def leafResult (D : LabeledGraph.{u, u} (BDDLabel X)) (u v : D.graph.V)
    (huv : u ≠ v) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := { w : D.graph.V // w ≠ v }
      E := D.graph.E
      src e := mergeVertex u v huv (D.graph.src e)
      tgt e := mergeVertex u v huv (D.graph.tgt e) }
  labelV w := D.labelV w.1
  labelE e := D.labelE e

private theorem leafRule_canon_step {b : Bool} {D : LabeledGraph.{u, u} (BDDLabel X)}
    {m : leafL b ⟶ D} {α : D ⟶ leafL' b}
    (hsm : IsStrongMatch (leafTL b) m α)
    (huv : m.toHom.toV (ULift.up 0) ≠ m.toHom.toV (ULift.up 1))
    (hlu : D.labelV (m.toHom.toV (ULift.up 0)) = .bool b)
    (hlv : D.labelV (m.toHom.toV (ULift.up 1)) = .bool b) :
    PBPOStep (leafRule b) m α
      (leafResult D (m.toHom.toV (ULift.up 0)) (m.toHom.toV (ULift.up 1)) huv) := by
  let u := m.toHom.toV (ULift.up 0)
  let v := m.toHom.toV (ULift.up 1)
  refine (pbpoStep_iff (leafRule b) m α (leafResult D u v huv)).mpr ?_
  let gR : D ⟶ leafResult D u v huv :=
    ⟨⟨mergeVertex u v huv, id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun w ↦ by
        by_cases hw : w = v
        · subst hw
          change D.labelV v ≤ D.labelV (mergeVertex u v huv v).1
          rw [mergeVertex_eq, hlu, hlv]
        · change D.labelV w ≤ D.labelV (mergeVertex u v huv w).1
          rw [mergeVertex_ne huv hw],
      fun _ ↦ le_rfl⟩
  let wR : leafR b ⟶ leafResult D u v huv :=
    ⟨⟨fun _ ↦ ⟨u, huv⟩, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
      fun _ ↦ by
        change BDDLabel.bool b ≤ D.labelV u
        rw [hlu],
      fun e ↦ PEmpty.elim e⟩
  refine ⟨hsm, D, 𝟙 D, α, m, gR, wR, ?_, hsm.comp_eq, ?_⟩
  · exact IsPullback.of_horiz_isIso (fst := 𝟙 D) (snd := α) (f := α) (g := 𝟙 (leafL' b))
      ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  · change IsPushout m (leafRMor b) gR wR
    rw [LabeledGraph.isPushout_iff, DirGraph.isPushout_iff]
    refine ⟨⟨?_, ?_⟩, fun ⟨w, hw⟩ ↦ ?_, fun e ↦ ?_⟩
    · refine isPushout_mergeTwo m.toHom.toV (leafRMor b).toHom.toV u v huv
        (ULift.up 0) (ULift.up 1) rfl rfl rfl (fun _ ↦ ⟨ULift.up 0, rfl⟩)
        wR.toHom.toV fun k ↦ ?_
      rcases k with ⟨⟨i, hi⟩⟩
      interval_cases i
      · exact mergeVertex_ne huv huv
      · exact mergeVertex_eq huv
    · exact isPushout_empty_left m.toHom.toE (leafRMor b).toHom.toE
    · dsimp only [gR, wR, leafResult, leafR]
      apply le_antisymm
      · exact le_sup_of_le_left
          (le_iSup₂ (f := fun x (_ : mergeVertex u v huv x = ⟨w, hw⟩) ↦ D.labelV x) w
            (mergeVertex_ne huv hw))
      · refine sup_le (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun _ hy ↦ ?_)
        · by_cases hxv : x = v
          · subst hxv
            rw [mergeVertex_eq] at hx
            have hwu : u = w := congrArg Subtype.val hx
            rw [← hwu, hlu, hlv]
          · rw [mergeVertex_ne huv hxv] at hx
            have hxw : x = w := congrArg Subtype.val hx
            rw [hxw]
        · have huw : u = w := congrArg Subtype.val hy
          rw [← huw, hlu]
    · dsimp only [gR, wR, leafResult, leafR, id_eq]
      apply le_antisymm
      · exact le_sup_of_le_left
          (le_iSup₂ (f := fun x (_ : x = e) ↦ D.labelE x) e rfl)
      · exact sup_le (iSup₂_le fun x hx ↦ by rw [hx]) (iSup₂_le fun y _ ↦ PEmpty.elim y)

/-- Every `PBPO+` step of `leafRule b` identifies two distinct `b`-labeled leaves and yields a
graph isomorphic to `leafResult`. -/
theorem leafRule_step_iso {b : Bool} {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    {m : (leafRule b).L ⟶ D} {α : D ⟶ (leafRule b).L'}
    (hstep : PBPOStep (leafRule b) m α D') :
    let u := m.toHom.toV (ULift.up 0)
    let v := m.toHom.toV (ULift.up 1)
    ∃ huv : u ≠ v,
      D.labelV u = .bool b ∧ D.labelV v = .bool b ∧
      IsLeaf D u ∧ IsLeaf D v ∧
      Nonempty (D' ≅ leafResult D u v huv) := by
  intro u v
  have hstep' := hstep
  rw [pbpoStep_iff] at hstep
  obtain ⟨hsm, _, _, _, _, _, _, _, _, _⟩ := hstep
  have htL_mono : Mono (leafRule (X := X) b).tL := by
    rw [LabeledGraph.mono_iff_injective]
    refine ⟨fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ ?_, fun e ↦ PEmpty.elim e⟩
    have hij : i = j := congrArg (fun x : ULift (Fin 3) ↦ x.down.val) h
    exact congrArg ULift.up (Fin.ext hij)
  have hm_mono : Mono m := hsm.mono_match
  have hmV_inj : Function.Injective m.toHom.toV :=
    ((LabeledGraph.mono_iff_injective m).mp hm_mono).1
  have huv : u ≠ v := fun h ↦ by
    have h01 := hmV_inj h
    have : (0 : ℕ) = 1 := congrArg (fun x : ULift (Fin 2) ↦ x.down.val) h01
    cases this
  have hcomm := hsm.comp_eq
  have hαu : α.toHom.toV u = ULift.up 0 :=
    congrFun (congrArg (fun f : leafL b ⟶ leafL' b ↦ f.toHom.toV) hcomm) (ULift.up 0)
  have hαv : α.toHom.toV v = ULift.up 1 :=
    congrFun (congrArg (fun f : leafL b ⟶ leafL' b ↦ f.toHom.toV) hcomm) (ULift.up 1)
  have hlab_u : D.labelV u = .bool b :=
    le_antisymm (by have h := α.le_labelV u; rw [hαu] at h; exact h) (m.le_labelV (ULift.up 0))
  have hlab_v : D.labelV v = .bool b :=
    le_antisymm (by have h := α.le_labelV v; rw [hαv] at h; exact h) (m.le_labelV (ULift.up 1))
  have hleaf_u : IsLeaf D u := (isLeaf_iff D u).mpr fun e he ↦ by
    have hms := α.toHom.map_src e
    rw [he, hαu] at hms
    have : (0 : ℕ) = 2 := congrArg (fun x : ULift (Fin 3) ↦ x.down.val) hms
    cases this
  have hleaf_v : IsLeaf D v := (isLeaf_iff D v).mpr fun e he ↦ by
    have hms := α.toHom.map_src e
    rw [he, hαv] at hms
    have : (1 : ℕ) = 2 := congrArg (fun x : ULift (Fin 3) ↦ x.down.val) hms
    cases this
  exact ⟨huv, hlab_u, hlab_v, hleaf_u, hleaf_v,
    pbpoStep_unique_iso hstep' (leafRule_canon_step hsm huv hlab_u hlab_v)⟩

/-- Applicability of `LEAF_b`: any two distinct `b`-labeled leaves in `D` induce a `PBPO+` step
under `leafRule b`. -/
theorem leafRule_exists_step {b : Bool} {D : LabeledGraph.{u, u} (BDDLabel X)}
    {u v : D.graph.V} (huv : u ≠ v) (hlu : D.labelV u = .bool b) (hlv : D.labelV v = .bool b)
    (hleaf_u : IsLeaf D u) (hleaf_v : IsLeaf D v) :
    ∃ (m : (leafRule b).L ⟶ D) (α : D ⟶ (leafRule b).L'),
      PBPOStep (leafRule b) m α (leafResult D u v huv) := by
  classical
  let m : (leafRule b).L ⟶ D :=
    ⟨⟨fun k ↦ if k.down.val = 0 then u else v, PEmpty.elim,
        fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
      fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [leafRule, leafL, hlu, hlv],
      fun e ↦ PEmpty.elim e⟩
  let αV : D.graph.V → ULift (Fin 3) := fun w ↦
    if w = u then ULift.up 0 else if w = v then ULift.up 1 else ULift.up 2
  let αE : D.graph.E → ULift (Fin 3) := fun e ↦
    if D.graph.tgt e = u then ULift.up 1
    else if D.graph.tgt e = v then ULift.up 2
    else ULift.up 0
  let α : D ⟶ (leafRule b).L' :=
    ⟨⟨αV, αE,
        fun e ↦ by
          have hsu : D.graph.src e ≠ u := (isLeaf_iff D u).mp hleaf_u e
          have hsv : D.graph.src e ≠ v := (isLeaf_iff D v).mp hleaf_v e
          simp only [αV, leafRule, leafL', hsu, hsv, ↓reduceIte],
        fun e ↦ by
          by_cases htu : D.graph.tgt e = u
          · simp [αV, αE, leafRule, leafL', htu]
          · by_cases htv : D.graph.tgt e = v
            · simp [αV, αE, leafRule, leafL', htv, huv.symm]
            · simp [αV, αE, leafRule, leafL', htu, htv]⟩,
      fun w ↦ by
        by_cases hwu : w = u
        · subst hwu; simp [αV, leafRule, leafL', hlu]
        · by_cases hwv : w = v
          · subst hwv; simp [αV, hwu, leafRule, leafL', hlv]
          · simp only [αV, hwu, hwv, ↓reduceIte, leafRule, leafL']; exact le_top,
      fun _ ↦ le_top⟩
  have hsm : IsStrongMatch (leafRule b).tL m α := by
    rw [LabeledGraph.isStrongMatch_iff_elements]
    refine ⟨?_, ?_, fun e₀ _ _ ↦ PEmpty.elim e₀⟩
    · ext x
      · rcases x with ⟨⟨i, hi⟩⟩
        interval_cases i
        · change αV (m.toHom.toV (ULift.up 0)) = ULift.up 0
          simp [m, αV]
        · change αV (m.toHom.toV (ULift.up 1)) = ULift.up 1
          simp [m, αV, huv.symm]
      · exact PEmpty.elim x
    · intro ⟨⟨i, hi⟩⟩ w hw
      have hval : (αV w).down.val = i := congrArg (fun a : ULift (Fin 3) ↦ a.down.val) hw
      dsimp only [αV] at hval
      interval_cases i <;>
        (by_cases hwu : w = u
         · subst hwu; simp [m] at hval ⊢
         · by_cases hwv : w = v
           · subst hwv; simp [m, hwu] at hval ⊢
           · simp [hwu, hwv] at hval)
  exact ⟨m, α, leafRule_canon_step hsm huv hlu hlv⟩

end

end LeafRule

section ElimVacuousRule

noncomputable section

variable {X : Type u}

/-- Pattern `L` of `elim-vacuous`: vertices `0=x, 1=y` (labeled `⊥`) and two parallel edges
`x -0→ y` and `x -1→ y`. -/
@[expose]
def elimVacL : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 2)
      E := ULift (Fin 2)
      src _ := ULift.up 0
      tgt _ := ULift.up 1 }
  labelV _ := ⊥
  labelE e := if e.down.val = 0 then .bool false else .bool true

/-- Source vertex of each of the 4 context edges (`c → c`, `c → x`, `c → y`, `y → c`) in
`elim-vacuous`. -/
@[expose]
def elimVacCtxSrc (k : Fin 4) : ULift.{u} (Fin 3) :=
  match k.val with
  | 0 | 1 | 2 => ULift.up 2
  | _ => ULift.up 1

/-- Target vertex of each of the 4 context edges (`c → c`, `c → x`, `c → y`, `y → c`) in
`elim-vacuous`. -/
@[expose]
def elimVacCtxTgt (k : Fin 4) : ULift.{u} (Fin 3) :=
  match k.val with
  | 0 | 3 => ULift.up 2
  | 1 => ULift.up 0
  | _ => ULift.up 1

/-- Context type `L'` of `elim-vacuous` (Remark 5): vertices `0=x` (label `.vars`), `1=y` (`⊤`),
`2=c` (`⊤`), the 2 pattern edges (`0, 1`), and the 4 `⊤`-labeled context edges
`c → c`, `c → x`, `c → y`, `y → c` (`2..5`). -/
@[expose]
def elimVacL' : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 3)
      E := ULift (Fin 6)
      src e := if h : e.down.val < 2 then ULift.up 0
        else elimVacCtxSrc ⟨e.down.val - 2, by omega⟩
      tgt e := if h : e.down.val < 2 then ULift.up 1
        else elimVacCtxTgt ⟨e.down.val - 2, by omega⟩ }
  labelV v := match v.down.val with
    | 0 => .vars
    | _ => ⊤
  labelE e := match e.down.val with
    | 0 => .bool false
    | 1 => .bool true
    | _ => ⊤

/-- Interface `K` of `elim-vacuous`: vertices `0=x, 1=y` (labeled `⊥`), no edges. -/
@[expose]
def elimVacK : LabeledGraph.{u, u} (BDDLabel X) where
  graph := ⟨ULift (Fin 2), PEmpty, PEmpty.elim, PEmpty.elim⟩
  labelV _ := ⊥
  labelE := PEmpty.elim

/-- Interface type `K'` of `elim-vacuous`: vertices `0=x` (label `⊥`, erasing `x`'s label),
`1=y` (`⊤`), `2=c` (`⊤`), and the 4 `⊤`-labeled context edges. -/
@[expose]
def elimVacK' : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 3)
      E := ULift (Fin 4)
      src e := elimVacCtxSrc e.down
      tgt e := elimVacCtxTgt e.down }
  labelV v := match v.down.val with
    | 0 => ⊥
    | _ => ⊤
  labelE _ := ⊤

/-- Replacement `R` of `elim-vacuous`: a single `⊥`-labeled vertex. -/
@[expose]
def elimVacR : LabeledGraph.{u, u} (BDDLabel X) where
  graph := DirGraph.singleVertex
  labelV _ := ⊥
  labelE := PEmpty.elim

/-- Context typing `t_L : elimVacL ⟶ elimVacL'`. -/
@[expose]
def elimVacTL : elimVacL (X := X) ⟶ elimVacL' where
  toHom :=
    ⟨fun v ↦ ULift.up ⟨v.down.val, by omega⟩,
     fun e ↦ ULift.up ⟨e.down.val, by omega⟩,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl⟩
  le_labelV _ := bot_le
  le_labelE := fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [elimVacL, elimVacL']

/-- Deletion and label-erasure morphism `l' : elimVacK' ⟶ elimVacL'`. -/
@[expose]
def elimVacL'Mor : elimVacK' (X := X) ⟶ elimVacL' where
  toHom :=
    ⟨id, fun e ↦ ULift.up ⟨e.down.val + 2, by omega⟩,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl⟩
  le_labelV := fun ⟨⟨i, hi⟩⟩ ↦ by
    interval_cases i
    · exact bot_le
    · exact le_rfl
    · exact le_rfl
  le_labelE := fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [elimVacK', elimVacL']

/-- Interface inclusion `l : elimVacK ⟶ elimVacL`. -/
@[expose]
def elimVacLMor : elimVacK (X := X) ⟶ elimVacL where
  toHom := ⟨id, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV _ := le_rfl
  le_labelE e := PEmpty.elim e

/-- Interface typing `t_K : elimVacK ⟶ elimVacK'`. -/
@[expose]
def elimVacTK : elimVacK (X := X) ⟶ elimVacK' where
  toHom := ⟨fun v ↦ ULift.up ⟨v.down.val, by omega⟩, PEmpty.elim,
    fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV _ := bot_le
  le_labelE e := PEmpty.elim e

/-- Replacement morphism `r : elimVacK ⟶ elimVacR` merging `x` and `y`. -/
@[expose]
def elimVacRMor : elimVacK (X := X) ⟶ elimVacR where
  toHom := ⟨fun _ ↦ PUnit.unit, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV _ := le_rfl
  le_labelE e := PEmpty.elim e

/-- Definition 16 (`elim-vacuous`): `PBPO+` rule removing a vacuous decision node `x` whose two
outgoing edges target the same child `y` and redirecting incoming edges of `x` to `y`. -/
@[expose]
def elimVacuousRule : PBPORule (LabeledGraph.{u, u} (BDDLabel X)) where
  L := elimVacL
  L' := elimVacL'
  K := elimVacK
  K' := elimVacK'
  R := elimVacR
  l := elimVacLMor
  r := elimVacRMor
  tL := elimVacTL
  tK := elimVacTK
  l' := elimVacL'Mor
  isPullback := by
    rw [LabeledGraph.isPullback_iff, DirGraph.isPullback_iff]
    refine ⟨⟨?_, ?_⟩, fun ⟨⟨i, hi⟩⟩ ↦ ?_, fun e ↦ PEmpty.elim e⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext v; rfl, fun _ _ ⟨h₁, _⟩ ↦ h₁, fun v₁ v₂ hv ↦ ⟨v₁, rfl, hv⟩⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext e; exact PEmpty.elim e, fun e ↦ PEmpty.elim e, fun e₁ e₂ he ↦ ?_⟩
      have hlt : e₁.down.val < 2 := e₁.down.isLt
      have heq : e₁.down.val = e₂.down.val + 2 :=
        congrArg (fun a : ULift (Fin 6) ↦ a.down.val) he
      omega
    · interval_cases i
      · exact (inf_idem _).symm
      · exact (inf_top_eq (⊥ : BDDLabel X)).symm

/-- Canonical quotient-free result of `elim-vacuous` dropping `x`, deleting `e0, e1`, and
redirecting all incoming edges of `x` to `y`. -/
@[expose]
def elimVacuousResult (D : LabeledGraph.{u, u} (BDDLabel X))
    (x y : D.graph.V) (hyx : y ≠ x) (e0 e1 : D.graph.E) :
    LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := { w : D.graph.V // w ≠ x }
      E := { e : D.graph.E // e ≠ e0 ∧ e ≠ e1 }
      src e := mergeVertex y x hyx (D.graph.src e.1)
      tgt e := mergeVertex y x hyx (D.graph.tgt e.1) }
  labelV w := D.labelV w.1
  labelE e := D.labelE e.1

/-- Every `PBPO+` step of `elimVacuousRule` matches two distinct vertices `x ≠ y` and two
parallel edges `e0, e1 : x → y` labeled `0, 1`, and yields a graph isomorphic to
`elimVacuousResult`. -/
theorem elimVacuousRule_step_iso {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    {m : (elimVacuousRule (X := X)).L ⟶ D} {α : D ⟶ (elimVacuousRule (X := X)).L'}
    (hstep : PBPOStep (elimVacuousRule (X := X)) m α D') :
    let x := m.toHom.toV (ULift.up 0)
    let y := m.toHom.toV (ULift.up 1)
    let e0 := m.toHom.toE (ULift.up 0)
    let e1 := m.toHom.toE (ULift.up 1)
    ∃ hyx : y ≠ x,
      D.graph.src e0 = x ∧ D.graph.tgt e0 = y ∧ D.labelE e0 = .bool false ∧
      D.graph.src e1 = x ∧ D.graph.tgt e1 = y ∧ D.labelE e1 = .bool true ∧
      (∀ e : D.graph.E, e ≠ e0 → e ≠ e1 → D.graph.src e ≠ x) ∧
      Nonempty (D' ≅ elimVacuousResult D x y hyx e0 e1) := by
  classical
  intro x y e0 e1
  have hstep' := hstep
  rw [pbpoStep_iff] at hstep
  obtain ⟨hsm, _, _, _, _, _, _, _, _, _⟩ := hstep
  have htL_mono : Mono (elimVacuousRule (X := X)).tL := by
    rw [LabeledGraph.mono_iff_injective]
    refine ⟨fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext
        (congrArg (fun a : ULift (Fin 3) ↦ a.down.val) h)),
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext
        (congrArg (fun a : ULift (Fin 6) ↦ a.down.val) h))⟩
  have hm_mono : Mono m := hsm.mono_match
  have hmV_inj : Function.Injective m.toHom.toV :=
    ((LabeledGraph.mono_iff_injective m).mp hm_mono).1
  have hyx : y ≠ x := fun h ↦ by
    have h10 := hmV_inj h
    have : (1 : ℕ) = 0 := congrArg (fun a : ULift (Fin 2) ↦ a.down.val) h10
    cases this
  have hsm_el := (LabeledGraph.isStrongMatch_iff_elements _ _ _).mp hsm
  have hcomm := hsm_el.1
  have hαV : ∀ i : Fin 2, α.toHom.toV (m.toHom.toV (ULift.up i)) = ULift.up ⟨i.val, by omega⟩ :=
    fun i ↦ congrFun (congrArg (fun f : elimVacL ⟶ elimVacL' ↦ f.toHom.toV) hcomm) (ULift.up i)
  have hαE : ∀ i : Fin 2, α.toHom.toE (m.toHom.toE (ULift.up i)) = ULift.up ⟨i.val, by omega⟩ :=
    fun i ↦ congrFun (congrArg (fun f : elimVacL ⟶ elimVacL' ↦ f.toHom.toE) hcomm) (ULift.up i)
  have hlab_e0 : D.labelE e0 = .bool false :=
    le_antisymm (by have h := α.le_labelE e0; rw [hαE 0] at h; exact h) (m.le_labelE (ULift.up 0))
  have hlab_e1 : D.labelE e1 = .bool true :=
    le_antisymm (by have h := α.le_labelE e1; rw [hαE 1] at h; exact h) (m.le_labelE (ULift.up 1))
  have hctx_ge : ∀ e : D.graph.E, e ≠ e0 → e ≠ e1 → 2 ≤ (α.toHom.toE e).down.val := by
    intro e h0 h1
    by_contra hlt
    have hlt2 : (α.toHom.toE e).down.val < 2 := Nat.lt_of_not_ge hlt
    let i : Fin 2 := ⟨(α.toHom.toE e).down.val, hlt2⟩
    have hαeq : α.toHom.toE e = (elimVacTL (X := X)).toHom.toE (ULift.up i) :=
      congrArg ULift.up (Fin.ext rfl)
    have heq := hsm_el.2.2 (ULift.up i) e hαeq
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · exact h0 heq
    · exact h1 heq
  have hctx_src : ∀ e : D.graph.E, e ≠ e0 → e ≠ e1 → D.graph.src e ≠ x := by
    intro e h0 h1 hsx
    have hge := hctx_ge e h0 h1
    have hms := α.toHom.map_src e
    rw [hsx, hαV 0] at hms
    have hnotlt : ¬ (α.toHom.toE e).down.val < 2 := Nat.not_lt.mpr hge
    simp only [elimVacuousRule, elimVacL', hnotlt, ↓reduceDIte] at hms
    generalize (⟨(α.toHom.toE e).down.val - 2, by omega⟩ : Fin 4) = k at hms
    rcases k with ⟨kv, hkv⟩
    interval_cases kv <;>
      (have : (0 : ℕ) = _ := congrArg (fun a : ULift (Fin 3) ↦ a.down.val) hms
       simp [elimVacCtxSrc] at this)
  let CtxE := { e : D.graph.E // e ≠ e0 ∧ e ≠ e1 }
  let GK : LabeledGraph.{u, u} (BDDLabel X) :=
    { graph := ⟨D.graph.V, CtxE, fun e ↦ D.graph.src e.1, fun e ↦ D.graph.tgt e.1⟩
      labelV v := if v = x then ⊥ else D.labelV v
      labelE e := D.labelE e.1 }
  let gL : GK ⟶ D :=
    ⟨⟨id, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun v ↦ by
        by_cases hv : v = x
        · simp only [GK, hv, ↓reduceIte]; exact bot_le
        · simp only [GK, hv, ↓reduceIte, id_eq, le_rfl],
      fun _ ↦ le_rfl⟩
  let u'E : CtxE → ULift (Fin 4) := fun e ↦
    ULift.up ⟨(α.toHom.toE e.1).down.val - 2, by
      have := hctx_ge e.1 e.2.1 e.2.2
      omega⟩
  have hu'E_l' : ∀ e : CtxE, (elimVacL'Mor (X := X)).toHom.toE (u'E e) = α.toHom.toE e.1 :=
    fun e ↦ by
      have hge := hctx_ge e.1 e.2.1 e.2.2
      apply congrArg ULift.up
      apply Fin.ext
      exact Nat.sub_add_cancel hge
  let u' : GK ⟶ (elimVacuousRule (X := X)).K' :=
    ⟨⟨α.toHom.toV, u'E,
        fun e ↦ by
          have hms := α.toHom.map_src e.1
          rw [← hu'E_l' e] at hms
          have hge : ¬ ((u'E e).down.val + 2 < 2) := by omega
          simpa only [elimVacuousRule, elimVacL', elimVacK', elimVacL'Mor, Nat.add_sub_cancel,
            hge, ↓reduceDIte] using hms,
        fun e ↦ by
          have hmt := α.toHom.map_tgt e.1
          rw [← hu'E_l' e] at hmt
          have hge : ¬ ((u'E e).down.val + 2 < 2) := by omega
          simpa only [elimVacuousRule, elimVacL', elimVacK', elimVacL'Mor, Nat.add_sub_cancel,
            hge, ↓reduceDIte] using hmt⟩,
      fun v ↦ by
        by_cases hv : v = x
        · simp only [GK, hv, ↓reduceIte]; exact bot_le
        · have hnot0 : (α.toHom.toV v).down.val ≠ 0 := fun h0 ↦ by
            have hαeq : α.toHom.toV v = (elimVacTL (X := X)).toHom.toV (ULift.up 0) :=
              congrArg ULift.up (Fin.ext h0)
            exact hv (hsm_el.2.1 (ULift.up 0) v hαeq)
          simp only [GK, hv, ↓reduceIte, elimVacuousRule, elimVacK']
          cases hval : (α.toHom.toV v).down.val with
          | zero => exact (hnot0 hval).elim
          | succ _ => exact le_top,
      fun _ ↦ le_top⟩
  let uMor : (elimVacuousRule (X := X)).K ⟶ GK :=
    ⟨⟨m.toHom.toV, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
      fun _ ↦ bot_le, fun e ↦ PEmpty.elim e⟩
  let Res := elimVacuousResult D x y hyx e0 e1
  let gR : GK ⟶ Res :=
    ⟨⟨mergeVertex y x hyx, id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun w ↦ by
        by_cases hw : w = x
        · simp only [GK, hw, ↓reduceIte]; exact bot_le
        · change (if w = x then ⊥ else D.labelV w) ≤ D.labelV (mergeVertex y x hyx w).1
          simp only [hw, ↓reduceIte, mergeVertex_ne hyx hw, le_rfl],
      fun _ ↦ le_rfl⟩
  let wR : (elimVacuousRule (X := X)).R ⟶ Res :=
    ⟨⟨fun _ ↦ ⟨y, hyx⟩, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
      fun _ ↦ bot_le, fun e ↦ PEmpty.elim e⟩
  have hcanon : PBPOStep (elimVacuousRule (X := X)) m α Res := by
    rw [pbpoStep_iff]
    refine ⟨hsm, GK, gL, u', uMor, gR, wR, ?_, ?_, ?_⟩
    · rw [LabeledGraph.isPullback_iff, DirGraph.isPullback_iff]
      refine ⟨⟨?_, ?_⟩, fun v ↦ ?_, fun _ ↦ (inf_top_eq _).symm⟩
      · rw [Types.isPullback_iff]
        refine ⟨by ext v; rfl, fun _ _ ⟨h₁, _⟩ ↦ h₁, fun v₁ v₂ hv ↦ ⟨v₁, rfl, hv⟩⟩
      · refine isPullback_subtype_pred α.toHom.toE (elimVacL'Mor (X := X)).toHom.toE
          (fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext (by
            have := congrArg (fun a : ULift (Fin 6) ↦ a.down.val) h
            simp [elimVacL'Mor] at this; omega)))
          _ (fun e ↦ ?_) u'E hu'E_l'
        constructor
        · rintro ⟨h0, h1⟩
          have hge := hctx_ge e h0 h1
          refine ⟨ULift.up ⟨(α.toHom.toE e).down.val - 2, by omega⟩, ?_⟩
          apply congrArg ULift.up
          apply Fin.ext
          exact Nat.sub_add_cancel hge
        · rintro ⟨k, hk⟩
          have hge : 2 ≤ (α.toHom.toE e).down.val := by
            rw [← hk]; dsimp [elimVacL'Mor]; omega
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [h, hαE 0] at hge; simp at hge
          · rw [h, hαE 1] at hge; simp at hge
      · by_cases hv : v = x
        · subst hv
          simp only [GK, ↓reduceIte, gL, u', elimVacuousRule, elimVacK', id_eq]
          rw [hαV 0]
          exact (inf_bot_eq _).symm
        · have hnot0 : (α.toHom.toV v).down.val ≠ 0 := fun h0 ↦ by
            have hαeq : α.toHom.toV v = (elimVacTL (X := X)).toHom.toV (ULift.up 0) :=
              congrArg ULift.up (Fin.ext h0)
            exact hv (hsm_el.2.1 (ULift.up 0) v hαeq)
          simp only [GK, hv, ↓reduceIte, gL, u', elimVacuousRule, elimVacK', id_eq]
          cases hval : (α.toHom.toV v).down.val with
          | zero => exact (hnot0 hval).elim
          | succ _ => simp only [inf_top_eq]
    · ext v
      · exact hαV v.down
      · exact PEmpty.elim v
    · rw [LabeledGraph.isPushout_iff, DirGraph.isPushout_iff]
      refine ⟨⟨?_, ?_⟩, fun ⟨w, hw⟩ ↦ ?_, fun e ↦ ?_⟩
      · refine isPushout_mergeTwo uMor.toHom.toV (elimVacRMor (X := X)).toHom.toV y x hyx
          (ULift.up 1) (ULift.up 0) rfl rfl rfl (fun _ ↦ ⟨ULift.up 0, rfl⟩)
          wR.toHom.toV fun ⟨⟨i, hi⟩⟩ ↦ ?_
        interval_cases i
        · exact mergeVertex_eq hyx
        · exact mergeVertex_ne hyx hyx
      · exact isPushout_empty_left uMor.toHom.toE (elimVacRMor (X := X)).toHom.toE
      · dsimp only [gR, wR, Res, elimVacuousResult, GK]
        apply le_antisymm
        · exact le_sup_of_le_left
            (le_iSup₂ (f := fun a (_ : mergeVertex y x hyx a = ⟨w, hw⟩) ↦
                if a = x then (⊥ : BDDLabel X) else D.labelV a) w
              (mergeVertex_ne hyx hw) |> fun h ↦ by simpa only [hw, ↓reduceIte] using h)
        · refine sup_le (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun _ _ ↦ bot_le)
          by_cases hax : a = x
          · simp only [hax, ↓reduceIte]; exact bot_le
          · rw [mergeVertex_ne hyx hax] at ha
            have haw : a = w := congrArg Subtype.val ha
            simp only [haw, hw, ↓reduceIte, le_rfl]
      · dsimp only [gR, wR, Res, elimVacuousResult, GK, id_eq]
        apply le_antisymm
        · exact le_sup_of_le_left
            (le_iSup₂ (f := fun a (_ : a = e) ↦ D.labelE a.1) e rfl)
        · exact sup_le (iSup₂_le fun a ha ↦ by rw [ha]) (iSup₂_le fun b _ ↦ PEmpty.elim b)
  exact ⟨hyx,
    (m.toHom.map_src (ULift.up 0)).symm, (m.toHom.map_tgt (ULift.up 0)).symm, hlab_e0,
    (m.toHom.map_src (ULift.up 1)).symm, (m.toHom.map_tgt (ULift.up 1)).symm, hlab_e1,
    hctx_src, pbpoStep_unique_iso hstep' hcanon⟩

/-- Applicability of `elim-vacuous` on a BDD `D`: any internal node `x` whose `0`-edge and
`1`-edge both target the same child `y` induces a `PBPO+` rewrite step under `elimVacuousRule`. -/
theorem elimVacuousRule_exists_step {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {x y : D.graph.V} {e0 e1 : D.graph.E}
    (hs0 : D.graph.src e0 = x) (ht0 : D.graph.tgt e0 = y) (hl0 : D.labelE e0 = .bool false)
    (hs1 : D.graph.src e1 = x) (ht1 : D.graph.tgt e1 = y) (hl1 : D.labelE e1 = .bool true) :
    ∃ (m : (elimVacuousRule (X := X)).L ⟶ D) (α : D ⟶ (elimVacuousRule (X := X)).L')
      (D' : LabeledGraph.{u, u} (BDDLabel X)),
      PBPOStep (elimVacuousRule (X := X)) m α D' := by
  classical
  have hxy : x ≠ y := fun h ↦ hD.no_self_loop e0 (hs0.trans (h.trans ht0.symm))
  have he01 : e0 ≠ e1 := fun h ↦ by rw [h, hl1] at hl0; cases hl0
  have hx_int : IsInternal D x := (isInternal_iff D x).mpr ⟨e0, hs0⟩
  obtain ⟨vx, hvx⟩ := hD.internal_label x hx_int
  have hno_yx : ∀ e : D.graph.E, D.graph.src e = y → D.graph.tgt e ≠ x := fun e hs ht ↦ by
    have h0 := hD.acyclic (.cons e0 hs0 ht0 (.cons e hs ht (.nil x)))
    cases h0
  have hout_x : ∀ e : D.graph.E, D.graph.src e = x → e = e0 ∨ e = e1 := fun e hs ↦ by
    obtain ⟨b, hb⟩ := hD.edge_label e
    cases b
    · exact Or.inl ((hD.internal_out x hx_int false).unique ⟨hs, hb⟩ ⟨hs0, hl0⟩)
    · exact Or.inr ((hD.internal_out x hx_int true).unique ⟨hs, hb⟩ ⟨hs1, hl1⟩)
  let m : (elimVacuousRule (X := X)).L ⟶ D :=
    ⟨⟨fun k ↦ if k.down.val = 0 then x else y,
      fun k ↦ if k.down.val = 0 then e0 else e1,
      fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [elimVacuousRule, elimVacL, hs0, hs1],
      fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [elimVacuousRule, elimVacL, ht0, ht1]⟩,
      fun _ ↦ bot_le,
      fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [elimVacuousRule, elimVacL, hl0, hl1]⟩
  let αV : D.graph.V → ULift (Fin 3) := fun w ↦
    if w = x then ULift.up 0 else if w = y then ULift.up 1 else ULift.up 2
  let αE : D.graph.E → ULift (Fin 6) := fun e ↦
    if e = e0 then ULift.up 0
    else if e = e1 then ULift.up 1
    else if D.graph.src e = y then ULift.up 5
    else if D.graph.tgt e = x then ULift.up 3
    else if D.graph.tgt e = y then ULift.up 4
    else ULift.up 2
  let α : D ⟶ (elimVacuousRule (X := X)).L' :=
    ⟨⟨αV, αE,
        fun e ↦ by
          by_cases h0 : e = e0
          · subst h0; simp [αV, αE, hs0, elimVacuousRule, elimVacL']
          · by_cases h1 : e = e1
            · subst h1; simp [αV, αE, h0, hs1, elimVacuousRule, elimVacL']
            · have hsx : D.graph.src e ≠ x := fun hs ↦ by
                rcases hout_x e hs with rfl | rfl <;> contradiction
              by_cases hsy : D.graph.src e = y
              · simp [αV, αE, h0, h1, hsy, hxy.symm, elimVacuousRule, elimVacL', elimVacCtxSrc]
              · simp only [αV, αE, h0, h1, hsx, hsy, ↓reduceIte]
                split_ifs <;> simp [elimVacuousRule, elimVacL', elimVacCtxSrc],
        fun e ↦ by
          by_cases h0 : e = e0
          · subst h0; simp [αV, αE, ht0, hxy.symm, elimVacuousRule, elimVacL']
          · by_cases h1 : e = e1
            · subst h1; simp [αV, αE, h0, ht1, hxy.symm, elimVacuousRule, elimVacL']
            · by_cases hsy : D.graph.src e = y
              · have hty : D.graph.tgt e ≠ y := fun h ↦ hD.no_self_loop e (hsy.trans h.symm)
                have htx := hno_yx e hsy
                simp [αV, αE, h0, h1, hsy, htx, hty, elimVacuousRule, elimVacL', elimVacCtxTgt]
              · simp only [αV, αE, h0, h1, hsy, ↓reduceIte]
                by_cases htx : D.graph.tgt e = x
                · simp [htx, elimVacuousRule, elimVacL', elimVacCtxTgt]
                · by_cases hty : D.graph.tgt e = y
                  · simp [hxy.symm, hty, elimVacuousRule, elimVacL', elimVacCtxTgt]
                  · simp [htx, hty, elimVacuousRule, elimVacL', elimVacCtxTgt]⟩,
      fun w ↦ by
        by_cases hwx : w = x
        · subst hwx; simp [αV, elimVacuousRule, elimVacL', hvx]
        · simp only [αV, hwx, ↓reduceIte]
          split_ifs <;> exact le_top,
      fun e ↦ by
        by_cases h0 : e = e0
        · subst h0; simp [αE, elimVacuousRule, elimVacL', hl0]
        · by_cases h1 : e = e1
          · subst h1; simp [αE, h0, elimVacuousRule, elimVacL', hl1]
          · simp only [αE, h0, h1, ↓reduceIte]
            split_ifs <;> exact le_top⟩
  have hsm : IsStrongMatch (elimVacuousRule (X := X)).tL m α := by
    rw [LabeledGraph.isStrongMatch_iff_elements]
    refine ⟨?_, ?_, ?_⟩
    · ext a
      · rcases a with ⟨⟨i, hi⟩⟩
        interval_cases i
        · change αV (m.toHom.toV (ULift.up 0)) = ULift.up 0
          simp [m, αV]
        · change αV (m.toHom.toV (ULift.up 1)) = ULift.up 1
          simp [m, αV, hxy.symm]
      · rcases a with ⟨⟨i, hi⟩⟩
        interval_cases i
        · change αE (m.toHom.toE (ULift.up 0)) = ULift.up 0
          simp [m, αE]
        · change αE (m.toHom.toE (ULift.up 1)) = ULift.up 1
          simp [m, αE, he01.symm]
    · intro ⟨⟨i, hi⟩⟩ w hw
      have hval : (αV w).down.val = i := congrArg (fun a : ULift (Fin 3) ↦ a.down.val) hw
      dsimp only [αV] at hval
      interval_cases i <;>
        (by_cases h1 : w = x
         · subst h1; simp [m] at hval ⊢
         · by_cases h2 : w = y
           · subst h2; simp [m, h1] at hval ⊢
           · simp [h1, h2] at hval)
    · intro ⟨⟨i, hi⟩⟩ e he
      have hval : (αE e).down.val = i := congrArg (fun a : ULift (Fin 6) ↦ a.down.val) he
      dsimp only [αE] at hval
      interval_cases i <;>
        (by_cases h0 : e = e0
         · subst h0; simp [m] at hval ⊢
         · by_cases h1 : e = e1
           · subst h1; simp [m, h0] at hval ⊢
           · simp only [h0, h1, ↓reduceIte] at hval
             split_ifs at hval <;> simp at hval)
  obtain ⟨D', hstep⟩ := pbpoStep_exists (elimVacuousRule (X := X)) m α hsm
  exact ⟨m, α, D', hstep⟩

end

end ElimVacuousRule

end Papers.arxiv_2301_12912
