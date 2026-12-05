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

public import Papers.arxiv_2301_12912.BDDRules
import Mathlib.Tactic.IntervalCases

/-!
# PBPO+ BDD Reduction Rules: `MERGE-ISO_{x_i}` and Full Rule System (Definition 16)

This module formalizes the `MERGE-ISO_{x_i}` (`x_i ∈ X`) rule schema and assembles the full
`|X| + 3` `PBPO+` BDD reduction system from Definition 16 of Overbeek and Endrullis,
*"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`).

## Main definitions

* `mergeIsoRule x₀`, `mergeIsoResult`: the `MERGE-ISO_{x₀}` `PBPO+` rule and its quotient-free
  canonical result.
* `bddRules`, `bddRawStep`: the full `|X| + 3` BDD reduction rule set and one-step rewrite
  relation.

## Main results

* `mergeIsoRule_step_iso`, `mergeIsoRule_exists_step`: exact characterization and applicability
  of `MERGE-ISO_{x₀}`.
* `bddRawStep_iff`: equivalence between `bddRawStep` and existential rule application over
  `bddRules`.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe u

section MergeIsoRule

noncomputable section

variable {X : Type u}

/-- Pattern `L` of `MERGE-ISO_{x₀}`: vertices `0=x, 1=y` (label `.var x₀`), `2=z, 3=u` (label
`⊥`), and four pattern edges `x -0→ z`, `x -1→ u`, `y -0→ z`, `y -1→ u`. -/
@[expose]
def mergeIsoL (x₀ : X) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 4)
      E := ULift (Fin 4)
      src e := match e.down.val with
        | 0 | 1 => ULift.up 0
        | _ => ULift.up 1
      tgt e := match e.down.val with
        | 0 | 2 => ULift.up 2
        | _ => ULift.up 3 }
  labelV v := match v.down.val with
    | 0 | 1 => .var x₀
    | _ => ⊥
  labelE e := match e.down.val with
    | 0 | 2 => .bool false
    | _ => .bool true

/-- Source vertex of each of the 9 context edges in `MERGE-ISO_{x₀}`. -/
@[expose]
def mergeIsoCtxSrc (k : Fin 9) : ULift.{u} (Fin 5) :=
  match k.val with
  | 0 | 1 | 2 | 3 | 4 => ULift.up 4
  | 5 | 6 => ULift.up 2
  | _ => ULift.up 3

/-- Target vertex of each of the 9 context edges in `MERGE-ISO_{x₀}`. -/
@[expose]
def mergeIsoCtxTgt (k : Fin 9) : ULift.{u} (Fin 5) :=
  match k.val with
  | 0 => ULift.up 4
  | 1 => ULift.up 0
  | 2 => ULift.up 1
  | 3 => ULift.up 2
  | 4 => ULift.up 3
  | 5 => ULift.up 4
  | 6 => ULift.up 3
  | 7 => ULift.up 4
  | _ => ULift.up 2

/-- Context type `L'` of `MERGE-ISO_{x₀}`: 5 vertices (`0=x, 1=y, 2=z, 3=u, 4=c`), the 4 pattern
edges (`0..3`), and the 9 `⊤`-labeled context edges (`4..12`). -/
@[expose]
def mergeIsoL' (x₀ : X) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 5)
      E := ULift (Fin 13)
      src e := if h : e.down.val < 4 then
        match e.down.val with
        | 0 | 1 => ULift.up 0
        | _ => ULift.up 1
      else mergeIsoCtxSrc ⟨e.down.val - 4, by omega⟩
      tgt e := if h : e.down.val < 4 then
        match e.down.val with
        | 0 | 2 => ULift.up 2
        | _ => ULift.up 3
      else mergeIsoCtxTgt ⟨e.down.val - 4, by omega⟩ }
  labelV v := match v.down.val with
    | 0 | 1 => .var x₀
    | _ => ⊤
  labelE e := match e.down.val with
    | 0 | 2 => .bool false
    | 1 | 3 => .bool true
    | _ => ⊤

/-- Interface `K` of `MERGE-ISO_{x₀}`: the 4 pattern vertices with no edges. -/
@[expose]
def mergeIsoK (x₀ : X) : LabeledGraph.{u, u} (BDDLabel X) where
  graph := ⟨ULift (Fin 4), PEmpty, PEmpty.elim, PEmpty.elim⟩
  labelV v := match v.down.val with
    | 0 | 1 => .var x₀
    | _ => ⊥
  labelE := PEmpty.elim

/-- Interface type `K'` of `MERGE-ISO_{x₀}`: the 5 vertices of `L'` with only the 9 context
edges. -/
@[expose]
def mergeIsoK' (x₀ : X) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 5)
      E := ULift (Fin 9)
      src e := mergeIsoCtxSrc e.down
      tgt e := mergeIsoCtxTgt e.down }
  labelV v := match v.down.val with
    | 0 | 1 => .var x₀
    | _ => ⊤
  labelE _ := ⊤

/-- Replacement `R` of `MERGE-ISO_{x₀}`: 3 vertices (`0=xy` labeled `.var x₀`, `1=z, 2=u`
labeled `⊥`) and 2 fresh outgoing edges `xy -0→ z` and `xy -1→ u`. -/
@[expose]
def mergeIsoR (x₀ : X) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := ULift (Fin 3)
      E := ULift Bool
      src _ := ULift.up 0
      tgt e := if e.down then ULift.up 2 else ULift.up 1 }
  labelV v := match v.down.val with
    | 0 => .var x₀
    | _ => ⊥
  labelE e := .bool e.down

/-- Context typing `t_L : mergeIsoL x₀ ⟶ mergeIsoL' x₀`. -/
@[expose]
def mergeIsoTL (x₀ : X) : mergeIsoL x₀ ⟶ mergeIsoL' x₀ where
  toHom :=
    ⟨fun v ↦ ULift.up ⟨v.down.val, by omega⟩,
     fun e ↦ ULift.up ⟨e.down.val, by omega⟩,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl⟩
  le_labelV := fun ⟨⟨i, hi⟩⟩ ↦ by
    interval_cases i
    · exact le_rfl
    · exact le_rfl
    · exact bot_le
    · exact bot_le
  le_labelE := fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [mergeIsoL, mergeIsoL']

/-- Deletion morphism `l' : mergeIsoK' x₀ ⟶ mergeIsoL' x₀`. -/
@[expose]
def mergeIsoL'Mor (x₀ : X) : mergeIsoK' x₀ ⟶ mergeIsoL' x₀ where
  toHom :=
    ⟨id, fun e ↦ ULift.up ⟨e.down.val + 4, by omega⟩,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl,
     fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> rfl⟩
  le_labelV _ := le_rfl
  le_labelE := fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [mergeIsoK', mergeIsoL']

/-- Interface inclusion `l : mergeIsoK x₀ ⟶ mergeIsoL x₀`. -/
@[expose]
def mergeIsoLMor (x₀ : X) : mergeIsoK x₀ ⟶ mergeIsoL x₀ where
  toHom := ⟨id, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV _ := le_rfl
  le_labelE e := PEmpty.elim e

/-- Interface typing `t_K : mergeIsoK x₀ ⟶ mergeIsoK' x₀`. -/
@[expose]
def mergeIsoTK (x₀ : X) : mergeIsoK x₀ ⟶ mergeIsoK' x₀ where
  toHom := ⟨fun v ↦ ULift.up ⟨v.down.val, by omega⟩, PEmpty.elim,
    fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV := fun ⟨⟨i, hi⟩⟩ ↦ by
    interval_cases i
    · exact le_rfl
    · exact le_rfl
    · exact bot_le
    · exact bot_le
  le_labelE e := PEmpty.elim e

/-- Replacement morphism `r : mergeIsoK x₀ ⟶ mergeIsoR x₀` merging `x, y` to `xy`. -/
@[expose]
def mergeIsoRMor (x₀ : X) : mergeIsoK x₀ ⟶ mergeIsoR x₀ where
  toHom :=
    ⟨fun v ↦ match v.down.val with
        | 0 | 1 => ULift.up 0
        | 2 => ULift.up 1
        | _ => ULift.up 2,
     PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩
  le_labelV := fun ⟨⟨i, hi⟩⟩ ↦ by interval_cases i <;> simp [mergeIsoK, mergeIsoR]
  le_labelE e := PEmpty.elim e

/-- Definition 16 (`MERGE-ISO_{x₀}`): `PBPO+` rule identifying two identically labeled internal
nodes sharing the same `0`-child and `1`-child. -/
@[expose]
def mergeIsoRule (x₀ : X) : PBPORule (LabeledGraph.{u, u} (BDDLabel X)) where
  L := mergeIsoL x₀
  L' := mergeIsoL' x₀
  K := mergeIsoK x₀
  K' := mergeIsoK' x₀
  R := mergeIsoR x₀
  l := mergeIsoLMor x₀
  r := mergeIsoRMor x₀
  tL := mergeIsoTL x₀
  tK := mergeIsoTK x₀
  l' := mergeIsoL'Mor x₀
  isPullback := by
    rw [LabeledGraph.isPullback_iff, DirGraph.isPullback_iff]
    refine ⟨⟨?_, ?_⟩, fun ⟨⟨i, hi⟩⟩ ↦ ?_, fun e ↦ PEmpty.elim e⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext v; rfl, fun _ _ ⟨h₁, _⟩ ↦ h₁, fun v₁ v₂ hv ↦ ⟨v₁, rfl, hv⟩⟩
    · rw [Types.isPullback_iff]
      refine ⟨by ext e; exact PEmpty.elim e, fun e ↦ PEmpty.elim e, fun e₁ e₂ he ↦ ?_⟩
      have hlt : e₁.down.val < 4 := e₁.down.isLt
      have heq : e₁.down.val = e₂.down.val + 4 :=
        congrArg (fun a : ULift (Fin 13) ↦ a.down.val) he
      omega
    · interval_cases i
      · exact (inf_idem _).symm
      · exact (inf_idem _).symm
      · exact (inf_top_eq (⊥ : BDDLabel X)).symm
      · exact (inf_top_eq (⊥ : BDDLabel X)).symm

/-- Canonical quotient-free result of `MERGE-ISO_{x₀}` merging `y` into `x` and replacing the
four pattern edges `ex0, ex1, ey0, ey1` with two fresh outgoing edges from `x` to `z` and `u`. -/
@[expose]
def mergeIsoResult (D : LabeledGraph.{u, u} (BDDLabel X))
    (x y z u : D.graph.V) (hxy : x ≠ y) (hzy : z ≠ y) (huy : u ≠ y)
    (ex0 ex1 ey0 ey1 : D.graph.E) : LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := { w : D.graph.V // w ≠ y }
      E := { e : D.graph.E // e ≠ ex0 ∧ e ≠ ex1 ∧ e ≠ ey0 ∧ e ≠ ey1 } ⊕ ULift Bool
      src e := match e with
        | .inl e' => mergeVertex x y hxy (D.graph.src e'.1)
        | .inr _ => ⟨x, hxy⟩
      tgt e := match e with
        | .inl e' => mergeVertex x y hxy (D.graph.tgt e'.1)
        | .inr b => if b.down then ⟨u, huy⟩ else ⟨z, hzy⟩ }
  labelV w := D.labelV w.1
  labelE e := match e with
    | .inl e' => D.labelE e'.1
    | .inr b => .bool b.down

/-- Every `PBPO+` step of `mergeIsoRule x₀` matches four distinct vertices `x, y, z, u` and four
distinct edges `ex0, ex1, ey0, ey1`, and yields a graph isomorphic to `mergeIsoResult`. -/
theorem mergeIsoRule_step_iso {x₀ : X} {D D' : LabeledGraph.{u, u} (BDDLabel X)}
    {m : (mergeIsoRule x₀).L ⟶ D} {α : D ⟶ (mergeIsoRule x₀).L'}
    (hstep : PBPOStep (mergeIsoRule x₀) m α D') :
    let x := m.toHom.toV (ULift.up 0)
    let y := m.toHom.toV (ULift.up 1)
    let z := m.toHom.toV (ULift.up 2)
    let u := m.toHom.toV (ULift.up 3)
    let ex0 := m.toHom.toE (ULift.up 0)
    let ex1 := m.toHom.toE (ULift.up 1)
    let ey0 := m.toHom.toE (ULift.up 2)
    let ey1 := m.toHom.toE (ULift.up 3)
    ∃ (hxy : x ≠ y) (hzy : z ≠ y) (huy : u ≠ y),
      x ≠ z ∧ x ≠ u ∧ z ≠ u ∧
      D.labelV x = .var x₀ ∧ D.labelV y = .var x₀ ∧
      D.graph.src ex0 = x ∧ D.graph.tgt ex0 = z ∧ D.labelE ex0 = .bool false ∧
      D.graph.src ex1 = x ∧ D.graph.tgt ex1 = u ∧ D.labelE ex1 = .bool true ∧
      D.graph.src ey0 = y ∧ D.graph.tgt ey0 = z ∧ D.labelE ey0 = .bool false ∧
      D.graph.src ey1 = y ∧ D.graph.tgt ey1 = u ∧ D.labelE ey1 = .bool true ∧
      (∀ e : D.graph.E, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 →
        D.graph.src e ≠ x ∧ D.graph.src e ≠ y) ∧
      Nonempty (D' ≅ mergeIsoResult D x y z u hxy hzy huy ex0 ex1 ey0 ey1) := by
  classical
  intro x y z u ex0 ex1 ey0 ey1
  have hstep' := hstep
  rw [pbpoStep_iff] at hstep
  obtain ⟨hsm, _, _, _, _, _, _, _, _, _⟩ := hstep
  have htL_mono : Mono (mergeIsoRule x₀).tL := by
    rw [LabeledGraph.mono_iff_injective]
    refine ⟨fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext
        (congrArg (fun a : ULift (Fin 5) ↦ a.down.val) h)),
      fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext
        (congrArg (fun a : ULift (Fin 13) ↦ a.down.val) h))⟩
  have hm_mono : Mono m := hsm.mono_match
  obtain ⟨hmV_inj, _⟩ := (LabeledGraph.mono_iff_injective m).mp hm_mono
  have hneqV : ∀ i j : Fin 4, i ≠ j → m.toHom.toV (ULift.up i) ≠ m.toHom.toV (ULift.up j) :=
    fun i j hij h ↦ hij (congrArg ULift.down (hmV_inj h))
  have hxy : x ≠ y := hneqV 0 1 (by decide)
  have hzy : z ≠ y := hneqV 2 1 (by decide)
  have huy : u ≠ y := hneqV 3 1 (by decide)
  have hxz : x ≠ z := hneqV 0 2 (by decide)
  have hxu : x ≠ u := hneqV 0 3 (by decide)
  have hzu : z ≠ u := hneqV 2 3 (by decide)
  have hsm_el := (LabeledGraph.isStrongMatch_iff_elements _ _ _).mp hsm
  have hcomm := hsm_el.1
  have hαV : ∀ i : Fin 4, α.toHom.toV (m.toHom.toV (ULift.up i)) = ULift.up ⟨i.val, by omega⟩ :=
    fun i ↦ congrFun (congrArg (fun f : mergeIsoL x₀ ⟶ mergeIsoL' x₀ ↦ f.toHom.toV) hcomm)
      (ULift.up i)
  have hαE : ∀ i : Fin 4, α.toHom.toE (m.toHom.toE (ULift.up i)) = ULift.up ⟨i.val, by omega⟩ :=
    fun i ↦ congrFun (congrArg (fun f : mergeIsoL x₀ ⟶ mergeIsoL' x₀ ↦ f.toHom.toE) hcomm)
      (ULift.up i)
  have hlab_x : D.labelV x = .var x₀ :=
    le_antisymm (by have h := α.le_labelV x; rw [hαV 0] at h; exact h) (m.le_labelV (ULift.up 0))
  have hlab_y : D.labelV y = .var x₀ :=
    le_antisymm (by have h := α.le_labelV y; rw [hαV 1] at h; exact h) (m.le_labelV (ULift.up 1))
  have hlab_ex0 : D.labelE ex0 = .bool false :=
    le_antisymm (by have h := α.le_labelE ex0; rw [hαE 0] at h; exact h) (m.le_labelE (ULift.up 0))
  have hlab_ex1 : D.labelE ex1 = .bool true :=
    le_antisymm (by have h := α.le_labelE ex1; rw [hαE 1] at h; exact h) (m.le_labelE (ULift.up 1))
  have hlab_ey0 : D.labelE ey0 = .bool false :=
    le_antisymm (by have h := α.le_labelE ey0; rw [hαE 2] at h; exact h) (m.le_labelE (ULift.up 2))
  have hlab_ey1 : D.labelE ey1 = .bool true :=
    le_antisymm (by have h := α.le_labelE ey1; rw [hαE 3] at h; exact h) (m.le_labelE (ULift.up 3))
  have hctx_ge : ∀ e : D.graph.E, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 →
      4 ≤ (α.toHom.toE e).down.val := by
    intro e h0 h1 h2 h3
    by_contra hlt
    have hlt4 : (α.toHom.toE e).down.val < 4 := Nat.lt_of_not_ge hlt
    let i : Fin 4 := ⟨(α.toHom.toE e).down.val, hlt4⟩
    have hαeq : α.toHom.toE e = (mergeIsoTL x₀).toHom.toE (ULift.up i) :=
      congrArg ULift.up (Fin.ext rfl)
    have heq := hsm_el.2.2 (ULift.up i) e hαeq
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · exact h0 heq
    · exact h1 heq
    · exact h2 heq
    · exact h3 heq
  have hctx_src : ∀ e : D.graph.E, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 →
      D.graph.src e ≠ x ∧ D.graph.src e ≠ y := by
    intro e h0 h1 h2 h3
    have hge := hctx_ge e h0 h1 h2 h3
    have hms := α.toHom.map_src e
    have hnot01 : ((mergeIsoL' x₀).graph.src (α.toHom.toE e)).down.val ≠ 0 ∧
        ((mergeIsoL' x₀).graph.src (α.toHom.toE e)).down.val ≠ 1 := by
      have hnotlt : ¬ (α.toHom.toE e).down.val < 4 := Nat.not_lt.mpr hge
      simp only [mergeIsoRule, mergeIsoL', hnotlt, ↓reduceDIte]
      generalize (⟨(α.toHom.toE e).down.val - 4, by omega⟩ : Fin 9) = k
      rcases k with ⟨kv, hkv⟩
      interval_cases kv <;> simp [mergeIsoCtxSrc]
    constructor
    · intro hsx
      rw [hsx, hαV 0] at hms
      exact hnot01.1 (congrArg (fun a : ULift (Fin 5) ↦ a.down.val) hms.symm)
    · intro hsy
      rw [hsy, hαV 1] at hms
      exact hnot01.2 (congrArg (fun a : ULift (Fin 5) ↦ a.down.val) hms.symm)
  let CtxE := { e : D.graph.E // e ≠ ex0 ∧ e ≠ ex1 ∧ e ≠ ey0 ∧ e ≠ ey1 }
  let GK : LabeledGraph.{u, u} (BDDLabel X) :=
    { graph := ⟨D.graph.V, CtxE, fun e ↦ D.graph.src e.1, fun e ↦ D.graph.tgt e.1⟩
      labelV := D.labelV
      labelE e := D.labelE e.1 }
  let gL : GK ⟶ D :=
    ⟨⟨id, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let u'E : CtxE → ULift (Fin 9) := fun e ↦
    ULift.up ⟨(α.toHom.toE e.1).down.val - 4, by
      have := hctx_ge e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
      omega⟩
  have hu'E_l' : ∀ e : CtxE, (mergeIsoL'Mor x₀).toHom.toE (u'E e) = α.toHom.toE e.1 := fun e ↦ by
    have hge := hctx_ge e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    apply congrArg ULift.up
    apply Fin.ext
    exact Nat.sub_add_cancel hge
  let u' : GK ⟶ (mergeIsoRule x₀).K' :=
    ⟨⟨α.toHom.toV, u'E,
        fun e ↦ by
          have hms := α.toHom.map_src e.1
          rw [← hu'E_l' e] at hms
          have hge : ¬ ((u'E e).down.val + 4 < 4) := by omega
          simpa only [mergeIsoRule, mergeIsoL', mergeIsoK', mergeIsoL'Mor, Nat.add_sub_cancel,
            hge, ↓reduceDIte] using hms,
        fun e ↦ by
          have hmt := α.toHom.map_tgt e.1
          rw [← hu'E_l' e] at hmt
          have hge : ¬ ((u'E e).down.val + 4 < 4) := by omega
          simpa only [mergeIsoRule, mergeIsoL', mergeIsoK', mergeIsoL'Mor, Nat.add_sub_cancel,
            hge, ↓reduceDIte] using hmt⟩,
      fun v ↦ α.le_labelV v,
      fun _ ↦ le_top⟩
  let uMor : (mergeIsoRule x₀).K ⟶ GK :=
    ⟨⟨m.toHom.toV, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩,
      fun v ↦ m.le_labelV v, fun e ↦ PEmpty.elim e⟩
  let Res := mergeIsoResult D x y z u hxy hzy huy ex0 ex1 ey0 ey1
  let gR : GK ⟶ Res :=
    ⟨⟨mergeVertex x y hxy, Sum.inl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun w ↦ by
        by_cases hw : w = y
        · subst hw
          change D.labelV y ≤ D.labelV (mergeVertex x y hxy y).1
          rw [mergeVertex_eq, hlab_x, hlab_y]
        · change D.labelV w ≤ D.labelV (mergeVertex x y hxy w).1
          rw [mergeVertex_ne hxy hw],
      fun _ ↦ le_rfl⟩
  let wR : (mergeIsoRule x₀).R ⟶ Res :=
    ⟨⟨fun k ↦ match k.down.val with
        | 0 => ⟨x, hxy⟩
        | 1 => ⟨z, hzy⟩
        | _ => ⟨u, huy⟩,
      Sum.inr,
      fun _ ↦ rfl,
      fun ⟨b⟩ ↦ by cases b <;> rfl⟩,
      fun ⟨⟨i, hi⟩⟩ ↦ by
        interval_cases i
        · change BDDLabel.var x₀ ≤ D.labelV x
          rw [hlab_x]
        · exact bot_le
        · exact bot_le,
      fun _ ↦ le_rfl⟩
  have hcanon : PBPOStep (mergeIsoRule x₀) m α Res := by
    rw [pbpoStep_iff]
    refine ⟨hsm, GK, gL, u', uMor, gR, wR, ?_, ?_, ?_⟩
    · rw [LabeledGraph.isPullback_iff, DirGraph.isPullback_iff]
      refine ⟨⟨?_, ?_⟩, fun v ↦ ?_, fun _ ↦ (inf_top_eq _).symm⟩
      · rw [Types.isPullback_iff]
        refine ⟨by ext v; rfl, fun _ _ ⟨h₁, _⟩ ↦ h₁, fun v₁ v₂ hv ↦ ⟨v₁, rfl, hv⟩⟩
      · refine isPullback_subtype_pred α.toHom.toE (mergeIsoL'Mor x₀).toHom.toE
          (fun ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ h ↦ congrArg ULift.up (Fin.ext (by
            have := congrArg (fun a : ULift (Fin 13) ↦ a.down.val) h
            simp [mergeIsoL'Mor] at this; omega)))
          _ (fun e ↦ ?_) u'E hu'E_l'
        constructor
        · rintro ⟨h0, h1, h2, h3⟩
          have hge := hctx_ge e h0 h1 h2 h3
          refine ⟨ULift.up ⟨(α.toHom.toE e).down.val - 4, by omega⟩, ?_⟩
          apply congrArg ULift.up
          apply Fin.ext
          exact Nat.sub_add_cancel hge
        · rintro ⟨k, hk⟩
          have hge : 4 ≤ (α.toHom.toE e).down.val := by
            rw [← hk]; dsimp [mergeIsoL'Mor]; omega
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [h, hαE 0] at hge; simp at hge
          · rw [h, hαE 1] at hge; simp at hge
          · rw [h, hαE 2] at hge; simp at hge
          · rw [h, hαE 3] at hge; simp at hge
      · have hle := α.le_labelV v
        exact (inf_eq_left.mpr hle).symm
    · ext v
      · exact hαV v.down
      · exact PEmpty.elim v
    · rw [LabeledGraph.isPushout_iff, DirGraph.isPushout_iff]
      refine ⟨⟨?_, ?_⟩, fun ⟨w, hw⟩ ↦ ?_, fun e ↦ ?_⟩
      · refine isPushout_mergeTwo uMor.toHom.toV (mergeIsoRMor x₀).toHom.toV x y hxy
          (ULift.up 0) (ULift.up 1) rfl rfl rfl
          (fun ⟨⟨i, hi⟩⟩ ↦ by
            interval_cases i
            · exact ⟨ULift.up 0, rfl⟩
            · exact ⟨ULift.up 2, rfl⟩
            · exact ⟨ULift.up 3, rfl⟩)
          wR.toHom.toV fun ⟨⟨i, hi⟩⟩ ↦ ?_
        interval_cases i
        · exact mergeVertex_ne hxy hxy
        · exact mergeVertex_eq hxy
        · exact mergeVertex_ne hxy hzy
        · exact mergeVertex_ne hxy huy
      · exact isPushout_empty_sum uMor.toHom.toE (mergeIsoRMor x₀).toHom.toE
      · dsimp only [gR, wR, Res, mergeIsoResult, GK]
        apply le_antisymm
        · exact le_sup_of_le_left
            (le_iSup₂ (f := fun a (_ : mergeVertex x y hxy a = ⟨w, hw⟩) ↦ D.labelV a) w
              (mergeVertex_ne hxy hw))
        · refine sup_le (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun ⟨⟨i, hi⟩⟩ hy ↦ ?_)
          · by_cases hay : a = y
            · subst hay
              rw [mergeVertex_eq] at ha
              have hwx : x = w := congrArg Subtype.val ha
              rw [← hwx, hlab_x, hlab_y]
            · rw [mergeVertex_ne hxy hay] at ha
              have haw : a = w := congrArg Subtype.val ha
              rw [haw]
          · interval_cases i
            · have hxw : x = w := congrArg Subtype.val hy
              rw [← hxw, hlab_x]
              exact le_rfl
            · exact bot_le
            · exact bot_le
      · dsimp only [gR, wR, Res, mergeIsoResult, GK]
        cases e with
        | inl e' =>
          apply le_antisymm
          · exact le_sup_of_le_left
              (le_iSup₂ (f := fun a (_ : Sum.inl a = Sum.inl e') ↦ D.labelE a.1) e' rfl)
          · exact sup_le
              (iSup₂_le fun a ha ↦ by cases ha; exact le_rfl)
              (iSup₂_le fun b hb ↦ by cases hb)
        | inr b =>
          apply le_antisymm
          · exact le_sup_of_le_right
              (le_iSup₂ (f := fun a (_ : Sum.inr a = Sum.inr b) ↦ BDDLabel.bool a.down) b rfl)
          · exact sup_le
              (iSup₂_le fun a ha ↦ by cases ha)
              (iSup₂_le fun a ha ↦ by cases ha; exact le_rfl)
  exact ⟨hxy, hzy, huy, hxz, hxu, hzu, hlab_x, hlab_y,
    (m.toHom.map_src (ULift.up 0)).symm, (m.toHom.map_tgt (ULift.up 0)).symm, hlab_ex0,
    (m.toHom.map_src (ULift.up 1)).symm, (m.toHom.map_tgt (ULift.up 1)).symm, hlab_ex1,
    (m.toHom.map_src (ULift.up 2)).symm, (m.toHom.map_tgt (ULift.up 2)).symm, hlab_ey0,
    (m.toHom.map_src (ULift.up 3)).symm, (m.toHom.map_tgt (ULift.up 3)).symm, hlab_ey1,
    hctx_src, pbpoStep_unique_iso hstep' hcanon⟩

/-- Applicability of `MERGE-ISO_{x₀}` on a BDD `D`: given two distinct `x₀`-labeled internal
nodes `x ≠ y` sharing distinct `0`- and `1`-children `z ≠ u`, `mergeIsoRule x₀` induces a `PBPO+`
rewrite step from `D`. -/
theorem mergeIsoRule_exists_step {x₀ : X} {D : LabeledGraph.{u, u} (BDDLabel X)}
    (hD : IsBDD D) {x y z u : D.graph.V} (hxy : x ≠ y) (hzu : z ≠ u)
    (hlx : D.labelV x = .var x₀) (hly : D.labelV y = .var x₀)
    {ex0 ex1 ey0 ey1 : D.graph.E}
    (hsx0 : D.graph.src ex0 = x) (htx0 : D.graph.tgt ex0 = z) (hlx0 : D.labelE ex0 = .bool false)
    (hsx1 : D.graph.src ex1 = x) (htx1 : D.graph.tgt ex1 = u) (hlx1 : D.labelE ex1 = .bool true)
    (hsy0 : D.graph.src ey0 = y) (hty0 : D.graph.tgt ey0 = z) (hly0 : D.labelE ey0 = .bool false)
    (hsy1 : D.graph.src ey1 = y) (hty1 : D.graph.tgt ey1 = u) (hly1 : D.labelE ey1 = .bool true) :
    ∃ (m : (mergeIsoRule x₀).L ⟶ D) (α : D ⟶ (mergeIsoRule x₀).L')
      (D' : LabeledGraph.{u, u} (BDDLabel X)),
      PBPOStep (mergeIsoRule x₀) m α D' := by
  classical
  have hxz : x ≠ z := fun h ↦ hD.no_self_loop ex0 (hsx0.trans (h.trans htx0.symm))
  have hxu : x ≠ u := fun h ↦ hD.no_self_loop ex1 (hsx1.trans (h.trans htx1.symm))
  have hyz : y ≠ z := fun h ↦ hD.no_self_loop ey0 (hsy0.trans (h.trans hty0.symm))
  have hyu : y ≠ u := fun h ↦ hD.no_self_loop ey1 (hsy1.trans (h.trans hty1.symm))
  have hno_zx : ∀ e : D.graph.E, D.graph.src e = z → D.graph.tgt e ≠ x := fun e hs ht ↦ by
    have h0 := hD.acyclic (.cons ex0 hsx0 htx0 (.cons e hs ht (.nil x)))
    cases h0
  have hno_zy : ∀ e : D.graph.E, D.graph.src e = z → D.graph.tgt e ≠ y := fun e hs ht ↦ by
    have h0 := hD.acyclic (.cons ey0 hsy0 hty0 (.cons e hs ht (.nil y)))
    cases h0
  have hno_ux : ∀ e : D.graph.E, D.graph.src e = u → D.graph.tgt e ≠ x := fun e hs ht ↦ by
    have h0 := hD.acyclic (.cons ex1 hsx1 htx1 (.cons e hs ht (.nil x)))
    cases h0
  have hno_uy : ∀ e : D.graph.E, D.graph.src e = u → D.graph.tgt e ≠ y := fun e hs ht ↦ by
    have h0 := hD.acyclic (.cons ey1 hsy1 hty1 (.cons e hs ht (.nil y)))
    cases h0
  let mV : ULift (Fin 4) → D.graph.V := fun k ↦ match k.down.val with
    | 0 => x | 1 => y | 2 => z | _ => u
  let mE : ULift (Fin 4) → D.graph.E := fun k ↦ match k.down.val with
    | 0 => ex0 | 1 => ex1 | 2 => ey0 | _ => ey1
  let m : mergeIsoL x₀ ⟶ D :=
    ⟨⟨mV, mE,
        fun ⟨⟨i, hi⟩⟩ ↦ by
          interval_cases i <;> simp [mergeIsoL, mV, mE, hsx0, hsx1, hsy0, hsy1],
        fun ⟨⟨i, hi⟩⟩ ↦ by
          interval_cases i <;> simp [mergeIsoL, mV, mE, htx0, htx1, hty0, hty1]⟩,
      fun ⟨⟨i, hi⟩⟩ ↦ by
        interval_cases i
        · change BDDLabel.var x₀ ≤ D.labelV x; rw [hlx]
        · change BDDLabel.var x₀ ≤ D.labelV y; rw [hly]
        · exact bot_le
        · exact bot_le,
      fun ⟨⟨i, hi⟩⟩ ↦ by
        interval_cases i <;> simp [mergeIsoL, mE, hlx0, hlx1, hly0, hly1]⟩
  let αV : D.graph.V → ULift (Fin 5) := fun w ↦
    if w = x then ULift.up 0
    else if w = y then ULift.up 1
    else if w = z then ULift.up 2
    else if w = u then ULift.up 3
    else ULift.up 4
  have hαV_x : αV x = ULift.up 0 := by simp [αV]
  have hαV_y : αV y = ULift.up 1 := by simp [αV, hxy.symm]
  have hαV_z : αV z = ULift.up 2 := by simp [αV, hxz.symm, hyz.symm]
  have hαV_u : αV u = ULift.up 3 := by simp [αV, hxu.symm, hyu.symm, hzu.symm]
  have hαV_c : ∀ w, w ≠ x → w ≠ y → w ≠ z → w ≠ u → αV w = ULift.up 4 :=
    fun w hx hy hz hu ↦ by simp [αV, hx, hy, hz, hu]
  let αE : D.graph.E → ULift (Fin 13) := fun e ↦
    if e = ex0 then ULift.up 0
    else if e = ex1 then ULift.up 1
    else if e = ey0 then ULift.up 2
    else if e = ey1 then ULift.up 3
    else if D.graph.src e = z then
      if D.graph.tgt e = u then ULift.up 10 else ULift.up 9
    else if D.graph.src e = u then
      if D.graph.tgt e = z then ULift.up 12 else ULift.up 11
    else if D.graph.tgt e = x then ULift.up 5
    else if D.graph.tgt e = y then ULift.up 6
    else if D.graph.tgt e = z then ULift.up 7
    else if D.graph.tgt e = u then ULift.up 8
    else ULift.up 4
  have hx_int : IsInternal D x := (isInternal_iff D x).mpr ⟨ex0, hsx0⟩
  have hy_int : IsInternal D y := (isInternal_iff D y).mpr ⟨ey0, hsy0⟩
  have hout_x : ∀ e : D.graph.E, D.graph.src e = x → e = ex0 ∨ e = ex1 := fun e hs ↦ by
    obtain ⟨b, hb⟩ := hD.edge_label e
    cases b
    · exact Or.inl ((hD.internal_out x hx_int false).unique ⟨hs, hb⟩ ⟨hsx0, hlx0⟩)
    · exact Or.inr ((hD.internal_out x hx_int true).unique ⟨hs, hb⟩ ⟨hsx1, hlx1⟩)
  have hout_y : ∀ e : D.graph.E, D.graph.src e = y → e = ey0 ∨ e = ey1 := fun e hs ↦ by
    obtain ⟨b, hb⟩ := hD.edge_label e
    cases b
    · exact Or.inl ((hD.internal_out y hy_int false).unique ⟨hs, hb⟩ ⟨hsy0, hly0⟩)
    · exact Or.inr ((hD.internal_out y hy_int true).unique ⟨hs, hb⟩ ⟨hsy1, hly1⟩)
  have hex01 : ex0 ≠ ex1 := fun h ↦ by rw [h, hlx1] at hlx0; cases hlx0
  have hex0y0 : ex0 ≠ ey0 := fun h ↦ hxy (by rw [← hsx0, h, hsy0])
  have hex0y1 : ex0 ≠ ey1 := fun h ↦ hxy (by rw [← hsx0, h, hsy1])
  have hex1y0 : ex1 ≠ ey0 := fun h ↦ hxy (by rw [← hsx1, h, hsy0])
  have hex1y1 : ex1 ≠ ey1 := fun h ↦ hxy (by rw [← hsx1, h, hsy1])
  have hey01 : ey0 ≠ ey1 := fun h ↦ by rw [h, hly1] at hly0; cases hly0
  have hαE_0 : αE ex0 = ULift.up 0 := by simp [αE]
  have hαE_1 : αE ex1 = ULift.up 1 := by simp [αE, hex01.symm]
  have hαE_2 : αE ey0 = ULift.up 2 := by simp [αE, hex0y0.symm, hex1y0.symm]
  have hαE_3 : αE ey1 = ULift.up 3 := by simp [αE, hex0y1.symm, hex1y1.symm, hey01.symm]
  have hαE_ge4 : ∀ e, e ≠ ex0 → e ≠ ex1 → e ≠ ey0 → e ≠ ey1 → 4 ≤ (αE e).down.val := by
    intro e h0 h1 h2 h3
    simp only [αE, h0, h1, h2, h3, ↓reduceIte]
    split_ifs <;> simp
  have hmap_src : ∀ e : D.graph.E, αV (D.graph.src e) = (mergeIsoL' x₀).graph.src (αE e) := by
    intro e
    by_cases h0 : e = ex0
    · subst h0; rw [hsx0, hαV_x, hαE_0]; rfl
    · by_cases h1 : e = ex1
      · subst h1; rw [hsx1, hαV_x, hαE_1]; rfl
      · by_cases h2 : e = ey0
        · subst h2; rw [hsy0, hαV_y, hαE_2]; rfl
        · by_cases h3 : e = ey1
          · subst h3; rw [hsy1, hαV_y, hαE_3]; rfl
          · have hsx : D.graph.src e ≠ x := fun hs ↦ by
              rcases hout_x e hs with rfl | rfl <;> contradiction
            have hsy : D.graph.src e ≠ y := fun hs ↦ by
              rcases hout_y e hs with rfl | rfl <;> contradiction
            by_cases hsz : D.graph.src e = z
            · rw [hsz, hαV_z]
              by_cases htu : D.graph.tgt e = u
              · have hE : αE e = ULift.up 10 := by
                  simp only [αE, h0, h1, h2, h3, hsz, htu, ↓reduceIte]
                rw [hE]; rfl
              · have hE : αE e = ULift.up 9 := by
                  simp only [αE, h0, h1, h2, h3, hsz, htu, ↓reduceIte]
                rw [hE]; rfl
            · by_cases hsu : D.graph.src e = u
              · rw [hsu, hαV_u]
                by_cases htz : D.graph.tgt e = z
                · have hE : αE e = ULift.up 12 := by
                    simp only [αE, h0, h1, h2, h3, hsu, hzu.symm, htz, ↓reduceIte]
                  rw [hE]; rfl
                · have hE : αE e = ULift.up 11 := by
                    simp only [αE, h0, h1, h2, h3, hsu, hzu.symm, htz, ↓reduceIte]
                  rw [hE]; rfl
              · rw [hαV_c _ hsx hsy hsz hsu]
                simp only [αE, h0, h1, h2, h3, hsz, hsu, ↓reduceIte]
                split_ifs <;> rfl
  have hmap_tgt : ∀ e : D.graph.E, αV (D.graph.tgt e) = (mergeIsoL' x₀).graph.tgt (αE e) := by
    intro e
    by_cases h0 : e = ex0
    · subst h0; rw [htx0, hαV_z, hαE_0]; rfl
    · by_cases h1 : e = ex1
      · subst h1; rw [htx1, hαV_u, hαE_1]; rfl
      · by_cases h2 : e = ey0
        · subst h2; rw [hty0, hαV_z, hαE_2]; rfl
        · by_cases h3 : e = ey1
          · subst h3; rw [hty1, hαV_u, hαE_3]; rfl
          · by_cases hsz : D.graph.src e = z
            · have htz : D.graph.tgt e ≠ z := fun h ↦ hD.no_self_loop e (hsz.trans h.symm)
              have htx := hno_zx e hsz
              have hty := hno_zy e hsz
              by_cases htu : D.graph.tgt e = u
              · have hE : αE e = ULift.up 10 := by
                  simp only [αE, h0, h1, h2, h3, hsz, htu, ↓reduceIte]
                rw [htu, hαV_u, hE]; rfl
              · have hE : αE e = ULift.up 9 := by
                  simp only [αE, h0, h1, h2, h3, hsz, htu, ↓reduceIte]
                rw [hαV_c _ htx hty htz htu, hE]; rfl
            · by_cases hsu : D.graph.src e = u
              · have htu : D.graph.tgt e ≠ u := fun h ↦ hD.no_self_loop e (hsu.trans h.symm)
                have htx := hno_ux e hsu
                have hty := hno_uy e hsu
                by_cases htz : D.graph.tgt e = z
                · have hE : αE e = ULift.up 12 := by
                    simp only [αE, h0, h1, h2, h3, hsu, hzu.symm, htz, ↓reduceIte]
                  rw [htz, hαV_z, hE]; rfl
                · have hE : αE e = ULift.up 11 := by
                    simp only [αE, h0, h1, h2, h3, hsu, hzu.symm, htz, ↓reduceIte]
                  rw [hαV_c _ htx hty htz htu, hE]; rfl
              · by_cases htx : D.graph.tgt e = x
                · have hE : αE e = ULift.up 5 := by
                    simp only [αE, h0, h1, h2, h3, hsz, hsu, htx, ↓reduceIte]
                  rw [htx, hαV_x, hE]; rfl
                · by_cases hty : D.graph.tgt e = y
                  · have hE : αE e = ULift.up 6 := by
                      simp only [αE, h0, h1, h2, h3, hsz, hsu, hty, hxy.symm, ↓reduceIte]
                    rw [hty, hαV_y, hE]; rfl
                  · by_cases htz : D.graph.tgt e = z
                    · have hE : αE e = ULift.up 7 := by
                        simp only [αE, h0, h1, h2, h3, hsz, hsu, htz, hxz.symm, hyz.symm,
                          ↓reduceIte]
                      rw [htz, hαV_z, hE]; rfl
                    · by_cases htu : D.graph.tgt e = u
                      · have hE : αE e = ULift.up 8 := by
                          simp only [αE, h0, h1, h2, h3, hsz, hsu, htu, hxu.symm, hyu.symm,
                            hzu.symm, ↓reduceIte]
                        rw [htu, hαV_u, hE]; rfl
                      · have hE : αE e = ULift.up 4 := by
                          simp only [αE, h0, h1, h2, h3, hsz, hsu, htx, hty, htz, htu,
                            ↓reduceIte]
                        rw [hαV_c _ htx hty htz htu, hE]; rfl
  have hleV : ∀ w : D.graph.V, D.labelV w ≤ (mergeIsoL' x₀).labelV (αV w) := by
    intro w
    by_cases hwx : w = x
    · subst hwx; rw [hαV_x, hlx]; exact le_rfl
    · by_cases hwy : w = y
      · subst hwy; rw [hαV_y, hly]; exact le_rfl
      · by_cases hwz : w = z
        · subst hwz; rw [hαV_z]; exact le_top
        · by_cases hwu : w = u
          · subst hwu; rw [hαV_u]; exact le_top
          · rw [hαV_c w hwx hwy hwz hwu]; exact le_top
  have hleE : ∀ e : D.graph.E, D.labelE e ≤ (mergeIsoL' x₀).labelE (αE e) := by
    intro e
    by_cases h0 : e = ex0
    · subst h0; rw [hαE_0, hlx0]; exact le_rfl
    · by_cases h1 : e = ex1
      · subst h1; rw [hαE_1, hlx1]; exact le_rfl
      · by_cases h2 : e = ey0
        · subst h2; rw [hαE_2, hly0]; exact le_rfl
        · by_cases h3 : e = ey1
          · subst h3; rw [hαE_3, hly1]; exact le_rfl
          · have hge := hαE_ge4 e h0 h1 h2 h3
            change D.labelE e ≤
              match (αE e).down.val with
              | 0 | 2 => BDDLabel.bool false
              | 1 | 3 => BDDLabel.bool true
              | _ => ⊤
            generalize (αE e).down.val = k at hge ⊢
            match k with
            | 0 | 1 | 2 | 3 => omega
            | _ + 4 => exact le_top
  let α : D ⟶ mergeIsoL' x₀ := ⟨⟨αV, αE, hmap_src, hmap_tgt⟩, hleV, hleE⟩
  have hsm : IsStrongMatch (mergeIsoRule x₀).tL m α := by
    refine (LabeledGraph.isStrongMatch_iff_elements (mergeIsoTL x₀) m α).mpr ⟨?_, ?_, ?_⟩
    · ext a
      · rcases a with ⟨⟨i, hi⟩⟩
        interval_cases i
        · exact hαV_x
        · exact hαV_y
        · exact hαV_z
        · exact hαV_u
      · rcases a with ⟨⟨i, hi⟩⟩
        interval_cases i
        · exact hαE_0
        · exact hαE_1
        · exact hαE_2
        · exact hαE_3
    · intro ⟨⟨i, hi⟩⟩ w hw
      have hval : (αV w).down.val = i := congrArg (fun a : ULift (Fin 5) ↦ a.down.val) hw
      by_cases h1 : w = x
      · rw [h1, hαV_x] at hval; change 0 = i at hval; subst hval; exact h1
      · by_cases h2 : w = y
        · rw [h2, hαV_y] at hval; change 1 = i at hval; subst hval; exact h2
        · by_cases h3 : w = z
          · rw [h3, hαV_z] at hval; change 2 = i at hval; subst hval; exact h3
          · by_cases h4 : w = u
            · rw [h4, hαV_u] at hval; change 3 = i at hval; subst hval; exact h4
            · rw [hαV_c w h1 h2 h3 h4] at hval; change 4 = i at hval; omega
    · intro ⟨⟨i, hi⟩⟩ e he
      have hval : (αE e).down.val = i := congrArg (fun a : ULift (Fin 13) ↦ a.down.val) he
      by_cases h0 : e = ex0
      · rw [h0, hαE_0] at hval; change 0 = i at hval; subst hval; exact h0
      · by_cases h1 : e = ex1
        · rw [h1, hαE_1] at hval; change 1 = i at hval; subst hval; exact h1
        · by_cases h2 : e = ey0
          · rw [h2, hαE_2] at hval; change 2 = i at hval; subst hval; exact h2
          · by_cases h3 : e = ey1
            · rw [h3, hαE_3] at hval; change 3 = i at hval; subst hval; exact h3
            · have hge := hαE_ge4 e h0 h1 h2 h3; omega
  obtain ⟨D', hstep⟩ := pbpoStep_exists (mergeIsoRule x₀) m α hsm
  exact ⟨m, α, D', hstep⟩

end

end MergeIsoRule

section BDDRuleSystem

variable (X : Type u)

/-- Definition 16: the set of `|X| + 3` `PBPO+` BDD reduction rules (`LEAF_0`, `LEAF_1`,
`MERGE-ISO_{x_i}` for `x_i ∈ X`, and `elim-vacuous`). -/
def bddRules : Set (PBPORule (LabeledGraph.{u, u} (BDDLabel X))) :=
  { ρ | (∃ b : Bool, ρ = leafRule b) ∨ (∃ x : X, ρ = mergeIsoRule x) ∨ ρ = elimVacuousRule }

/-- One-step `PBPO+` reduction relation induced by the BDD reduction rules of Definition 16. -/
def bddRawStep (D D' : LabeledGraph.{u, u} (BDDLabel X)) : Prop :=
  (∃ (b : Bool) (m : (leafRule b).L ⟶ D) (α : D ⟶ (leafRule b).L'),
    PBPOStep (leafRule b) m α D') ∨
  (∃ (x : X) (m : (mergeIsoRule x).L ⟶ D) (α : D ⟶ (mergeIsoRule x).L'),
    PBPOStep (mergeIsoRule x) m α D') ∨
  (∃ (m : (elimVacuousRule (X := X)).L ⟶ D) (α : D ⟶ (elimVacuousRule (X := X)).L'),
    PBPOStep (elimVacuousRule (X := X)) m α D')

/-- Explicit case disjunction characterizing `bddRawStep`. -/
theorem bddRawStep_cases_iff {D D' : LabeledGraph.{u, u} (BDDLabel X)} :
    bddRawStep X D D' ↔
      (∃ (b : Bool) (m : (leafRule b).L ⟶ D) (α : D ⟶ (leafRule b).L'),
        PBPOStep (leafRule b) m α D') ∨
      (∃ (x : X) (m : (mergeIsoRule x).L ⟶ D) (α : D ⟶ (mergeIsoRule x).L'),
        PBPOStep (mergeIsoRule x) m α D') ∨
      (∃ (m : (elimVacuousRule (X := X)).L ⟶ D) (α : D ⟶ (elimVacuousRule (X := X)).L'),
        PBPOStep (elimVacuousRule (X := X)) m α D') :=
  Iff.rfl

/-- Characterization of `bddRawStep` in terms of membership in `bddRules`. -/
theorem bddRawStep_iff {D D' : LabeledGraph.{u, u} (BDDLabel X)} :
    bddRawStep X D D' ↔
      ∃ ρ ∈ bddRules X, ∃ (m : ρ.L ⟶ D) (α : D ⟶ ρ.L'), PBPOStep ρ m α D' := by
  constructor
  · rintro (⟨b, m, α, h⟩ | ⟨x, m, α, h⟩ | ⟨m, α, h⟩)
    · exact ⟨leafRule b, Or.inl ⟨b, rfl⟩, m, α, h⟩
    · exact ⟨mergeIsoRule x, Or.inr (Or.inl ⟨x, rfl⟩), m, α, h⟩
    · exact ⟨elimVacuousRule, Or.inr (Or.inr rfl), m, α, h⟩
  · rintro ⟨ρ, (⟨b, rfl⟩ | ⟨x, rfl⟩ | rfl), m, α, h⟩
    · exact Or.inl ⟨b, m, α, h⟩
    · exact Or.inr (Or.inl ⟨x, m, α, h⟩)
    · exact Or.inr (Or.inr ⟨m, α, h⟩)

end BDDRuleSystem

end Papers.arxiv_2301_12912
