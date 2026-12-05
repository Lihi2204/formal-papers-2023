module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Multiple-inheritance hazards
   in dependently-typed algebraic hierarchies", arXiv:2306.00617,
   https://arxiv.org/abs/2306.00617. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Logic.Relation

import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.List.Nodup

/-!
# Record-Inheritance Calculus, $\iota$-Confluence, and Structure $\eta$-Reduction

Formal syntax and operational semantics of single-constructor record/structure terms with
$\iota$-reduction (projection of constructor) and structure $\eta$-reduction, adapted from
Eric Wieser, *"Multiple-inheritance hazards in dependently-typed algebraic hierarchies"*
(`arXiv:2306.00617`, §§2–4).

## Main definitions

* `InheritanceDAG`: A well-founded directed acyclic graph of algebraic structures equipped with
  monotonic primitive field lists.
* `DAGPath`: Directed inheritance paths in an `InheritanceDAG`.
* `RecordLayout`: Choice of optional preferred parent (`to_base` subobject field) per class,
  unifying flat (`RecordLayout.flat`, §2.1) and nested (§2.2) structure encodings.
* `RecordLayout.SubtreeConvex`: Order-convexity of preferred subtrees in `H`.
* `RecordTerm`: Record/structure terms built from free variables, concrete atoms, constructors,
  preferred-parent projections, and primitive-field projections.
* `IotaStep`, `IotaRed`, `IotaEqv`: Projection-of-constructor ($\iota$) reduction and
  convertibility without structure $\eta$-reduction.
* `EtaStep`, `IotaEtaEqv`: Structure $\eta$-reduction (§4.1) and $\iota\eta$-convertibility.

## Main results

* `terminating_iotaStep`: $\iota$-reduction is strongly normalizing (`Relation.Terminating`).
* `locallyConfluent_iotaStep`, `confluent_iotaStep`, `churchRosser_iotaStep`: $\iota$-reduction
  is confluent and Church–Rosser (proved via `Cslib.Foundations.Relation.Confluence`).
* `iotaEqv_normal_eq`, `not_iotaEqv_of_normal_not_mk`: Distinct $\iota$-normal forms (in
  particular, a normal projection chain and any constructor term) are not $\iota$-convertible.
-/

public section

namespace Papers.arxiv_2306_00617

universe u v w

/-! ### Inheritance DAGs and directed paths -/

/-- A directed acyclic inheritance hierarchy of structure classes `V` with primitive fields `F`.
Every inheritance chain `u → v → ⋯` terminates (`acyclic`), and each derived class carries all
primitive fields of its direct bases (`fields_mono`). -/
structure InheritanceDAG (V : Type u) (F : Type v) where
  /-- Direct inheritance relation: `edge u v` means class `u` directly extends class `v`. -/
  edge : V → V → Prop
  /-- Acyclicity expressed as termination of direct inheritance chains. -/
  acyclic : Relation.Terminating edge
  /-- Ordered duplicate-free list of primitive fields belonging to each class. -/
  fields : V → List F
  /-- Primitive field lists contain no duplicates. -/
  fields_nodup : ∀ u, (fields u).Nodup
  /-- Derived classes possess every primitive field of their direct parent classes. -/
  fields_mono : ∀ {u v}, edge u v → ∀ f, f ∈ fields v → f ∈ fields u

/-- Directed paths in an inheritance hierarchy `H`. -/
inductive DAGPath {V : Type u} {F : Type v} (H : InheritanceDAG V F) : V → V → Type u
  /-- Empty path at a class `u`. -/
  | nil {u : V} : DAGPath H u u
  /-- Appending a direct inheritance edge `v → w` to a path `u →* v`. -/
  | cons {u v w : V} : DAGPath H u v → H.edge v w → DAGPath H u w

namespace DAGPath

variable {V : Type u} {F : Type v} {H : InheritanceDAG V F}

/-- Concatenation of two directed inheritance paths. -/
@[expose]
def comp {u v : V} (p : DAGPath H u v) : {w : V} → DAGPath H v w → DAGPath H u w
  | _, .nil => p
  | _, .cons q e => .cons (comp p q) e

/-- Single-edge path. -/
@[expose]
def single {u v : V} (e : H.edge u v) : DAGPath H u v :=
  .cons .nil e

@[simp]
theorem comp_nil {u v : V} (p : DAGPath H u v) : p.comp .nil = p := rfl

@[simp]
theorem comp_cons {u v w z : V} (p : DAGPath H u v) (q : DAGPath H v w) (e : H.edge w z) :
    p.comp (.cons q e) = .cons (p.comp q) e := rfl

/-- Reachability along `H.edge` witnessed by a directed path. -/
theorem toReflTransGen {u v : V} : DAGPath H u v → Relation.ReflTransGen H.edge u v
  | .nil => .refl
  | .cons p e => .tail p.toReflTransGen e

/-- Length of a directed path. -/
@[expose]
def length {u : V} : {v : V} → DAGPath H u v → ℕ
  | _, .nil => 0
  | _, .cons p _ => p.length + 1

@[simp]
theorem length_nil {u : V} : (DAGPath.nil (H := H) (u := u)).length = 0 := rfl

@[simp]
theorem length_cons {u v w : V} (p : DAGPath H u v) (e : H.edge v w) :
    (p.cons e).length = p.length + 1 := rfl

end DAGPath

namespace InheritanceDAG

variable {V : Type u} {F : Type v} (H : InheritanceDAG V F)

/-- Reachability `u →* v` in the inheritance DAG `H`. -/
abbrev Reachable (u v : V) : Prop :=
  Relation.ReflTransGen H.edge u v

/-- Reachability is reflexive. -/
theorem reachable_rfl {u : V} : H.Reachable u u :=
  Relation.ReflTransGen.refl

/-- Every direct edge gives reachability. -/
theorem reachable_of_edge {u v : V} (h : H.edge u v) : H.Reachable u v :=
  Relation.ReflTransGen.single h

/-- Reachability is transitive. -/
theorem reachable_trans {u v w : V} (huv : H.Reachable u v) (hvw : H.Reachable v w) :
    H.Reachable u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Primitive fields are monotonic along arbitrary inheritance chains. -/
theorem fields_reachable {u v : V} (h : H.Reachable u v) {f : F} (hf : f ∈ H.fields v) :
    f ∈ H.fields u := by
  induction h with
  | refl => exact hf
  | @tail b c _ hbc ih => exact ih (H.fields_mono hbc f hf)

/-- Acyclicity prevents any class from reaching itself via a non-empty path. -/
theorem not_transGen_self (u : V) : ¬ Relation.TransGen H.edge u u :=
  (H.acyclic.to_acyclic).irrefl u

/-- No direct self-loop exists in an inheritance DAG. -/
theorem not_edge_self (u : V) : ¬ H.edge u u :=
  fun h ↦ H.not_transGen_self u (.single h)

/-- Reachability in an inheritance DAG is antisymmetric. -/
theorem eq_of_reachable_of_reachable {u v : V} (huv : H.Reachable u v) (hvu : H.Reachable v u) :
    u = v := by
  by_contra hne
  have h1 : Relation.TransGen H.edge u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm hne)
  have h2 : Relation.TransGen H.edge v u :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hne
  exact H.not_transGen_self u (h1.trans h2)

/-- Every reachable pair is witnessed by a `DAGPath`. -/
theorem exists_path_of_reachable {u v : V} (h : H.Reachable u v) : Nonempty (DAGPath H u v) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨p⟩
    exact ⟨.cons p hbc⟩

end InheritanceDAG

/-! ### Record layouts (unifying flat and nested inheritance) -/

/-- A record layout for an inheritance DAG `H`, assigning each class `v` at most one preferred
parent `prefParent v` embedded directly as a subobject field. Setting `prefParent := fun _ ↦ none`
yields the flat encoding (§2.1); choosing a spanning tree yields a nested encoding (§2.2). -/
structure RecordLayout {V : Type u} {F : Type v} (H : InheritanceDAG V F) where
  /-- Optional preferred parent stored as a direct subobject field. -/
  prefParent : V → Option V
  /-- Every preferred parent must be a direct base class in `H`. -/
  prefParent_edge : ∀ {u p}, prefParent u = some p → H.edge u p

namespace RecordLayout

variable {V : Type u} {F : Type v} {H : InheritanceDAG V F}

/-- The flat record layout (§2.1): no subobject fields, all primitive fields copied directly. -/
@[expose]
def flat (H : InheritanceDAG V F) : RecordLayout H where
  prefParent := fun _ ↦ none
  prefParent_edge h := nomatch h

/-- One-step preferred-parent relation `u →_T p`. -/
@[expose]
def PrefStep (L : RecordLayout H) (u p : V) : Prop :=
  L.prefParent u = some p

/-- Reachability along preferred-parent projections `u →_T* v`. -/
abbrev PrefReachable (L : RecordLayout H) (u v : V) : Prop :=
  Relation.ReflTransGen L.PrefStep u v

/-- Preferred reachability implies DAG reachability. -/
theorem reachable_of_prefReachable (L : RecordLayout H) {u v : V} (h : L.PrefReachable u v) :
    H.Reachable u v := by
  induction h with
  | refl => exact H.reachable_rfl
  | @tail b c _ hbc ih => exact ih.trans (H.reachable_of_edge (L.prefParent_edge hbc))

/-- Preferred reachability is reflexive. -/
theorem prefReachable_rfl (L : RecordLayout H) {u : V} : L.PrefReachable u u :=
  Relation.ReflTransGen.refl

/-- Preferred reachability is transitive. -/
theorem prefReachable_trans (L : RecordLayout H) {u v w : V}
    (huv : L.PrefReachable u v) (hvw : L.PrefReachable v w) : L.PrefReachable u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Head case analysis for `PrefReachable`: `u = v`, or `u`'s preferred parent reaches `v`. -/
theorem prefReachable_iff (L : RecordLayout H) {u v : V} :
    L.PrefReachable u v ↔
      u = v ∨ ∃ p, L.prefParent u = some p ∧ L.PrefReachable p v := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨p, hp, hpv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, hpv⟩
  · rintro (rfl | ⟨p, hp, hpv⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hp hpv

/-- If `L.PrefReachable u v` and `u ≠ v`, then `u` has a preferred parent reaching `v`. -/
theorem prefReachable_of_ne (L : RecordLayout H) {u v : V} (huv : L.PrefReachable u v)
    (hne : u ≠ v) : ∃ p, L.prefParent u = some p ∧ L.PrefReachable p v :=
  (L.prefReachable_iff.mp huv).resolve_left hne

/-- Computable decidability of `L.PrefReachable u v` by well-founded recursion on `H.acyclic`. -/
@[expose]
def decPrefReachable [DecidableEq V] (L : RecordLayout H) (u v : V) :
    Decidable (L.PrefReachable u v) :=
  H.acyclic.fix (C := fun u ↦ Decidable (L.PrefReachable u v))
    (fun u ih ↦
      if huv : u = v then
        isTrue (huv ▸ L.prefReachable_rfl)
      else
        match hp : L.prefParent u with
        | none =>
          isFalse fun h ↦ by
            rcases L.prefReachable_of_ne h huv with ⟨p, hpu, _⟩
            rw [hp] at hpu
            cases hpu
        | some p =>
          match ih p (L.prefParent_edge hp) with
          | isTrue hpv => isTrue (Relation.ReflTransGen.head hp hpv)
          | isFalse hnpv =>
            isFalse fun h ↦ by
              rcases L.prefReachable_of_ne h huv with ⟨p', hp', hp'v⟩
              rw [hp] at hp'
              cases Option.some.inj hp'
              exact hnpv hp'v)
    u

/-- In the flat layout, preferred reachability reduces to equality. -/
theorem prefReachable_flat_iff {u v : V} :
    (RecordLayout.flat H).PrefReachable u v ↔ u = v := by
  rw [prefReachable_iff]
  simp [flat]

/-- Primitive fields stored directly on class `u` (those not already carried by `prefParent u`). -/
@[expose]
def extraFields [DecidableEq F] (L : RecordLayout H) (u : V) : List F :=
  match L.prefParent u with
  | none => H.fields u
  | some p => (H.fields u).filter fun f ↦ decide (f ∉ H.fields p)

/-- Every extra field of `u` belongs to `H.fields u`. -/
theorem mem_fields_of_mem_extraFields [DecidableEq F] (L : RecordLayout H) {u : V} {f : F}
    (hf : f ∈ L.extraFields u) : f ∈ H.fields u := by
  unfold extraFields at hf
  cases hp : L.prefParent u with
  | none => simpa [hp] using hf
  | some p =>
    simp only [hp, List.mem_filter] at hf
    exact hf.1

/-- `extraFields u` has no duplicates. -/
theorem extraFields_nodup [DecidableEq F] (L : RecordLayout H) (u : V) :
    (L.extraFields u).Nodup := by
  unfold extraFields
  cases hp : L.prefParent u with
  | none => exact H.fields_nodup u
  | some p => exact (H.fields_nodup u).filter _

/-- Characterization of membership in `extraFields u` when `u` has a preferred parent `p`. -/
theorem mem_extraFields_of_some [DecidableEq F] (L : RecordLayout H) {u p : V}
    (hp : L.prefParent u = some p) {f : F} :
    f ∈ L.extraFields u ↔ f ∈ H.fields u ∧ f ∉ H.fields p := by
  simp [extraFields, hp]

/-- Characterization of `extraFields u` when `u` has no preferred parent. -/
@[simp]
theorem extraFields_of_none [DecidableEq F] (L : RecordLayout H) {u : V}
    (hp : L.prefParent u = none) : L.extraFields u = H.fields u := by
  simp [extraFields, hp]

/-- Order-convexity of preferred subtrees: whenever `u →* w →* z` in `H` and `z` lies on `u`'s
preferred chain, `z` must also lie on `w`'s preferred chain. This is the exact necessary and
sufficient condition for $\iota$-coherence without structure $\eta$-reduction. -/
@[expose]
def SubtreeConvex (L : RecordLayout H) : Prop :=
  ∀ u w z : V, H.Reachable u w → H.Reachable w z → L.PrefReachable u z → L.PrefReachable w z

/-- The flat layout is trivially `SubtreeConvex` on every inheritance DAG. -/
theorem subtreeConvex_flat : (RecordLayout.flat H).SubtreeConvex := by
  intro u w z huw hwz huz
  rw [prefReachable_flat_iff] at huz ⊢
  subst huz
  exact (H.eq_of_reachable_of_reachable huw hwz).symm

/-- A spanning in-arborescence of `H` rooted at `r`: every vertex reaches `r` along preferred
edges, and `r` itself has no preferred parent. -/
@[expose]
def IsSpanningTree (L : RecordLayout H) (r : V) : Prop :=
  L.prefParent r = none ∧ ∀ u : V, L.PrefReachable u r

end RecordLayout

/-! ### Record terms, $\iota$-reduction, Confluence, and $\eta$-reduction -/

/-- Record/structure terms for an inheritance hierarchy with classes `V`, fields `F`, and
variable/atom names `X`. -/
inductive RecordTerm (V : Type u) (F : Type v) (X : Type w) : Type (max u v w)
  /-- Free instance variable `x` of class `v` (e.g. an abstract `[iR : Ring R]`). -/
  | var (x : X) (v : V)
  /-- Concrete primitive field value (e.g. `Int.add`, `Int.zero`). -/
  | atom (a : X) (f : F)
  /-- Structure constructor `mk v parent extra` assembling class `v`. -/
  | mk (v : V) (parent : Option (RecordTerm V F X)) (extra : List (F × RecordTerm V F X))
  /-- Subobject projection `t.to_parent` out of class `v`. -/
  | projParent (v : V) (t : RecordTerm V F X)
  /-- Primitive field projection `t.f` directly out of class `v`. -/
  | projField (v : V) (f : F) (t : RecordTerm V F X)

/-- Lookup of a field value in a constructor's extra-field association list. -/
@[expose]
def lookupField {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    (f : F) : List (F × RecordTerm V F X) → Option (RecordTerm V F X)
  | [] => none
  | (g, t) :: rest => if f = g then some t else lookupField f rest

@[simp]
theorem lookupField_nil {V : Type u} {F : Type v} {X : Type w} [DecidableEq F] (f : F) :
    lookupField (V := V) (X := X) f [] = none := rfl

@[simp]
theorem lookupField_cons {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    (f g : F) (t : RecordTerm V F X) (rest : List (F × RecordTerm V F X)) :
    lookupField f ((g, t) :: rest) = if f = g then some t else lookupField f rest := rfl

/-- Looking up `f` in an append splits into a hit in the prefix or a lookup in the suffix. -/
theorem lookupField_append {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    (f : F) (l₁ l₂ : List (F × RecordTerm V F X)) :
    lookupField f (l₁ ++ l₂) =
      match lookupField f l₁ with
      | some t => some t
      | none => lookupField f l₂ := by
  induction l₁ with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨g, t⟩
    by_cases hfg : f = g
    · simp [hfg]
    · simp [hfg, ih]

/-- Looking up `f` in a proof-carrying mapped list returns the mapped term at `f`. -/
theorem lookupField_pmap {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {p : F → Prop} (l : List F) (hl : ∀ g ∈ l, p g)
    (h : (g : F) → p g → RecordTerm V F X) {f : F} (hf : f ∈ l) :
    lookupField f (l.pmap (fun g hg ↦ (g, h g hg)) hl) = some (h f (hl f hf)) := by
  induction l with
  | nil => cases hf
  | cons g tl ih =>
    simp only [List.pmap, lookupField_cons]
    by_cases hfg : f = g
    · subst hfg; simp
    · simp only [hfg, ↓reduceIte]
      rcases List.mem_cons.mp hf with rfl | htl
      · exact (hfg rfl).elim
      · exact ih (fun x hx ↦ hl x (List.mem_cons_of_mem g hx)) htl

/-- Structural size of a record term, used to prove strong normalization of $\iota$-reduction. -/
def termSize {V : Type u} {F : Type v} {X : Type w} : RecordTerm V F X → ℕ
  | .var _ _ => 1
  | .atom _ _ => 1
  | .mk _ p es =>
    1 + (match p with | none => 0 | some t => termSize t) + listTermSize es
  | .projParent _ t => 1 + termSize t
  | .projField _ _ t => 1 + termSize t
where
  /-- Sum of term sizes across an extra-field association list. -/
  listTermSize : List (F × RecordTerm V F X) → ℕ
    | [] => 0
    | (_, t) :: rest => termSize t + listTermSize rest

private theorem termSize_mk {V : Type u} {F : Type v} {X : Type w} (v : V)
    (p : Option (RecordTerm V F X)) (es : List (F × RecordTerm V F X)) :
    termSize (.mk v p es) =
      1 + (match p with | none => 0 | some t => termSize t) + termSize.listTermSize es := by
  rw [termSize.eq_def]; rfl

private theorem termSize_projParent {V : Type u} {F : Type v} {X : Type w} (v : V)
    (t : RecordTerm V F X) : termSize (.projParent v t) = 1 + termSize t := by
  rw [termSize.eq_def]

private theorem termSize_projField {V : Type u} {F : Type v} {X : Type w} (v : V) (f : F)
    (t : RecordTerm V F X) : termSize (.projField v f t) = 1 + termSize t := by
  rw [termSize.eq_def]

private theorem listTermSize_append {V : Type u} {F : Type v} {X : Type w}
    (l₁ l₂ : List (F × RecordTerm V F X)) :
    termSize.listTermSize (l₁ ++ l₂) = termSize.listTermSize l₁ + termSize.listTermSize l₂ := by
  induction l₁ with
  | nil => simp [termSize.listTermSize]
  | cons hd tl ih =>
    rcases hd with ⟨_, t⟩
    simp [termSize.listTermSize, ih, Nat.add_assoc]

private theorem termSize_le_listTermSize_of_lookup {V : Type u} {F : Type v} {X : Type w}
    [DecidableEq F] {f : F} {es : List (F × RecordTerm V F X)} {t : RecordTerm V F X}
    (h : lookupField f es = some t) : termSize t ≤ termSize.listTermSize es := by
  induction es with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨g, u⟩
    simp only [lookupField_cons] at h
    by_cases hfg : f = g
    · simp only [hfg, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [termSize.listTermSize]
    · simp only [hfg, ↓reduceIte] at h
      have htl := ih h
      simp only [termSize.listTermSize]
      omega

/-- One-step $\iota$-reduction (projection of constructor) without structure $\eta$-reduction. -/
inductive IotaStep {V : Type u} {F : Type v} {X : Type w} [DecidableEq F] :
    RecordTerm V F X → RecordTerm V F X → Prop
  /-- Projecting the preferred parent of a constructor reduces to its stored parent term. -/
  | projParentMk {v : V} {p : RecordTerm V F X} {es : List (F × RecordTerm V F X)} :
      IotaStep (.projParent v (.mk v (some p) es)) p
  /-- Projecting a primitive field of a constructor reduces to its stored field term. -/
  | projFieldMk {v : V} {f : F} {p : Option (RecordTerm V F X)}
      {es : List (F × RecordTerm V F X)} {t : RecordTerm V F X} :
      lookupField f es = some t → IotaStep (.projField v f (.mk v p es)) t
  /-- Congruence inside the preferred-parent argument of `mk`. -/
  | mkParent {v : V} {p p' : RecordTerm V F X} {es : List (F × RecordTerm V F X)} :
      IotaStep p p' → IotaStep (.mk v (some p) es) (.mk v (some p') es)
  /-- Congruence inside an extra-field argument of `mk`. -/
  | mkExtra {v : V} {p : Option (RecordTerm V F X)}
      {pre post : List (F × RecordTerm V F X)} {f : F} {t t' : RecordTerm V F X} :
      IotaStep t t' →
      IotaStep (.mk v p (pre ++ (f, t) :: post)) (.mk v p (pre ++ (f, t') :: post))
  /-- Congruence under `projParent`. -/
  | projParentCong {v : V} {t t' : RecordTerm V F X} :
      IotaStep t t' → IotaStep (.projParent v t) (.projParent v t')
  /-- Congruence under `projField`. -/
  | projFieldCong {v : V} {f : F} {t t' : RecordTerm V F X} :
      IotaStep t t' → IotaStep (.projField v f t) (.projField v f t')

/-- Multi-step $\iota$-reduction (`ReflTransGen IotaStep`). -/
@[expose]
def IotaRed {V : Type u} {F : Type v} {X : Type w} [DecidableEq F] :
    RecordTerm V F X → RecordTerm V F X → Prop :=
  Relation.ReflTransGen IotaStep

/-- $\iota$-convertibility (`EqvGen IotaStep`), modeling definitional equality without structure
$\eta$-reduction (e.g. Lean 3 / Coq without primitive projections). -/
@[expose]
def IotaEqv {V : Type u} {F : Type v} {X : Type w} [DecidableEq F] :
    RecordTerm V F X → RecordTerm V F X → Prop :=
  Relation.EqvGen IotaStep

section IotaMetatheory

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]

/-- Every $\iota$-reduction step strictly decreases `termSize`. -/
theorem termSize_lt_of_iotaStep {t t' : RecordTerm V F X} (h : IotaStep t t') :
    termSize t' < termSize t := by
  induction h with
  | projParentMk =>
    rw [termSize_projParent, termSize_mk]
    dsimp only
    omega
  | @projFieldMk _ _ p _ _ hl =>
    have hle := termSize_le_listTermSize_of_lookup hl
    rw [termSize_projField, termSize_mk]
    cases p <;> dsimp only <;> omega
  | mkParent _ ih =>
    rw [termSize_mk, termSize_mk]
    dsimp only
    omega
  | @mkExtra _ p _ _ _ _ _ _ ih =>
    rw [termSize_mk, termSize_mk, listTermSize_append, listTermSize_append]
    simp only [termSize.listTermSize]
    cases p <;> dsimp only <;> omega
  | projParentCong _ ih =>
    rw [termSize_projParent, termSize_projParent]
    omega
  | projFieldCong _ ih =>
    rw [termSize_projField, termSize_projField]
    omega

/-- $\iota$-reduction is strongly normalizing (`Relation.Terminating`). -/
theorem terminating_iotaStep : Relation.Terminating (IotaStep (V := V) (F := F) (X := X)) := by
  refine Subrelation.wf (r := InvImage (· < ·) termSize) ?_ (InvImage.wf termSize Nat.lt_wfRel.wf)
  intro a b h
  exact termSize_lt_of_iotaStep h

/-- Congruence of `IotaRed` in the parent field of `mk`. -/
theorem iotaRed_mkParent {v : V} {p p' : RecordTerm V F X}
    {es : List (F × RecordTerm V F X)} (h : IotaRed p p') :
    IotaRed (.mk v (some p) es) (.mk v (some p') es) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.mkParent hstep)

/-- Congruence of `IotaRed` in an extra field of `mk`. -/
theorem iotaRed_mkExtra {v : V} {p : Option (RecordTerm V F X)}
    {pre post : List (F × RecordTerm V F X)} {f : F} {t t' : RecordTerm V F X}
    (h : IotaRed t t') :
    IotaRed (.mk v p (pre ++ (f, t) :: post)) (.mk v p (pre ++ (f, t') :: post)) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.mkExtra hstep)

/-- Congruence of `IotaRed` across a pointwise-reducing extra-field list. -/
theorem iotaRed_mkExtras {v : V} {p : Option (RecordTerm V F X)}
    {es₁ es₂ : List (F × RecordTerm V F X)}
    (h : List.Forall₂ (fun a b ↦ a.1 = b.1 ∧ IotaRed a.2 b.2) es₁ es₂) :
    IotaRed (.mk v p es₁) (.mk v p es₂) := by
  suffices ∀ pre : List (F × RecordTerm V F X),
      IotaRed (.mk v p (pre ++ es₁)) (.mk v p (pre ++ es₂)) by
    simpa using this []
  induction h with
  | nil => intro pre; exact .refl
  | @cons a b l₁ l₂ hab _ ih =>
    intro pre
    rcases a with ⟨f₁, t₁⟩
    rcases b with ⟨f₂, t₂⟩
    rcases hab with ⟨rfl, ht⟩
    have hstep1 : IotaRed (.mk v p (pre ++ (f₁, t₁) :: l₁)) (.mk v p (pre ++ (f₁, t₂) :: l₁)) :=
      iotaRed_mkExtra ht
    have hstep2 : IotaRed (.mk v p ((pre ++ [(f₁, t₂)]) ++ l₁))
        (.mk v p ((pre ++ [(f₁, t₂)]) ++ l₂)) := ih (pre ++ [(f₁, t₂)])
    simp only [List.append_assoc, List.singleton_append] at hstep2
    exact hstep1.trans hstep2

/-- Congruence of `IotaRed` under `projParent`. -/
theorem iotaRed_projParent {v : V} {t t' : RecordTerm V F X} (h : IotaRed t t') :
    IotaRed (.projParent v t) (.projParent v t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.projParentCong hstep)

/-- Congruence of `IotaRed` under `projField`. -/
theorem iotaRed_projField {v : V} {f : F} {t t' : RecordTerm V F X} (h : IotaRed t t') :
    IotaRed (.projField v f t) (.projField v f t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.projFieldCong hstep)

private theorem list_split_two_eq {α : Type*} {pre₁ post₁ pre₂ post₂ : List α} {a b : α}
    (h : pre₁ ++ a :: post₁ = pre₂ ++ b :: post₂) :
    (pre₁ = pre₂ ∧ a = b ∧ post₁ = post₂) ∨
    (∃ mid, pre₂ = pre₁ ++ a :: mid ∧ post₁ = mid ++ b :: post₂) ∨
    (∃ mid, pre₁ = pre₂ ++ b :: mid ∧ post₂ = mid ++ a :: post₁) := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1, h.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨xs, rfl, rfl⟩)
  | cons x xs ih =>
    cases pre₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨xs, rfl, rfl⟩)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨mid, by simp, rfl⟩)
      · exact Or.inr (Or.inr ⟨mid, by simp, rfl⟩)

private theorem iotaStep_join_mkExtra_mkExtra {v : V} {p : Option (RecordTerm V F X)}
    {pre₁ post₁ pre₂ post₂ : List (F × RecordTerm V F X)} {f₁ f₂ : F}
    {t₁ t₁' t₂ t₂' : RecordTerm V F X}
    (heq : pre₁ ++ (f₁, t₁) :: post₁ = pre₂ ++ (f₂, t₂) :: post₂)
    (hs₁ : IotaStep t₁ t₁') (hs₂ : IotaStep t₂ t₂')
    (hih : ∀ {u₂}, IotaStep t₁ u₂ → Relation.Join (Relation.ReflTransGen IotaStep) t₁' u₂) :
    Relation.Join (Relation.ReflTransGen IotaStep)
      (.mk v p (pre₁ ++ (f₁, t₁') :: post₁))
      (.mk v p (pre₂ ++ (f₂, t₂') :: post₂)) := by
  rcases list_split_two_eq heq with ⟨rfl, hpair, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
  · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rcases hih hs₂ with ⟨z, hz₁, hz₂⟩
    exact ⟨.mk v p (pre₁ ++ (f₁, z) :: post₁), iotaRed_mkExtra hz₁, iotaRed_mkExtra hz₂⟩
  · refine ⟨.mk v p (pre₁ ++ (f₁, t₁') :: (mid ++ (f₂, t₂') :: post₂)), ?_, ?_⟩
    · have h1 : IotaStep
          (.mk v p ((pre₁ ++ (f₁, t₁') :: mid) ++ (f₂, t₂) :: post₂))
          (.mk v p ((pre₁ ++ (f₁, t₁') :: mid) ++ (f₂, t₂') :: post₂)) :=
        IotaStep.mkExtra hs₂
      simpa [List.append_assoc] using Relation.ReflTransGen.single h1
    · have h2 : IotaStep
          (.mk v p (pre₁ ++ (f₁, t₁) :: (mid ++ (f₂, t₂') :: post₂)))
          (.mk v p (pre₁ ++ (f₁, t₁') :: (mid ++ (f₂, t₂') :: post₂))) :=
        IotaStep.mkExtra hs₁
      simpa [List.append_assoc] using Relation.ReflTransGen.single h2
  · refine ⟨.mk v p (pre₂ ++ (f₂, t₂') :: (mid ++ (f₁, t₁') :: post₁)), ?_, ?_⟩
    · have h1 : IotaStep
          (.mk v p (pre₂ ++ (f₂, t₂) :: (mid ++ (f₁, t₁') :: post₁)))
          (.mk v p (pre₂ ++ (f₂, t₂') :: (mid ++ (f₁, t₁') :: post₁))) :=
        IotaStep.mkExtra hs₂
      simpa [List.append_assoc] using Relation.ReflTransGen.single h1
    · have h2 : IotaStep
          (.mk v p ((pre₂ ++ (f₂, t₂') :: mid) ++ (f₁, t₁) :: post₁))
          (.mk v p ((pre₂ ++ (f₂, t₂') :: mid) ++ (f₁, t₁') :: post₁)) :=
        IotaStep.mkExtra hs₁
      simpa [List.append_assoc] using Relation.ReflTransGen.single h2

private theorem iotaStep_join_projField_mkExtra {v : V} {f g : F}
    {p : Option (RecordTerm V F X)} {pre post : List (F × RecordTerm V F X)}
    {t u u' : RecordTerm V F X}
    (hl : lookupField f (pre ++ (g, u) :: post) = some t) (hu : IotaStep u u') :
    Relation.Join (Relation.ReflTransGen IotaStep)
      t (.projField v f (.mk v p (pre ++ (g, u') :: post))) := by
  rw [lookupField_append] at hl
  cases hpre : lookupField f pre with
  | some r =>
    simp only [hpre, Option.some.injEq] at hl
    subst hl
    refine ⟨r, .refl, Relation.ReflTransGen.single (IotaStep.projFieldMk ?_)⟩
    rw [lookupField_append, hpre]
  | none =>
    simp only [hpre, lookupField_cons] at hl
    by_cases hfg : f = g
    · simp only [hfg, ↓reduceIte, Option.some.injEq] at hl
      subst hl
      refine ⟨u', Relation.ReflTransGen.single hu,
        Relation.ReflTransGen.single (IotaStep.projFieldMk ?_)⟩
      rw [lookupField_append, hpre]
      simp [hfg]
    · simp only [hfg, ↓reduceIte] at hl
      refine ⟨t, .refl, Relation.ReflTransGen.single (IotaStep.projFieldMk ?_)⟩
      rw [lookupField_append, hpre]
      simp [hfg, hl]

/-- Local confluence of $\iota$-reduction (all critical pairs are orthogonal and join directly). -/
theorem locallyConfluent_iotaStep :
    Relation.LocallyConfluent (IotaStep (V := V) (F := F) (X := X)) := by
  intro x y₁ y₂ h₁ h₂
  induction h₁ generalizing y₂ with
  | @projParentMk v p es =>
    cases h₂ with
    | projParentMk => exact ⟨p, .refl, .refl⟩
    | projParentCong hinner =>
      cases hinner with
      | mkParent hp =>
        exact ⟨_, Relation.ReflTransGen.single hp, Relation.ReflTransGen.single .projParentMk⟩
      | mkExtra _ =>
        exact ⟨p, .refl, Relation.ReflTransGen.single .projParentMk⟩
  | @projFieldMk v f p es t hl =>
    cases h₂ with
    | projFieldMk hl₂ =>
      have : t = y₂ := Option.some.inj (hl.symm.trans hl₂)
      subst this
      exact ⟨t, .refl, .refl⟩
    | projFieldCong hinner =>
      cases hinner with
      | mkParent _ =>
        exact ⟨t, .refl, Relation.ReflTransGen.single (.projFieldMk hl)⟩
      | mkExtra hu =>
        exact iotaStep_join_projField_mkExtra hl hu
  | @mkParent v p p' es hp ih =>
    cases h₂ with
    | mkParent hp₂ =>
      rcases ih hp₂ with ⟨z, hz₁, hz₂⟩
      exact ⟨.mk v (some z) es, iotaRed_mkParent hz₁, iotaRed_mkParent hz₂⟩
    | @mkExtra _ _ pre post f t t' ht =>
      exact ⟨.mk v (some p') (pre ++ (f, t') :: post),
        Relation.ReflTransGen.single (.mkExtra ht),
        Relation.ReflTransGen.single (.mkParent hp)⟩
  | @mkExtra v p pre post f t t' ht ih =>
    generalize hes : pre ++ (f, t) :: post = es at h₂
    cases h₂ with
    | @mkParent _ p₀ p' _ hp =>
      subst hes
      exact ⟨.mk v (some p') (pre ++ (f, t') :: post),
        Relation.ReflTransGen.single (.mkParent hp),
        Relation.ReflTransGen.single (.mkExtra ht)⟩
    | @mkExtra _ _ pre₂ post₂ f₂ t₂ t₂' ht₂ =>
      exact iotaStep_join_mkExtra_mkExtra hes ht ht₂ (fun hs₂ ↦ ih hs₂)
  | @projParentCong v t t' ht ih =>
    cases h₂ with
    | projParentMk =>
      cases ht with
      | mkParent hp =>
        exact ⟨_, Relation.ReflTransGen.single .projParentMk, Relation.ReflTransGen.single hp⟩
      | mkExtra _ =>
        exact ⟨_, Relation.ReflTransGen.single .projParentMk, .refl⟩
    | projParentCong ht₂ =>
      rcases ih ht₂ with ⟨z, hz₁, hz₂⟩
      exact ⟨.projParent v z, iotaRed_projParent hz₁, iotaRed_projParent hz₂⟩
  | @projFieldCong v f t t' ht ih =>
    cases h₂ with
    | projFieldMk hl =>
      cases ht with
      | mkParent _ =>
        exact ⟨_, Relation.ReflTransGen.single (.projFieldMk hl), .refl⟩
      | mkExtra hu =>
        rcases iotaStep_join_projField_mkExtra hl hu with ⟨z, hz₁, hz₂⟩
        exact ⟨z, hz₂, hz₁⟩
    | projFieldCong ht₂ =>
      rcases ih ht₂ with ⟨z, hz₁, hz₂⟩
      exact ⟨.projField v f z, iotaRed_projField hz₁, iotaRed_projField hz₂⟩

/-- $\iota$-reduction is confluent (via Newman's lemma from `Cslib`). -/
theorem confluent_iotaStep : Relation.Confluent (IotaStep (V := V) (F := F) (X := X)) :=
  locallyConfluent_iotaStep.terminating_toConfluent terminating_iotaStep

/-- $\iota$-reduction has the Church–Rosser property. -/
theorem churchRosser_iotaStep : Relation.ChurchRosser (IotaStep (V := V) (F := F) (X := X)) :=
  Relation.confluent_iff_churchRosser.mp confluent_iotaStep

/-- Two $\iota$-normal terms that are $\iota$-convertible must be syntactically equal. -/
theorem iotaEqv_normal_eq {t₁ t₂ : RecordTerm V F X}
    (h₁ : Relation.Normal IotaStep t₁) (h₂ : Relation.Normal IotaStep t₂)
    (heq : IotaEqv t₁ t₂) : t₁ = t₂ :=
  churchRosser_iotaStep.normal_eq h₁ h₂ heq

/-- Multi-step $\iota$-reduction preserves constructor heads `.mk v`. -/
theorem iotaRed_mk_head {v : V} {p : Option (RecordTerm V F X)}
    {es : List (F × RecordTerm V F X)} {r : RecordTerm V F X}
    (h : IotaRed (.mk v p es) r) :
    ∃ p' es', r = .mk v p' es' := by
  generalize hsrc : RecordTerm.mk v p es = s at h
  induction h generalizing p es with
  | refl => exact ⟨p, es, hsrc.symm⟩
  | tail _ hstep ih =>
    rcases ih hsrc with ⟨p₁, es₁, rfl⟩
    cases hstep with
    | mkParent _ => exact ⟨_, _, rfl⟩
    | mkExtra _ => exact ⟨_, _, rfl⟩

/-- Any $\iota$-convertible term of a normal non-`mk` term cannot $\iota$-reduce to a `.mk`. -/
theorem not_iotaEqv_of_normal_not_mk {t₁ t₂ : RecordTerm V F X} {v : V}
    {p : Option (RecordTerm V F X)} {es : List (F × RecordTerm V F X)}
    (hnorm : Relation.Normal IotaStep t₁)
    (hnotmk : ∀ v' p' es', t₁ ≠ .mk v' p' es')
    (hred : IotaRed t₂ (.mk v p es)) : ¬ IotaEqv t₁ t₂ := by
  intro heqv
  have hred1 : IotaRed t₂ t₁ := churchRosser_iotaStep.normal_eqvGen_reflTransGen hnorm heqv.symm
  rcases confluent_iotaStep hred hred1 with ⟨z, hz1, hz2⟩
  have hz_eq : t₁ = z := hnorm.reflTransGen_eq hz2
  subst hz_eq
  rcases iotaRed_mk_head hz1 with ⟨p', es', hmk⟩
  exact hnotmk v p' es' hmk

/-- `IotaRed` implies `IotaEqv`. -/
theorem iotaEqv_of_iotaRed {t₁ t₂ : RecordTerm V F X} (h : IotaRed t₁ t₂) : IotaEqv t₁ t₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ hs)

end IotaMetatheory

/-! ### Structure $\eta$-reduction (§4.1) -/

/-- $\eta$-expansion of a term `t` at class `v` under layout `L` (`{ to_parent := t.to_parent,
f₁ := t.f₁, ... }`). -/
@[expose]
def RecordLayout.etaExpand {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {H : InheritanceDAG V F} (L : RecordLayout H) (v : V) (t : RecordTerm V F X) :
    RecordTerm V F X :=
  .mk v ((L.prefParent v).map fun _ ↦ .projParent v t)
    ((L.extraFields v).map fun f ↦ (f, .projField v f t))

/-- Characterization of `etaExpand` when class `v` has no preferred parent. -/
theorem RecordLayout.etaExpand_of_none {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {H : InheritanceDAG V F} (L : RecordLayout H) {v : V} (hq : L.prefParent v = none)
    (t : RecordTerm V F X) :
    L.etaExpand v t = .mk v none ((L.extraFields v).map fun f ↦ (f, .projField v f t)) := by
  simp [RecordLayout.etaExpand, hq]

/-- Characterization of `etaExpand` when class `v` has a preferred parent `q`. -/
theorem RecordLayout.etaExpand_of_some {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {H : InheritanceDAG V F} (L : RecordLayout H) {v q : V} (hq : L.prefParent v = some q)
    (t : RecordTerm V F X) :
    L.etaExpand v t =
      .mk v (some (.projParent v t)) ((L.extraFields v).map fun f ↦ (f, .projField v f t)) := by
  simp [RecordLayout.etaExpand, hq]

/-- One-step structure $\eta$-reduction under layout `L`: any constructor applied to the
projections of `t` reduces to `t` (§4.1). -/
inductive EtaStep {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {H : InheritanceDAG V F} (L : RecordLayout H) :
    RecordTerm V F X → RecordTerm V F X → Prop
  /-- Top-level structure $\eta$-reduction `mk v (projParent v t) (projField v f t) ⟶_η t`. -/
  | eta (v : V) (t : RecordTerm V F X) : EtaStep L (L.etaExpand v t) t
  /-- Congruence inside the parent argument of `mk`. -/
  | mkParent {v : V} {p p' : RecordTerm V F X} {es : List (F × RecordTerm V F X)} :
      EtaStep L p p' → EtaStep L (.mk v (some p) es) (.mk v (some p') es)
  /-- Congruence inside an extra-field argument of `mk`. -/
  | mkExtra {v : V} {p : Option (RecordTerm V F X)}
      {pre post : List (F × RecordTerm V F X)} {f : F} {t t' : RecordTerm V F X} :
      EtaStep L t t' →
      EtaStep L (.mk v p (pre ++ (f, t) :: post)) (.mk v p (pre ++ (f, t') :: post))
  /-- Congruence under `projParent`. -/
  | projParentCong {v : V} {t t' : RecordTerm V F X} :
      EtaStep L t t' → EtaStep L (.projParent v t) (.projParent v t')
  /-- Congruence under `projField`. -/
  | projFieldCong {v : V} {f : F} {t t' : RecordTerm V F X} :
      EtaStep L t t' → EtaStep L (.projField v f t) (.projField v f t')

/-- $\iota\eta$-convertibility (`EqvGen (IotaStep ⊔ EtaStep L)`), modeling definitional equality
with kernel support for structure $\eta$-reduction (Lean 4 / Agda / Coq primitive projections). -/
@[expose]
def IotaEtaEqv {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
    {H : InheritanceDAG V F} (L : RecordLayout H) :
    RecordTerm V F X → RecordTerm V F X → Prop :=
  Relation.EqvGen (IotaStep ⊔ EtaStep L)

section IotaEtaCong

variable {V : Type u} {F : Type v} {X : Type w} [DecidableEq F]
variable {H : InheritanceDAG V F} {L : RecordLayout H}

/-- `IotaEqv` implies `IotaEtaEqv L`. -/
theorem iotaEtaEqv_of_iotaEqv {t₁ t₂ : RecordTerm V F X} (h : IotaEqv t₁ t₂) :
    IotaEtaEqv L t₁ t₂ :=
  Relation.EqvGen.mono (fun _ _ hr ↦ Or.inl hr) _ _ h

/-- `IotaRed` implies `IotaEtaEqv L`. -/
theorem iotaEtaEqv_of_iotaRed {t₁ t₂ : RecordTerm V F X} (h : IotaRed t₁ t₂) :
    IotaEtaEqv L t₁ t₂ :=
  iotaEtaEqv_of_iotaEqv (iotaEqv_of_iotaRed h)

/-- Congruence of `IotaEtaEqv L` in the parent argument of `mk`. -/
theorem iotaEtaEqv_mkParent {v : V} {p p' : RecordTerm V F X}
    {es : List (F × RecordTerm V F X)} (h : IotaEtaEqv L p p') :
    IotaEtaEqv L (.mk v (some p) es) (.mk v (some p') es) := by
  induction h with
  | rel _ _ hr =>
    rcases hr with hi | he
    · exact .rel _ _ (Or.inl (.mkParent hi))
    · exact .rel _ _ (Or.inr (.mkParent he))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Congruence of `IotaEtaEqv L` in an extra-field argument of `mk`. -/
theorem iotaEtaEqv_mkExtra {v : V} {p : Option (RecordTerm V F X)}
    {pre post : List (F × RecordTerm V F X)} {f : F} {t t' : RecordTerm V F X}
    (h : IotaEtaEqv L t t') :
    IotaEtaEqv L (.mk v p (pre ++ (f, t) :: post)) (.mk v p (pre ++ (f, t') :: post)) := by
  induction h with
  | rel _ _ hr =>
    rcases hr with hi | he
    · exact .rel _ _ (Or.inl (.mkExtra hi))
    · exact .rel _ _ (Or.inr (.mkExtra he))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Congruence of `IotaEtaEqv L` across a pointwise-equivalent extra-field list. -/
theorem iotaEtaEqv_mkExtras {v : V} {p : Option (RecordTerm V F X)}
    {es₁ es₂ : List (F × RecordTerm V F X)}
    (h : List.Forall₂ (fun a b ↦ a.1 = b.1 ∧ IotaEtaEqv L a.2 b.2) es₁ es₂) :
    IotaEtaEqv L (.mk v p es₁) (.mk v p es₂) := by
  suffices ∀ pre : List (F × RecordTerm V F X),
      IotaEtaEqv L (.mk v p (pre ++ es₁)) (.mk v p (pre ++ es₂)) by
    simpa using this []
  induction h with
  | nil => intro pre; exact .refl _
  | @cons a b l₁ l₂ hab _ ih =>
    intro pre
    rcases a with ⟨f₁, t₁⟩
    rcases b with ⟨f₂, t₂⟩
    rcases hab with ⟨rfl, ht⟩
    have hstep1 :=
      iotaEtaEqv_mkExtra (v := v) (p := p) (pre := pre) (post := l₁) (f := f₁) ht
    have hstep2 := ih (pre ++ [(f₁, t₂)])
    simp only [List.append_assoc, List.singleton_append] at hstep2
    exact .trans _ _ _ hstep1 hstep2

/-- Congruence of `IotaEtaEqv L` under `projParent`. -/
theorem iotaEtaEqv_projParent {v : V} {t t' : RecordTerm V F X} (h : IotaEtaEqv L t t') :
    IotaEtaEqv L (.projParent v t) (.projParent v t') := by
  induction h with
  | rel _ _ hr =>
    rcases hr with hi | he
    · exact .rel _ _ (Or.inl (.projParentCong hi))
    · exact .rel _ _ (Or.inr (.projParentCong he))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Congruence of `IotaEtaEqv L` under `projField`. -/
theorem iotaEtaEqv_projField {v : V} {f : F} {t t' : RecordTerm V F X} (h : IotaEtaEqv L t t') :
    IotaEtaEqv L (.projField v f t) (.projField v f t') := by
  induction h with
  | rel _ _ hr =>
    rcases hr with hi | he
    · exact .rel _ _ (Or.inl (.projFieldCong hi))
    · exact .rel _ _ (Or.inr (.projFieldCong he))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

end IotaEtaCong

end Papers.arxiv_2306_00617
