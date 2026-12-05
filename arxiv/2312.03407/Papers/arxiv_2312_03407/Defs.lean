module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-!
# Relational Schemas, Database Instances, Conjunctive Queries, and Homomorphisms

Core preliminaries for the formalization of Balder ten Cate, Maurice Funk, Jean Christoph Jung,
and Carsten Lutz, *"Extremal Fitting CQs do not Generalize"* (`arXiv:2312.03407`, Section 2).

## Main definitions

- `Papers.arxiv_2312_03407.Schema`: relational schema (relation symbols with arities) and its
  encoding size `Schema.size`.
- `Papers.arxiv_2312_03407.Fact`, `DatabaseInstance`, `DataExample`: relational facts, finite
  database instances with active domain `adom`, and `k`-ary data examples `(I, a)` with
  `a i ∈ I.adom`.
- `Papers.arxiv_2312_03407.InstanceHom`, `ExampleHom`, `DataExample.Hom`: homomorphisms of
  database instances and data examples.
- `Papers.arxiv_2312_03407.ConjunctiveQuery`: safe `k`-ary conjunctive queries, evaluation
  `Eval`, containment `Contained`, equivalence `Equiv`, canonical example `canonicalExample`, and
  canonical CQ `DataExample.canonicalCQ`.
- `Papers.arxiv_2312_03407.LabeledExamples`, `ConjunctiveQuery.Fits`: collections of positive
  and negative data examples and fitting CQs.

## Main results

- `eval_iff_hom`: Chandra–Merlin evaluation characterization `a ∈ q(I) ↔ (I_q, x) → (I, a)`.
- `contained_iff_hom`: Chandra–Merlin containment characterization
  `q₁ ⊆ q₂ ↔ (I_{q₂}, y) → (I_{q₁}, x)`.
- `DataExample.exists_iso_nat`, `ConjunctiveQuery.exists_equiv_nat`: every finite data example
  and CQ can be canonically reindexed into `ℕ` preserving size and homomorphic equivalence.
- `ConjunctiveQuery.Fits.of_contained_between`: convexity of the set of fitting CQs.
-/

public section

namespace Papers.arxiv_2312_03407

universe u v w z

/-- A relational schema consisting of a type of relation symbols and an arity function. -/
structure Schema : Type (u + 1) where
  /-- The type of relation symbols in the schema. -/
  Rel : Type u
  /-- The arity assigned to each relation symbol. -/
  arity : Rel → ℕ

namespace Schema

/-- The encoding size `|S|` of a finite relational schema, summing `arity R + 1` over all
relation symbols `R ∈ S`. -/
def size (S : Schema.{u}) [Fintype S.Rel] : ℕ :=
  ∑ r : S.Rel, (S.arity r + 1)

theorem size_eq_sum (S : Schema.{u}) [Fintype S.Rel] :
    S.size = ∑ r : S.Rel, (S.arity r + 1) := by rfl

theorem card_le_size (S : Schema.{u}) [Fintype S.Rel] : Fintype.card S.Rel ≤ S.size := by
  have h1 : ∀ r : S.Rel, 1 ≤ S.arity r + 1 := fun r ↦ Nat.succ_le_succ (Nat.zero_le _)
  calc
    Fintype.card S.Rel = ∑ _r : S.Rel, 1 := by simp
    _ ≤ ∑ r : S.Rel, (S.arity r + 1) := Finset.sum_le_sum fun r _ ↦ h1 r
    _ = S.size := rfl

theorem arity_lt_size (S : Schema.{u}) [Fintype S.Rel] (r : S.Rel) : S.arity r < S.size := by
  have hle : S.arity r + 1 ≤ ∑ r' : S.Rel, (S.arity r' + 1) :=
    Finset.single_le_sum (f := fun r' ↦ S.arity r' + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r)
  exact Nat.lt_of_succ_le hle

theorem arity_le_size (S : Schema.{u}) [Fintype S.Rel] (r : S.Rel) : S.arity r ≤ S.size :=
  (S.arity_lt_size r).le

end Schema

/-- A relational fact `R(a₁, ..., aₙ)` over schema `S` with values in `V`. -/
structure Fact (S : Schema.{u}) (V : Type v) where
  /-- The relation symbol of the fact. -/
  rel : S.Rel
  /-- The tuple of values matching the relation's arity. -/
  args : Fin (S.arity rel) → V

namespace Fact

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z}

theorem ext_same_rel {r : S.Rel} {a b : Fin (S.arity r) → V} (h : a = b) :
    (⟨r, a⟩ : Fact S V) = ⟨r, b⟩ := by
  subst h
  rfl

theorem args_eq_of_eq {r : S.Rel} {a b : Fin (S.arity r) → V}
    (h : (⟨r, a⟩ : Fact S V) = ⟨r, b⟩) : a = b := by
  injection h

/-- Push a fact forward along a map of values `h : V → W`. -/
@[expose]
def map (h : V → W) (f : Fact S V) : Fact S W :=
  ⟨f.rel, h ∘ f.args⟩

@[simp]
theorem map_rel (h : V → W) (f : Fact S V) : (f.map h).rel = f.rel := rfl

@[simp]
theorem map_args (h : V → W) (f : Fact S V) (i : Fin (S.arity f.rel)) :
    (f.map h).args i = h (f.args i) := rfl

@[simp]
theorem map_id (f : Fact S V) : f.map id = f := by
  cases f
  rfl

@[simp]
theorem map_comp (g : W → Z) (h : V → W) (f : Fact S V) :
    f.map (g ∘ h) = (f.map h).map g := by
  cases f
  rfl

theorem map_injective {h : V → W} (hh : Function.Injective h) :
    Function.Injective (Fact.map (S := S) h) := by
  rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ heq
  have hr : r₁ = r₂ := congrArg Fact.rel heq
  subst hr
  have hfun : h ∘ a₁ = h ∘ a₂ := args_eq_of_eq heq
  exact ext_same_rel (funext fun i ↦ hh (congrFun hfun i))

instance [DecidableEq S.Rel] [DecidableEq V] : DecidableEq (Fact S V) := fun f g ↦
  match f, g with
  | ⟨r₁, a₁⟩, ⟨r₂, a₂⟩ =>
    if hr : r₁ = r₂ then by
      subst hr
      exact if ha : a₁ = a₂ then
        isTrue (by subst ha; rfl)
      else
        isFalse (fun h ↦ ha (args_eq_of_eq h))
    else
      isFalse (fun h ↦ hr (congrArg Fact.rel h))

end Fact

/-- A database instance over schema `S` with values in `V`: a finite set of facts. -/
@[ext]
structure DatabaseInstance (S : Schema.{u}) (V : Type v) where
  /-- The finite set of facts in the instance. -/
  facts : Finset (Fact S V)

namespace DatabaseInstance

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z}

/-- The size `|I|` of a database instance, measured by its number of facts. -/
def size (I : DatabaseInstance S V) : ℕ :=
  I.facts.card

theorem size_eq_card (I : DatabaseInstance S V) : I.size = I.facts.card := by rfl

/-- The active domain `adom(I)`: the set of all values occurring in some fact of `I`. -/
def adom (I : DatabaseInstance S V) : Set V :=
  {a : V | ∃ f ∈ I.facts, ∃ i, f.args i = a}

theorem mem_adom_iff {I : DatabaseInstance S V} {a : V} :
    a ∈ I.adom ↔ ∃ f ∈ I.facts, ∃ i, f.args i = a := by rfl

theorem arg_mem_adom {I : DatabaseInstance S V} {f : Fact S V} (hf : f ∈ I.facts)
    (i : Fin (S.arity f.rel)) : f.args i ∈ I.adom :=
  ⟨f, hf, i, rfl⟩

/-- The active domain of `I` as a `Finset V` when equality on `V` is decidable. -/
def adomFinset [DecidableEq V] (I : DatabaseInstance S V) : Finset V :=
  I.facts.biUnion fun f ↦ Finset.univ.image f.args

theorem mem_adomFinset_iff [DecidableEq V] {I : DatabaseInstance S V} {a : V} :
    a ∈ I.adomFinset ↔ a ∈ I.adom := by
  simp only [adomFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    mem_adom_iff]

@[simp]
theorem coe_adomFinset [DecidableEq V] (I : DatabaseInstance S V) :
    (I.adomFinset : Set V) = I.adom := by
  ext a
  exact mem_adomFinset_iff

theorem adom_finite (I : DatabaseInstance S V) : I.adom.Finite := by
  classical
  rw [← coe_adomFinset I]
  exact I.adomFinset.finite_toSet

theorem card_adomFinset_le_size_mul (I : DatabaseInstance S V) [Fintype S.Rel] [DecidableEq V] :
    I.adomFinset.card ≤ I.size * S.size := by
  calc
    I.adomFinset.card
        ≤ ∑ f ∈ I.facts, (Finset.univ.image f.args).card := Finset.card_biUnion_le
    _ ≤ ∑ f ∈ I.facts, S.size := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        calc
          (Finset.univ.image f.args).card ≤ (Finset.univ : Finset (Fin (S.arity f.rel))).card :=
            Finset.card_image_le
          _ = S.arity f.rel := Fintype.card_fin _
          _ ≤ S.size := S.arity_le_size f.rel
    _ = I.size * S.size := Finset.sum_const_nat fun _ _ ↦ rfl

/-- The image of a database instance under a function `h : V → W`. -/
noncomputable def map (h : V → W) (I : DatabaseInstance S V) : DatabaseInstance S W := by
  classical
  exact ⟨I.facts.image (Fact.map h)⟩

theorem mem_map_facts_iff {h : V → W} {I : DatabaseInstance S V} {g : Fact S W} :
    g ∈ (I.map h).facts ↔ ∃ f ∈ I.facts, f.map h = g := by
  classical
  simp only [map, Finset.mem_image]

theorem map_mem_map_facts {h : V → W} {I : DatabaseInstance S V} {f : Fact S V}
    (hf : f ∈ I.facts) : f.map h ∈ (I.map h).facts :=
  mem_map_facts_iff.2 ⟨f, hf, rfl⟩

theorem map_mem_adom {h : V → W} {I : DatabaseInstance S V} {a : V} (ha : a ∈ I.adom) :
    h a ∈ (I.map h).adom := by
  obtain ⟨f, hf, i, rfl⟩ := ha
  exact ⟨f.map h, map_mem_map_facts hf, i, rfl⟩

theorem size_map_le (h : V → W) (I : DatabaseInstance S V) : (I.map h).size ≤ I.size := by
  classical
  exact Finset.card_image_le

theorem size_map_of_injective {h : V → W} (hh : Function.Injective h)
    (I : DatabaseInstance S V) : (I.map h).size = I.size := by
  classical
  exact Finset.card_image_of_injective I.facts (Fact.map_injective hh)

theorem size_map_of_injOn {h : V → W} (I : DatabaseInstance S V) (hh : Set.InjOn h I.adom) :
    (I.map h).size = I.size := by
  classical
  refine Finset.card_image_of_injOn ?_
  rintro ⟨r₁, a₁⟩ h₁ ⟨r₂, a₂⟩ h₂ heq
  have hr : r₁ = r₂ := congrArg Fact.rel heq
  subst hr
  have hfun : h ∘ a₁ = h ∘ a₂ := Fact.args_eq_of_eq heq
  refine Fact.ext_same_rel (funext fun i ↦ ?_)
  exact hh (I.arg_mem_adom h₁ i) (I.arg_mem_adom h₂ i) (congrFun hfun i)

/-- Equality of database instances is decidable when relation symbols and values have decidable
equality. -/
instance [DecidableEq S.Rel] [DecidableEq V] : DecidableEq (DatabaseInstance S V) := fun I J ↦
  if h : I.facts = J.facts then
    isTrue (DatabaseInstance.ext h)
  else
    isFalse (fun heq ↦ h (congrArg DatabaseInstance.facts heq))

end DatabaseInstance

/-- A `k`-ary data example `(I, a)` over schema `S`: a database instance `I` together with a
`k`-tuple `a` of values from `adom(I)`. -/
@[ext]
structure DataExample (S : Schema.{u}) (V : Type v) (k : ℕ) where
  /-- The underlying database instance. -/
  inst : DatabaseInstance S V
  /-- The distinguished `k`-tuple of values. -/
  tuple : Fin k → V
  /-- Every distinguished value lies in the active domain of `inst`. -/
  tuple_mem_adom : ∀ i, tuple i ∈ inst.adom

namespace DataExample

variable {S : Schema.{u}} {V : Type v} {W : Type w} {k : ℕ}

/-- Push a data example forward along a value map `h : V → W`. -/
noncomputable def map (h : V → W) (e : DataExample S V k) : DataExample S W k where
  inst := e.inst.map h
  tuple := h ∘ e.tuple
  tuple_mem_adom i := e.inst.map_mem_adom (e.tuple_mem_adom i)

@[simp]
theorem map_inst (h : V → W) (e : DataExample S V k) : (e.map h).inst = e.inst.map h := by rfl

@[simp]
theorem map_tuple (h : V → W) (e : DataExample S V k) (i : Fin k) :
    (e.map h).tuple i = h (e.tuple i) := by rfl

instance [DecidableEq S.Rel] [DecidableEq V] : DecidableEq (DataExample S V k) := fun e₁ e₂ ↦
  if hi : e₁.inst = e₂.inst then
    if ht : e₁.tuple = e₂.tuple then
      isTrue (DataExample.ext hi ht)
    else
      isFalse (fun h ↦ ht (congrArg DataExample.tuple h))
  else
    isFalse (fun h ↦ hi (congrArg DataExample.inst h))

end DataExample

/-- A homomorphism `h : I → J` between database instances over the same schema: a map
`adom(I) → adom(J)` mapping every fact of `I` to a fact of `J`. -/
@[ext]
structure InstanceHom {S : Schema.{u}} {V : Type v} {W : Type w}
    (I : DatabaseInstance S V) (J : DatabaseInstance S W) where
  /-- The underlying function on active domains. -/
  toFun : I.adom → J.adom
  /-- Every fact of `I` is sent to a fact of `J`. -/
  map_fact : ∀ f (hf : f ∈ I.facts),
    (⟨f.rel, fun i ↦ (toFun ⟨f.args i, I.arg_mem_adom hf i⟩).1⟩ : Fact S W) ∈ J.facts

namespace InstanceHom

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z}

/-- The identity homomorphism on a database instance. -/
def id (I : DatabaseInstance S V) : InstanceHom I I where
  toFun a := a
  map_fact _ hf := hf

/-- Composition of database instance homomorphisms. -/
def comp {I : DatabaseInstance S V} {J : DatabaseInstance S W} {K : DatabaseInstance S Z}
    (g : InstanceHom J K) (h : InstanceHom I J) : InstanceHom I K where
  toFun a := g.toFun (h.toFun a)
  map_fact f hf := g.map_fact _ (h.map_fact f hf)

/-- Construct an instance homomorphism from an ambient function `φ : V → W` preserving facts. -/
def ofFun {I : DatabaseInstance S V} {J : DatabaseInstance S W} (φ : V → W)
    (hφ : ∀ f ∈ I.facts, f.map φ ∈ J.facts) : InstanceHom I J where
  toFun a := ⟨φ a.1, by
    obtain ⟨f, hf, i, hfa⟩ := a.2
    rw [← hfa]
    exact J.arg_mem_adom (hφ f hf) i⟩
  map_fact f hf := hφ f hf

end InstanceHom

/-- A homomorphism `h : (I, a) → (J, b)` between `k`-ary data examples over the same schema. -/
@[ext]
structure ExampleHom {S : Schema.{u}} {V : Type v} {W : Type w} {k : ℕ}
    (e₁ : DataExample S V k) (e₂ : DataExample S W k) extends InstanceHom e₁.inst e₂.inst where
  /-- The homomorphism maps the distinguished tuple of `e₁` to that of `e₂`. -/
  map_tuple : ∀ i, (toFun ⟨e₁.tuple i, e₁.tuple_mem_adom i⟩).1 = e₂.tuple i

namespace ExampleHom

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- The identity homomorphism on a data example. -/
def id (e : DataExample S V k) : ExampleHom e e where
  toInstanceHom := InstanceHom.id e.inst
  map_tuple _ := rfl

/-- Composition of data example homomorphisms. -/
def comp {e₁ : DataExample S V k} {e₂ : DataExample S W k} {e₃ : DataExample S Z k}
    (g : ExampleHom e₂ e₃) (h : ExampleHom e₁ e₂) : ExampleHom e₁ e₃ where
  toInstanceHom := g.toInstanceHom.comp h.toInstanceHom
  map_tuple i := by
    change (g.toFun (h.toFun ⟨e₁.tuple i, e₁.tuple_mem_adom i⟩)).1 = e₃.tuple i
    have hsub : h.toFun ⟨e₁.tuple i, e₁.tuple_mem_adom i⟩ =
        ⟨e₂.tuple i, e₂.tuple_mem_adom i⟩ := Subtype.ext (h.map_tuple i)
    rw [hsub]
    exact g.map_tuple i

/-- Construct an example homomorphism from an ambient function `φ : V → W`. -/
def ofFun {e₁ : DataExample S V k} {e₂ : DataExample S W k} (φ : V → W)
    (hfact : ∀ f ∈ e₁.inst.facts, f.map φ ∈ e₂.inst.facts)
    (htup : ∀ i, φ (e₁.tuple i) = e₂.tuple i) : ExampleHom e₁ e₂ where
  toInstanceHom := InstanceHom.ofFun φ hfact
  map_tuple i := htup i

/-- Canonical homomorphism `e → e.map φ`. -/
noncomputable def toMap (φ : V → W) (e : DataExample S V k) : ExampleHom e (e.map φ) :=
  ofFun φ (fun _ hf ↦ DatabaseInstance.map_mem_map_facts hf) (fun _ ↦ rfl)

end ExampleHom

namespace DataExample

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- Homomorphism preorder `(I, a) → (J, b)` on data examples. -/
def Hom (e₁ : DataExample S V k) (e₂ : DataExample S W k) : Prop :=
  Nonempty (ExampleHom e₁ e₂)

theorem hom_iff {e₁ : DataExample S V k} {e₂ : DataExample S W k} :
    e₁.Hom e₂ ↔ Nonempty (ExampleHom e₁ e₂) := by rfl

theorem Hom.of_hom {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h : ExampleHom e₁ e₂) : e₁.Hom e₂ :=
  ⟨h⟩

theorem Hom.nonempty {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h : e₁.Hom e₂) : Nonempty (ExampleHom e₁ e₂) :=
  h

theorem Hom.refl (e : DataExample S V k) : e.Hom e :=
  ⟨ExampleHom.id e⟩

theorem Hom.trans {e₁ : DataExample S V k} {e₂ : DataExample S W k} {e₃ : DataExample S Z k}
    (h₁₂ : e₁.Hom e₂) (h₂₃ : e₂.Hom e₃) : e₁.Hom e₃ :=
  ⟨h₂₃.some.comp h₁₂.some⟩

/-- Homomorphic equivalence of data examples. -/
def HomEquiv (e₁ : DataExample S V k) (e₂ : DataExample S W k) : Prop :=
  e₁.Hom e₂ ∧ e₂.Hom e₁

theorem HomEquiv.mk {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h₁₂ : e₁.Hom e₂) (h₂₁ : e₂.Hom e₁) : e₁.HomEquiv e₂ :=
  ⟨h₁₂, h₂₁⟩

theorem HomEquiv.mp {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h : e₁.HomEquiv e₂) : e₁.Hom e₂ :=
  h.1

theorem HomEquiv.mpr {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h : e₁.HomEquiv e₂) : e₂.Hom e₁ :=
  h.2

theorem HomEquiv.refl (e : DataExample S V k) : e.HomEquiv e :=
  ⟨Hom.refl e, Hom.refl e⟩

theorem HomEquiv.symm {e₁ : DataExample S V k} {e₂ : DataExample S W k}
    (h : e₁.HomEquiv e₂) : e₂.HomEquiv e₁ :=
  ⟨h.2, h.1⟩

theorem HomEquiv.trans {e₁ : DataExample S V k} {e₂ : DataExample S W k} {e₃ : DataExample S Z k}
    (h₁₂ : e₁.HomEquiv e₂) (h₂₃ : e₂.HomEquiv e₃) : e₁.HomEquiv e₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Reindexing any finite data example into `ℕ` yields an isomorphic `ℕ`-valued data example of
the exact same size. -/
theorem exists_iso_nat (e : DataExample S V k) :
    ∃ e' : DataExample S ℕ k, e'.inst.size = e.inst.size ∧ e.HomEquiv e' := by
  classical
  have _ : Finite e.inst.adom := e.inst.adom_finite.to_subtype
  obtain ⟨N, ⟨equiv⟩⟩ := Finite.exists_equiv_fin e.inst.adom
  let emb : V → ℕ := fun a ↦ if ha : a ∈ e.inst.adom then (equiv ⟨a, ha⟩).val else 0
  have hinj : Set.InjOn emb e.inst.adom := by
    intro a ha b hb heq
    simp only [emb, dite_eq_left, ha, hb] at heq
    have hfinEq : equiv ⟨a, ha⟩ = equiv ⟨b, hb⟩ := Fin.ext heq
    exact congrArg Subtype.val (equiv.injective hfinEq)
  refine ⟨e.map emb, e.inst.size_map_of_injOn hinj, ⟨ExampleHom.toMap emb e⟩, ?_⟩
  have hinv_mem : ∀ n, n ∈ (e.map emb).inst.adom → ∃ a, a ∈ e.inst.adom ∧ emb a = n := by
    rintro n ⟨g, hg, i, rfl⟩
    obtain ⟨f, hf, rfl⟩ := DatabaseInstance.mem_map_facts_iff.1 hg
    exact ⟨f.args i, e.inst.arg_mem_adom hf i, rfl⟩
  refine ⟨⟨⟨fun x ↦ ⟨(hinv_mem x.1 x.2).choose, (hinv_mem x.1 x.2).choose_spec.1⟩, ?_⟩, ?_⟩⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := DatabaseInstance.mem_map_facts_iff.1 hg
    have hargs : (fun i ↦ (hinv_mem ((f.map emb).args i)
        ((e.map emb).inst.arg_mem_adom hg i)).choose) = f.args := by
      funext i
      have hspec := (hinv_mem ((f.map emb).args i) ((e.map emb).inst.arg_mem_adom hg i)).choose_spec
      exact hinj hspec.1 (e.inst.arg_mem_adom hf i) hspec.2
    have heq : (⟨(f.map emb).rel, fun i ↦ (hinv_mem ((f.map emb).args i)
        ((e.map emb).inst.arg_mem_adom hg i)).choose⟩ : Fact S V) = f := by
      cases f
      exact Fact.ext_same_rel hargs
    rwa [heq]
  · intro i
    have hspec := (hinv_mem (emb (e.tuple i)) ((e.map emb).tuple_mem_adom i)).choose_spec
    exact hinj hspec.1 (e.tuple_mem_adom i) hspec.2

end DataExample

/-- A safe `k`-ary conjunctive query (CQ) over schema `S` with variables in `V`: a finite body of
relational atoms and a `k`-tuple of answer variables occurring in the body. -/
@[ext]
structure ConjunctiveQuery (S : Schema.{u}) (V : Type v) (k : ℕ) where
  /-- The atoms of the query, represented as its canonical database instance. -/
  body : DatabaseInstance S V
  /-- The tuple of answer variables `x₁, ..., xₖ`. -/
  ans : Fin k → V
  /-- Range-restriction (safety): every answer variable occurs in at least one atom. -/
  ans_mem_adom : ∀ i, ans i ∈ body.adom

namespace ConjunctiveQuery

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- The size `||q||` of a conjunctive query: the number of atoms in its body. -/
def size (q : ConjunctiveQuery S V k) : ℕ :=
  q.body.size

theorem size_eq_body_size (q : ConjunctiveQuery S V k) : q.size = q.body.size := by rfl

/-- The canonical data example `e_q = (I_q, x)` of a conjunctive query `q`. -/
def canonicalExample (q : ConjunctiveQuery S V k) : DataExample S V k where
  inst := q.body
  tuple := q.ans
  tuple_mem_adom := q.ans_mem_adom

@[simp]
theorem canonicalExample_inst (q : ConjunctiveQuery S V k) :
    q.canonicalExample.inst = q.body := by rfl

@[simp]
theorem canonicalExample_tuple (q : ConjunctiveQuery S V k) :
    q.canonicalExample.tuple = q.ans := by rfl

/-- Semantics of a conjunctive query: `q.Eval I a` holds iff `a ∈ adom(I)^k` and `I ⊨ q(a)`,
witnessed by a variable assignment from the variables of `q` into `I`. -/
def Eval (q : ConjunctiveQuery S V k) (I : DatabaseInstance S W) (a : Fin k → W) : Prop :=
  (∀ i, a i ∈ I.adom) ∧
  ∃ val : q.body.adom → W,
    (∀ i, val ⟨q.ans i, q.ans_mem_adom i⟩ = a i) ∧
    ∀ f (hf : f ∈ q.body.facts),
      (⟨f.rel, fun i ↦ val ⟨f.args i, q.body.arg_mem_adom hf i⟩⟩ : Fact S W) ∈ I.facts

/-- The set `q(I)` of answer `k`-tuples of `q` on a database instance `I`. -/
def answers (q : ConjunctiveQuery S V k) (I : DatabaseInstance S W) : Set (Fin k → W) :=
  {a | q.Eval I a}

theorem mem_answers_iff {q : ConjunctiveQuery S V k} {I : DatabaseInstance S W}
    {a : Fin k → W} : a ∈ q.answers I ↔ q.Eval I a := by rfl

/-- **Chandra–Merlin evaluation theorem**: `a ∈ q(I)` iff there is a homomorphism from the
canonical example `(I_q, x)` of `q` to `(I, a)`. -/
theorem eval_iff_hom (q : ConjunctiveQuery S V k) (e : DataExample S W k) :
    q.Eval e.inst e.tuple ↔ q.canonicalExample.Hom e := by
  constructor
  · rintro ⟨_, val, hval_ans, hval_fact⟩
    refine ⟨⟨⟨fun x ↦ ⟨val x, ?_⟩, hval_fact⟩, hval_ans⟩⟩
    obtain ⟨f, hf, i, hfx⟩ := x.2
    have hsub : (⟨f.args i, q.body.arg_mem_adom hf i⟩ : q.body.adom) = x := Subtype.ext hfx
    rw [← hsub]
    exact e.inst.arg_mem_adom (hval_fact f hf) i
  · rintro ⟨h⟩
    exact ⟨e.tuple_mem_adom, fun x ↦ (h.toFun x).1, h.map_tuple, h.map_fact⟩

theorem eval_of_hom {q : ConjunctiveQuery S V k} {e₁ : DataExample S W k}
    {e₂ : DataExample S Z k} (he : q.Eval e₁.inst e₁.tuple) (h : e₁.Hom e₂) :
    q.Eval e₂.inst e₂.tuple :=
  (eval_iff_hom q e₂).2 (((eval_iff_hom q e₁).1 he).trans h)

theorem eval_self (q : ConjunctiveQuery S V k) : q.Eval q.body q.ans :=
  (eval_iff_hom q q.canonicalExample).2 (DataExample.Hom.refl _)

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for all database instances `I` over `S`. -/
def Contained (q₁ : ConjunctiveQuery S V k) (q₂ : ConjunctiveQuery S W k) : Prop :=
  ∀ (I : DatabaseInstance S V) (a : Fin k → V), q₁.Eval I a → q₂.Eval I a

/-- **Chandra–Merlin containment theorem**: `q₁ ⊆ q₂` iff `(I_{q₂}, y) → (I_{q₁}, x)`. -/
theorem contained_iff_hom (q₁ : ConjunctiveQuery S V k) (q₂ : ConjunctiveQuery S W k) :
    q₁.Contained q₂ ↔ q₂.canonicalExample.Hom q₁.canonicalExample := by
  constructor
  · intro hsub
    exact (eval_iff_hom q₂ q₁.canonicalExample).1 (hsub q₁.body q₁.ans q₁.eval_self)
  · intro hhom I a h1
    have ha : ∀ i, a i ∈ I.adom := h1.1
    let e : DataExample S V k := ⟨I, a, ha⟩
    have h1' : q₁.canonicalExample.Hom e := (eval_iff_hom q₁ e).1 h1
    exact (eval_iff_hom q₂ e).2 (hhom.trans h1')

/-- Query containment transfers evaluation across arbitrary value types in any universe. -/
theorem Contained.eval_of_eval {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (hsub : q₁.Contained q₂) {I : DatabaseInstance S Z} {a : Fin k → Z} (h1 : q₁.Eval I a) :
    q₂.Eval I a := by
  let e : DataExample S Z k := ⟨I, a, h1.1⟩
  have hhom : q₂.canonicalExample.Hom q₁.canonicalExample := (contained_iff_hom q₁ q₂).1 hsub
  exact (eval_iff_hom q₂ e).2 (hhom.trans ((eval_iff_hom q₁ e).1 h1))

theorem Contained.refl (q : ConjunctiveQuery S V k) : q.Contained q :=
  fun _ _ h ↦ h

theorem Contained.trans {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    {q₃ : ConjunctiveQuery S Z k} (h₁₂ : q₁.Contained q₂) (h₂₃ : q₂.Contained q₃) :
    q₁.Contained q₃ :=
  fun _ _ h ↦ h₂₃.eval_of_eval (h₁₂.eval_of_eval h)

/-- Query equivalence `q₁ ≡ q₂`: mutual containment `q₁ ⊆ q₂` and `q₂ ⊆ q₁`. -/
def Equiv (q₁ : ConjunctiveQuery S V k) (q₂ : ConjunctiveQuery S W k) : Prop :=
  q₁.Contained q₂ ∧ q₂.Contained q₁

theorem Equiv.mk {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (h₁₂ : q₁.Contained q₂) (h₂₁ : q₂.Contained q₁) : q₁.Equiv q₂ :=
  ⟨h₁₂, h₂₁⟩

theorem Equiv.mp {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (h : q₁.Equiv q₂) : q₁.Contained q₂ :=
  h.1

theorem Equiv.mpr {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (h : q₁.Equiv q₂) : q₂.Contained q₁ :=
  h.2

theorem equiv_iff_homEquiv (q₁ : ConjunctiveQuery S V k) (q₂ : ConjunctiveQuery S W k) :
    q₁.Equiv q₂ ↔ q₁.canonicalExample.HomEquiv q₂.canonicalExample := by
  simp only [Equiv, contained_iff_hom, DataExample.HomEquiv, and_comm]

theorem Equiv.refl (q : ConjunctiveQuery S V k) : q.Equiv q :=
  ⟨Contained.refl q, Contained.refl q⟩

theorem Equiv.symm {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (h : q₁.Equiv q₂) : q₂.Equiv q₁ :=
  ⟨h.2, h.1⟩

theorem Equiv.trans {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    {q₃ : ConjunctiveQuery S Z k} (h₁₂ : q₁.Equiv q₂) (h₂₃ : q₂.Equiv q₃) :
    q₁.Equiv q₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

theorem Equiv.eval_iff {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S W k}
    (h : q₁.Equiv q₂) (I : DatabaseInstance S Z) (a : Fin k → Z) :
    q₁.Eval I a ↔ q₂.Eval I a :=
  ⟨h.1.eval_of_eval, h.2.eval_of_eval⟩

instance [DecidableEq S.Rel] [DecidableEq V] : DecidableEq (ConjunctiveQuery S V k) :=
  fun q₁ q₂ ↦
    if hb : q₁.body = q₂.body then
      if ha : q₁.ans = q₂.ans then
        isTrue (ConjunctiveQuery.ext hb ha)
      else
        isFalse (fun h ↦ ha (congrArg ConjunctiveQuery.ans h))
    else
      isFalse (fun h ↦ hb (congrArg ConjunctiveQuery.body h))

end ConjunctiveQuery

namespace DataExample

variable {S : Schema.{u}} {V : Type v} {k : ℕ}

/-- The canonical conjunctive query `q_I(a)` of a data example `(I, a)`. -/
def canonicalCQ (e : DataExample S V k) : ConjunctiveQuery S V k where
  body := e.inst
  ans := e.tuple
  ans_mem_adom := e.tuple_mem_adom

@[simp]
theorem canonicalExample_canonicalCQ (e : DataExample S V k) :
    e.canonicalCQ.canonicalExample = e := by rfl

@[simp]
theorem canonicalCQ_size (e : DataExample S V k) :
    e.canonicalCQ.size = e.inst.size := by rfl

theorem canonicalCQ_eval_iff_hom {W : Type w} (e : DataExample S V k) (e' : DataExample S W k) :
    e.canonicalCQ.Eval e'.inst e'.tuple ↔ e.Hom e' := by
  rw [ConjunctiveQuery.eval_iff_hom, canonicalExample_canonicalCQ]

theorem canonicalCQ_contained_iff_hom {W : Type w} (e : DataExample S V k)
    (q : ConjunctiveQuery S W k) :
    e.canonicalCQ.Contained q ↔ q.canonicalExample.Hom e := by
  rw [ConjunctiveQuery.contained_iff_hom, canonicalExample_canonicalCQ]

end DataExample

namespace ConjunctiveQuery

variable {S : Schema.{u}} {V : Type v} {k : ℕ}

@[simp]
theorem canonicalCQ_canonicalExample (q : ConjunctiveQuery S V k) :
    q.canonicalExample.canonicalCQ = q := by rfl

/-- Every conjunctive query is equivalent to an `ℕ`-valued conjunctive query of the same size. -/
theorem exists_equiv_nat (q : ConjunctiveQuery S V k) :
    ∃ q' : ConjunctiveQuery S ℕ k, q'.size = q.size ∧ q.Equiv q' := by
  obtain ⟨e', hsize, heq⟩ := q.canonicalExample.exists_iso_nat
  exact ⟨e'.canonicalCQ, hsize, (equiv_iff_homEquiv q e'.canonicalCQ).2 heq⟩

/-- Every conjunctive query of size `≤ sQ` over a finite schema `S` is equivalent to a query
whose variables lie in `Fin (sQ * S.size + 1)` and whose size is at most `sQ`. -/
theorem exists_equiv_fin_of_size_le (q : ConjunctiveQuery S V k) [Fintype S.Rel] {sQ : ℕ}
    (hq : q.size ≤ sQ) :
    ∃ q' : ConjunctiveQuery S (Fin (sQ * S.size + 1)) k, q'.size ≤ sQ ∧ q.Equiv q' := by
  classical
  let M : ℕ := sQ * S.size + 1
  have hcard : q.body.adomFinset.card ≤ sQ * S.size :=
    (q.body.card_adomFinset_le_size_mul).trans (Nat.mul_le_mul_right S.size hq)
  let eqv := q.body.adomFinset.equivFin
  let emb : V → Fin M := fun v ↦
    if hv : v ∈ q.body.adomFinset then
      ⟨(eqv ⟨v, hv⟩).val, Nat.lt_succ_of_lt (lt_of_lt_of_le (eqv ⟨v, hv⟩).isLt hcard)⟩
    else
      ⟨0, Nat.succ_pos _⟩
  have hinj : Set.InjOn emb q.body.adom := by
    intro a ha b hb heq
    have ha' : a ∈ q.body.adomFinset := DatabaseInstance.mem_adomFinset_iff.2 ha
    have hb' : b ∈ q.body.adomFinset := DatabaseInstance.mem_adomFinset_iff.2 hb
    simp only [emb, dite_eq_left, ha', hb'] at heq
    have hval : (eqv ⟨a, ha'⟩).val = (eqv ⟨b, hb'⟩).val := congrArg (Fin.val (n := M)) heq
    exact congrArg Subtype.val (eqv.injective (Fin.ext hval))
  let e' : DataExample S (Fin M) k := q.canonicalExample.map emb
  have hsize' : e'.canonicalCQ.size ≤ sQ := by
    rw [DataExample.canonicalCQ_size, DataExample.map_inst, canonicalExample_inst,
      q.body.size_map_of_injOn hinj]
    exact hq
  refine ⟨e'.canonicalCQ, hsize', (equiv_iff_homEquiv q e'.canonicalCQ).2 ?_⟩
  rw [DataExample.canonicalExample_canonicalCQ]
  refine DataExample.HomEquiv.mk (DataExample.Hom.of_hom (ExampleHom.toMap emb _)) ?_
  have hinv_mem : ∀ x, x ∈ e'.inst.adom → ∃ a, a ∈ q.body.adom ∧ emb a = x := by
    rintro x ⟨g, hg, i, rfl⟩
    obtain ⟨f, hf, rfl⟩ := DatabaseInstance.mem_map_facts_iff.1 hg
    exact ⟨f.args i, q.body.arg_mem_adom hf i, rfl⟩
  refine DataExample.Hom.of_hom ⟨⟨fun x ↦ ⟨(hinv_mem x.1 x.2).choose,
      (hinv_mem x.1 x.2).choose_spec.1⟩, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := DatabaseInstance.mem_map_facts_iff.1 hg
    have hargs : (fun i ↦ (hinv_mem ((f.map emb).args i)
        (e'.inst.arg_mem_adom hg i)).choose) = f.args := by
      funext i
      have hspec := (hinv_mem ((f.map emb).args i) (e'.inst.arg_mem_adom hg i)).choose_spec
      exact hinj hspec.1 (q.body.arg_mem_adom hf i) hspec.2
    have heqf : (⟨(f.map emb).rel, fun i ↦ (hinv_mem ((f.map emb).args i)
        (e'.inst.arg_mem_adom hg i)).choose⟩ : Fact S V) = f := by
      cases f
      exact Fact.ext_same_rel hargs
    rwa [heqf]
  · intro i
    have hspec := (hinv_mem (emb (q.ans i)) (e'.tuple_mem_adom i)).choose_spec
    exact hinj hspec.1 (q.ans_mem_adom i) hspec.2

end ConjunctiveQuery

/-- A finite collection `E = (E⁺, E⁻)` of positively and negatively labeled `k`-ary data examples
over schema `S`. -/
@[ext]
structure LabeledExamples (S : Schema.{u}) (V : Type v) (k : ℕ) where
  /-- Positive data examples `E⁺`. -/
  pos : Finset (DataExample S V k)
  /-- Negative data examples `E⁻`. -/
  neg : Finset (DataExample S V k)

namespace ConjunctiveQuery

variable {S : Schema.{u}} {V : Type v} {W : Type w} {Z : Type z} {k : ℕ}

/-- A conjunctive query `q` fits a collection of labeled examples `E = (E⁺, E⁻)` if every
example in `E⁺` is positive for `q` and every example in `E⁻` is negative for `q`. -/
def Fits (q : ConjunctiveQuery S V k) (E : LabeledExamples S W k) : Prop :=
  (∀ e ∈ E.pos, q.Eval e.inst e.tuple) ∧ (∀ e ∈ E.neg, ¬ q.Eval e.inst e.tuple)

theorem Fits.mk {q : ConjunctiveQuery S V k} {E : LabeledExamples S W k}
    (hpos : ∀ e ∈ E.pos, q.Eval e.inst e.tuple)
    (hneg : ∀ e ∈ E.neg, ¬ q.Eval e.inst e.tuple) : q.Fits E :=
  ⟨hpos, hneg⟩

theorem Fits.pos_eval {q : ConjunctiveQuery S V k} {E : LabeledExamples S W k}
    (h : q.Fits E) {e : DataExample S W k} (he : e ∈ E.pos) : q.Eval e.inst e.tuple :=
  h.1 e he

theorem Fits.neg_not_eval {q : ConjunctiveQuery S V k} {E : LabeledExamples S W k}
    (h : q.Fits E) {e : DataExample S W k} (he : e ∈ E.neg) : ¬ q.Eval e.inst e.tuple :=
  h.2 e he

theorem Fits.of_equiv {q₁ : ConjunctiveQuery S V k} {q₂ : ConjunctiveQuery S Z k}
    {E : LabeledExamples S W k} (heq : q₁.Equiv q₂) (h₁ : q₁.Fits E) : q₂.Fits E :=
  ⟨fun e he ↦ heq.1.eval_of_eval (h₁.1 e he),
   fun e he h2 ↦ h₁.2 e he (heq.2.eval_of_eval h2)⟩

/-- Convexity of the set of fitting CQs: if `q₁` and `q₂` fit `E` and `q₁ ⊆ q ⊆ q₂`, then `q`
also fits `E`. -/
theorem Fits.of_contained_between {q₁ : ConjunctiveQuery S V k} {q : ConjunctiveQuery S Z k}
    {q₂ : ConjunctiveQuery S W k} {V' : Type*} {E : LabeledExamples S V' k}
    (h₁ : q₁.Fits E) (h₂ : q₂.Fits E) (h1q : q₁.Contained q) (hq2 : q.Contained q₂) :
    q.Fits E :=
  ⟨fun e he ↦ h1q.eval_of_eval (h₁.1 e he),
   fun e he hq ↦ h₂.2 e he (hq2.eval_of_eval hq)⟩

end ConjunctiveQuery

end Papers.arxiv_2312_03407
