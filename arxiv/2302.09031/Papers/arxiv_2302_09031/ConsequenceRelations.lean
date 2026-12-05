module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Kripke Subfunctors of `1` and Consequence Relations

Formalization of two foundational components of Pym, Ritter, and Robinson,
*Categorical Proof-Theoretic Semantics* (`arXiv:2302.09031`):

1. **Kripke Heyting algebra $\Omega$ and subfunctors of $1$** (Section 4):
   - `KripkeOmega K := OrderDual (UpperSet K)`, ordered by set inclusion `⊆`, inheriting
     Mathlib's `CompleteDistribLattice` and `HeytingAlgebra` instances.
   - Bridge theorems reusing `IntFormula.Forces.mono` and `IntFormula.eval_toDual_upperSet`
     from `PaperLib.Logic.Intuitionistic.Kripke`, plus principal upper-cone embeddings
     `kripkePrincipalHom` and `kripkePrincipalEmbedding` from `Kᵒᵈ`.
   - The terminal presheaf `terminalPresheaf C` on `Cᵒᵖ` and the order isomorphism
     `kripkeOmegaOrderIsoSubfunctorOne` between `OrderDual (UpperSet K)` and
     `Subfunctor (terminalPresheaf Kᵒᵖ)`, together with `@[simp]` evaluation lemmas and concrete
     nontrivial witnesses on `Bool`.
2. **Finitary and infinitary consequence relations** (Appendix A):
   - `IsFinitaryConseqRel` (together with `isFinitaryConseqRel_iff_singleton_refl`),
     `generatedFinitaryConseq`, `isFinitaryConseqRel_generatedFinitaryConseq`,
     `valid_iff_empty_generatedFinitaryConseq`, and `generatedFinitaryConseq_max` (showing that the
     finitary consequence relation generated from a validity predicate is the largest one agreeing
     with it on `∅`), plus a minimal-consequence separation witness.
   - `IsInfinitaryConseqRel`, `generatedInfinitaryConseq`, `maxInfinitaryConseq`, proof that
     `maxInfinitaryConseq` is the largest infinitary consequence relation agreeing with `valid` on
     `∅`, and a concrete counterexample on `ℕ` showing `generatedInfinitaryConseq` fails to be
     largest on infinite premise sets.

## Main declarations

- **Kripke $\Omega$ and subfunctors of `1`**:
  `KripkeOmega`, `kripkeOmega_le_iff`, `kripkeOmega_eval_eq_forcingUpperSet`,
  `kripkeOmega_mem_eval_iff`, `kripkeOmega_eval_mono`, `kripkeOmega_validInKripke_iff`,
  `kripkePrincipalHom`, `kripkePrincipalEmbedding`, `terminalPresheaf`,
  `kripkeOmegaOrderIsoSubfunctorOne`, `mem_kripkeOmegaOrderIsoSubfunctorOne_obj`,
  `kripkeOmegaOrderIsoSubfunctorOne_obj_of_mem`,
  `kripkeOmegaOrderIsoSubfunctorOne_obj_of_notMem`,
  `mem_ofDual_kripkeOmegaOrderIsoSubfunctorOne_symm`, `boolSubfunctorTrue`.
- **Consequence relations**:
  `IsFinitaryConseqRel`, `isFinitaryConseqRel_iff_singleton_refl`, `generatedFinitaryConseq`,
  `isFinitaryConseqRel_generatedFinitaryConseq`, `valid_iff_empty_generatedFinitaryConseq`,
  `generatedFinitaryConseq_max`, `minFinitaryConseq`, `IsInfinitaryConseqRel`,
  `generatedInfinitaryConseq`, `maxInfinitaryConseq`, `isInfinitaryConseqRel_maxInfinitaryConseq`,
  `valid_iff_empty_maxInfinitaryConseq`, `maxInfinitaryConseq_max`,
  `exists_infinitaryConseqRel_not_le_generatedInfinitaryConseq`.

## Source correspondence

- `sn-cpts.tex` (Section 4, lines 1182–1261):
  - `\label{def:kripkeOmega}`: `KripkeOmega`, `kripkeOmega_le_iff`, `kripkePrincipalHom`,
    `kripkePrincipalEmbedding`, `kripkeOmega_eval_eq_forcingUpperSet`, `kripkeOmega_mem_eval_iff`,
    `kripkeOmega_eval_mono`, `kripkeOmega_validInKripke_iff`.
  - Presheaf `1` and subfunctors of `1`: `terminalPresheaf`,
    `kripkeOmegaOrderIsoSubfunctorOne`, `subfunctor_terminalPresheaf_obj_eq_empty_or_univ`,
    `boolSubfunctorTrue`.
- `sn-cpts.tex` (Appendix A,
  lines 2267–2305):
  - Finitary consequence relations: `IsFinitaryConseqRel`,
    `isFinitaryConseqRel_iff_singleton_refl`.
  - `\label{def:cons-from-valid}`: `generatedFinitaryConseq`,
    `isFinitaryConseqRel_generatedFinitaryConseq`, `valid_iff_empty_generatedFinitaryConseq`.
  - `\label{lem:finitary-consequence-max}`: `generatedFinitaryConseq_max`, `minFinitaryConseq`.
  - Infinitary consequence relations: `IsInfinitaryConseqRel`, `generatedInfinitaryConseq`,
    `maxInfinitaryConseq`, `isInfinitaryConseqRel_maxInfinitaryConseq`,
    `valid_iff_empty_maxInfinitaryConseq`, `maxInfinitaryConseq_max`,
    `exists_infinitaryConseqRel_not_le_generatedInfinitaryConseq`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2302_09031

open CategoryTheory Opposite

/-! ### Kripke Heyting Algebra `Ω` and Heyting Evaluation Bridge -/

section KripkeOmega

/-- The lattice `Ω` of upward-closed subsets of a Kripke preorder `K`, ordered by inclusion `⊆`,
realized canonically as `OrderDual (UpperSet K)`. -/
abbrev KripkeOmega (K : Type u) [Preorder K] : Type u := OrderDual (UpperSet K)

section PreorderOmega

variable {K : Type u} [Preorder K]

/-- Order in `KripkeOmega K` coincides with set inclusion `⊆` of underlying carriers. -/
theorem kripkeOmega_le_iff {U V : KripkeOmega K} :
    U ≤ V ↔ ((OrderDual.ofDual U : UpperSet K) : Set K) ⊆
      ((OrderDual.ofDual V : UpperSet K) : Set K) := Iff.rfl

/-- Pointwise membership in `⊥ : KripkeOmega K` is empty. -/
theorem notMem_ofDual_kripkeOmega_bot (w : K) :
    w ∉ (OrderDual.ofDual (⊥ : KripkeOmega K) : UpperSet K) := by
  simp

/-- Pointwise membership in `⊤ : KripkeOmega K` holds at every world. -/
theorem mem_ofDual_kripkeOmega_top (w : K) :
    w ∈ (OrderDual.ofDual (⊤ : KripkeOmega K) : UpperSet K) := by
  simp

/-- Pointwise membership in `U ⊔ V : KripkeOmega K` is disjunction. -/
theorem mem_ofDual_kripkeOmega_sup {U V : KripkeOmega K} {w : K} :
    w ∈ (OrderDual.ofDual (U ⊔ V) : UpperSet K) ↔
      w ∈ (OrderDual.ofDual U : UpperSet K) ∨ w ∈ (OrderDual.ofDual V : UpperSet K) :=
  Iff.rfl

/-- Pointwise membership in `U ⊓ V : KripkeOmega K` is conjunction. -/
theorem mem_ofDual_kripkeOmega_inf {U V : KripkeOmega K} {w : K} :
    w ∈ (OrderDual.ofDual (U ⊓ V) : UpperSet K) ↔
      w ∈ (OrderDual.ofDual U : UpperSet K) ∧ w ∈ (OrderDual.ofDual V : UpperSet K) :=
  Iff.rfl

variable (K) in
/-- Principal upward-closed set map `w ↦ w↑ = Set.Ici w` as an order homomorphism
`Kᵒᵈ →o KripkeOmega K`. -/
def kripkePrincipalHom : Kᵒᵈ →o KripkeOmega K :=
  OrderHom.dual (UpperSet.iciOrderHom : K →o UpperSet K)

/-- Definitional unfolding of `kripkePrincipalHom`. -/
theorem kripkePrincipalHom_def (w : Kᵒᵈ) :
    kripkePrincipalHom K w = OrderDual.toDual (UpperSet.Ici (OrderDual.ofDual w)) := rfl

/-- Membership in `OrderDual.ofDual (kripkePrincipalHom K w)` characterizes worlds `u ≥ w`. -/
@[simp, grind =] theorem mem_ofDual_kripkePrincipalHom {w : Kᵒᵈ} {u : K} :
    u ∈ (OrderDual.ofDual (kripkePrincipalHom K w) : UpperSet K) ↔
      OrderDual.ofDual w ≤ u := Iff.rfl

/-- Every element of `KripkeOmega K` is the supremum of principal upward cones over its worlds. -/
theorem kripkeOmega_eq_iSup_kripkePrincipalHom (U : KripkeOmega K) :
    U = ⨆ w ∈ (OrderDual.ofDual U : UpperSet K),
      kripkePrincipalHom K (OrderDual.toDual w) := by
  refine le_antisymm ?_ (iSup₂_le fun w hw u hu ↦ (OrderDual.ofDual U).upper hu hw)
  rw [kripkeOmega_le_iff]
  intro x hx
  have hxle : kripkePrincipalHom K (OrderDual.toDual x) ≤
      ⨆ w ∈ (OrderDual.ofDual U : UpperSet K), kripkePrincipalHom K (OrderDual.toDual w) :=
    le_biSup (fun w ↦ kripkePrincipalHom K (OrderDual.toDual w)) hx
  exact kripkeOmega_le_iff.mp hxle le_rfl

/-- Pointwise membership in Heyting implication `U ⇨ V` in `KripkeOmega K` coincides with the
Kripke implication clause. -/
theorem mem_ofDual_kripkeOmega_himp {U V : KripkeOmega K} {w : K} :
    w ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet K) ↔
      ∀ ⦃u : K⦄, w ≤ u → u ∈ (OrderDual.ofDual U : UpperSet K) →
        u ∈ (OrderDual.ofDual V : UpperSet K) := by
  have hle : (w ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet K)) ↔
      kripkePrincipalHom K (OrderDual.toDual w) ≤ U ⇨ V := by
    rw [kripkeOmega_le_iff]
    exact ⟨fun hw u hwu ↦ (OrderDual.ofDual (U ⇨ V)).upper hwu hw, fun h ↦ h le_rfl⟩
  rw [hle, le_himp_iff, kripkeOmega_le_iff]
  exact ⟨fun h u hwu hu ↦ h ⟨hwu, hu⟩, fun h u ⟨hwu, hu⟩ ↦ h hwu hu⟩

/-- Heyting evaluation in `KripkeOmega K` coincides with the Kripke forcing upper set. -/
theorem kripkeOmega_eval_eq_forcingUpperSet {P : Type v} (v : P → KripkeOmega K)
    (φ : IntFormula P) :
    φ.eval v = OrderDual.toDual (IntFormula.forcingUpperSet (fun p ↦ OrderDual.ofDual (v p)) φ) :=
  IntFormula.eval_toDual_upperSet (fun p ↦ OrderDual.ofDual (v p)) φ

/-- Membership in `OrderDual.ofDual (φ.eval v)` coincides with Kripke forcing. -/
theorem kripkeOmega_mem_eval_iff {P : Type v} (v : P → KripkeOmega K) (φ : IntFormula P)
    (w : K) :
    w ∈ (OrderDual.ofDual (φ.eval v) : UpperSet K) ↔
      IntFormula.Forces (fun p ↦ OrderDual.ofDual (v p)) w φ :=
  IntFormula.mem_ofDual_eval_iff (fun p ↦ OrderDual.ofDual (v p)) φ w

/-- Persistence (monotonicity) of Heyting evaluation in `KripkeOmega K`, reusing
`IntFormula.Forces.mono`. -/
theorem kripkeOmega_eval_mono {P : Type v} (v : P → KripkeOmega K) (φ : IntFormula P)
    {w u : K} (hwu : w ≤ u) (hw : w ∈ (OrderDual.ofDual (φ.eval v) : UpperSet K)) :
    u ∈ (OrderDual.ofDual (φ.eval v) : UpperSet K) :=
  (kripkeOmega_mem_eval_iff v φ u).mpr
    (IntFormula.Forces.mono hwu ((kripkeOmega_mem_eval_iff v φ w).mp hw))

/-- Global validity in the Kripke model agrees with top evaluation in `KripkeOmega K`. -/
theorem kripkeOmega_validInKripke_iff {P : Type v} (v : P → KripkeOmega K) (φ : IntFormula P) :
    IntFormula.ValidInKripke (fun p ↦ OrderDual.ofDual (v p)) φ ↔ φ.eval v = ⊤ :=
  IntFormula.validInKripke_iff_eval_eq_top (fun p ↦ OrderDual.ofDual (v p)) φ

end PreorderOmega

section PartialOrderOmega

/-- Principal upward-closed set embedding `Kᵒᵈ ↪o KripkeOmega K` when `K` is a partial order. -/
def kripkePrincipalEmbedding (K : Type u) [PartialOrder K] : Kᵒᵈ ↪o KripkeOmega K where
  toFun := kripkePrincipalHom K
  inj' a b hab := by
    have h1 : OrderDual.ofDual a ≤ OrderDual.ofDual b := by
      have hb : OrderDual.ofDual b ∈ (OrderDual.ofDual (kripkePrincipalHom K b) : UpperSet K) :=
        le_rfl
      rwa [← hab, mem_ofDual_kripkePrincipalHom] at hb
    have h2 : OrderDual.ofDual b ≤ OrderDual.ofDual a := by
      have ha : OrderDual.ofDual a ∈ (OrderDual.ofDual (kripkePrincipalHom K a) : UpperSet K) :=
        le_rfl
      rwa [hab, mem_ofDual_kripkePrincipalHom] at ha
    exact OrderDual.ofDual_inj.mp (le_antisymm h1 h2)
  map_rel_iff' {a b} := by
    change kripkePrincipalHom K a ≤ kripkePrincipalHom K b ↔ a ≤ b
    rw [kripkeOmega_le_iff]
    refine ⟨fun h ↦ h (le_rfl : OrderDual.ofDual a ≤ OrderDual.ofDual a), ?_⟩
    exact fun hab ↦ kripkeOmega_le_iff.mp ((kripkePrincipalHom K).monotone hab)

end PartialOrderOmega

end KripkeOmega

/-! ### Terminal Presheaf `1` and Order Isomorphism `Ω ≃o Subfunctor 1` -/

section SubfunctorOne

/-- The terminal presheaf `1 : Cᵒᵖ ⥤ Type 0`, assigning the singleton `PUnit` to every object. -/
def terminalPresheaf (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ Type 0 :=
  (Functor.const Cᵒᵖ).obj PUnit

/-- Definitional unfolding of `terminalPresheaf`. -/
theorem terminalPresheaf_def (C : Type u) [Category.{v} C] :
    terminalPresheaf C = (Functor.const Cᵒᵖ).obj PUnit := rfl

/-- Object action of `terminalPresheaf C`. -/
theorem terminalPresheaf_obj (C : Type u) [Category.{v} C] (X : Cᵒᵖ) :
    (terminalPresheaf C).obj X = PUnit := rfl

/-- Morphism action of `terminalPresheaf C`. -/
theorem terminalPresheaf_map (C : Type u) [Category.{v} C] {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (terminalPresheaf C).map f = 𝟙 PUnit := rfl

variable {K : Type u} [Preorder K]

/-- Order isomorphism between `OrderDual (UpperSet K)` (the lattice `Ω` of upward-closed subsets
of `K`) and `Subfunctor (terminalPresheaf Kᵒᵖ)` (subfunctors of `1` in `Type 0^(Kᵒᵖ)ᵒᵖ`). -/
def kripkeOmegaOrderIsoSubfunctorOne :
    OrderDual (UpperSet K) ≃o Subfunctor (terminalPresheaf Kᵒᵖ) where
  toFun U :=
    { obj := fun X ↦ {_x | X.unop.unop ∈ OrderDual.ofDual U}
      map := fun i _ hx ↦ (OrderDual.ofDual U).upper (leOfHom i.unop.unop) hx }
  invFun G :=
    OrderDual.toDual
      ⟨{w : K | (PUnit.unit : (terminalPresheaf Kᵒᵖ).obj (op (op w))) ∈ G.obj (op (op w))},
        fun _ _ hle hw ↦ G.map (homOfLE hle).op.op hw⟩
  left_inv U := by
    apply OrderDual.ofDual_inj.mp
    ext w
    rfl
  right_inv G := by
    ext X x
    cases x
    rfl
  map_rel_iff' {U V} := by
    change ({ obj := fun X ↦ {_x | X.unop.unop ∈ OrderDual.ofDual U},
              map := fun i _ hx ↦ (OrderDual.ofDual U).upper (leOfHom i.unop.unop) hx } :
            Subfunctor (terminalPresheaf Kᵒᵖ)) ≤
          { obj := fun X ↦ {_x | X.unop.unop ∈ OrderDual.ofDual V},
            map := fun i _ hx ↦ (OrderDual.ofDual V).upper (leOfHom i.unop.unop) hx } ↔ U ≤ V
    rw [Subfunctor.le_def, kripkeOmega_le_iff]
    refine ⟨fun h w hw ↦ h (op (op w)) (a := (PUnit.unit : (terminalPresheaf Kᵒᵖ).obj (op (op w))))
      hw, fun h X x hx ↦ h hx⟩

/-- Membership criterion for `(kripkeOmegaOrderIsoSubfunctorOne U).obj X`. -/
@[simp] theorem mem_kripkeOmegaOrderIsoSubfunctorOne_obj {U : OrderDual (UpperSet K)}
    {X : (Kᵒᵖ)ᵒᵖ} {x : (terminalPresheaf Kᵒᵖ).obj X} :
    x ∈ (kripkeOmegaOrderIsoSubfunctorOne U).obj X ↔
      X.unop.unop ∈ OrderDual.ofDual U := Iff.rfl

/-- Forward evaluation `χ_U(w) = Set.univ` when `w ∈ U`. -/
@[simp] theorem kripkeOmegaOrderIsoSubfunctorOne_obj_of_mem {U : OrderDual (UpperSet K)}
    {X : (Kᵒᵖ)ᵒᵖ} (h : X.unop.unop ∈ OrderDual.ofDual U) :
    (kripkeOmegaOrderIsoSubfunctorOne U).obj X = Set.univ := by
  ext x
  simp [h]

/-- Forward evaluation `χ_U(w) = ∅` when `w ∉ U`. -/
@[simp] theorem kripkeOmegaOrderIsoSubfunctorOne_obj_of_notMem {U : OrderDual (UpperSet K)}
    {X : (Kᵒᵖ)ᵒᵖ} (h : X.unop.unop ∉ OrderDual.ofDual U) :
    (kripkeOmegaOrderIsoSubfunctorOne U).obj X = ∅ := by
  ext x
  simp [h]

/-- Inverse evaluation: `w ∈ OrderDual.ofDual (symm G)` iff `unit ∈ G.obj (op (op w))`. -/
@[simp] theorem mem_ofDual_kripkeOmegaOrderIsoSubfunctorOne_symm
    {G : Subfunctor (terminalPresheaf Kᵒᵖ)} {w : K} :
    w ∈ OrderDual.ofDual (kripkeOmegaOrderIsoSubfunctorOne.symm G) ↔
      (PUnit.unit : (terminalPresheaf Kᵒᵖ).obj (op (op w))) ∈ G.obj (op (op w)) := Iff.rfl

/-- Characterization of `(kripkeOmegaOrderIsoSubfunctorOne U).obj X = Set.univ`. -/
theorem kripkeOmegaOrderIsoSubfunctorOne_obj_eq_univ_iff {U : OrderDual (UpperSet K)}
    {X : (Kᵒᵖ)ᵒᵖ} :
    (kripkeOmegaOrderIsoSubfunctorOne U).obj X = Set.univ ↔
      X.unop.unop ∈ OrderDual.ofDual U := by
  constructor
  · intro h
    have hx : (PUnit.unit : (terminalPresheaf Kᵒᵖ).obj X) ∈
        (kripkeOmegaOrderIsoSubfunctorOne U).obj X := by
      rw [h]
      trivial
    exact mem_kripkeOmegaOrderIsoSubfunctorOne_obj.mp hx
  · exact kripkeOmegaOrderIsoSubfunctorOne_obj_of_mem

/-- Characterization of `(kripkeOmegaOrderIsoSubfunctorOne U).obj X = ∅`. -/
theorem kripkeOmegaOrderIsoSubfunctorOne_obj_eq_empty_iff {U : OrderDual (UpperSet K)}
    {X : (Kᵒᵖ)ᵒᵖ} :
    (kripkeOmegaOrderIsoSubfunctorOne U).obj X = ∅ ↔
      X.unop.unop ∉ OrderDual.ofDual U := by
  constructor
  · intro h hw
    have hu : (PUnit.unit : (terminalPresheaf Kᵒᵖ).obj X) ∈
        (∅ : Set ((terminalPresheaf Kᵒᵖ).obj X)) := by
      rw [← h]
      exact mem_kripkeOmegaOrderIsoSubfunctorOne_obj.mpr hw
    exact hu
  · exact kripkeOmegaOrderIsoSubfunctorOne_obj_of_notMem

/-- Every subfunctor `G` of `terminalPresheaf Kᵒᵖ` takes only `∅` or `Set.univ` at each object. -/
theorem subfunctor_terminalPresheaf_obj_eq_empty_or_univ
    (G : Subfunctor (terminalPresheaf Kᵒᵖ)) (X : (Kᵒᵖ)ᵒᵖ) :
    G.obj X = ∅ ∨ G.obj X = Set.univ := by
  classical
  let u : (terminalPresheaf Kᵒᵖ).obj X := PUnit.unit
  by_cases h : u ∈ G.obj X
  · right
    ext x
    cases x
    exact ⟨fun _ ↦ trivial, fun _ ↦ h⟩
  · left
    ext x
    cases x
    exact ⟨fun hx ↦ (h hx).elim, False.elim⟩

end SubfunctorOne

/-! ### Concrete Nontrivial Witness on `Bool` -/

section BoolWitness

/-- The nontrivial intermediate truth value `{true}` in `KripkeOmega Bool`. -/
def boolTrueUpper : KripkeOmega Bool := OrderDual.toDual (UpperSet.Ici true)

/-- Definitional unfolding of `boolTrueUpper`. -/
theorem boolTrueUpper_def : boolTrueUpper = OrderDual.toDual (UpperSet.Ici true) := rfl

/-- `⊥ < boolTrueUpper` in `KripkeOmega Bool`. -/
theorem bot_lt_boolTrueUpper : (⊥ : KripkeOmega Bool) < boolTrueUpper := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : true ∈ (OrderDual.ofDual boolTrueUpper : UpperSet Bool) := by
    simp [boolTrueUpper_def]
  rw [← h] at hmem
  exact notMem_ofDual_kripkeOmega_bot true hmem

/-- `boolTrueUpper < ⊤` in `KripkeOmega Bool`. -/
theorem boolTrueUpper_lt_top : boolTrueUpper < (⊤ : KripkeOmega Bool) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : false ∈ (OrderDual.ofDual (⊤ : KripkeOmega Bool) : UpperSet Bool) :=
    mem_ofDual_kripkeOmega_top false
  rw [← h, boolTrueUpper_def, OrderDual.ofDual_toDual, UpperSet.mem_Ici_iff] at hmem
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hmem)

/-- The nontrivial intermediate subfunctor `χ_{true} : Subfunctor (terminalPresheaf Boolᵒᵖ)`. -/
def boolSubfunctorTrue : Subfunctor (terminalPresheaf Boolᵒᵖ) :=
  kripkeOmegaOrderIsoSubfunctorOne boolTrueUpper

/-- Definitional unfolding of `boolSubfunctorTrue`. -/
theorem boolSubfunctorTrue_def :
    boolSubfunctorTrue = kripkeOmegaOrderIsoSubfunctorOne boolTrueUpper := rfl

/-- `boolSubfunctorTrue` evaluates to `Set.univ` at `true`. -/
@[simp] theorem boolSubfunctorTrue_obj_true :
    boolSubfunctorTrue.obj (op (op true)) = Set.univ := by
  rw [boolSubfunctorTrue_def]
  exact kripkeOmegaOrderIsoSubfunctorOne_obj_of_mem (K := Bool) (by simp [boolTrueUpper_def])

/-- `boolSubfunctorTrue` evaluates to `∅` at `false`. -/
@[simp] theorem boolSubfunctorTrue_obj_false :
    boolSubfunctorTrue.obj (op (op false)) = ∅ := by
  rw [boolSubfunctorTrue_def]
  refine kripkeOmegaOrderIsoSubfunctorOne_obj_of_notMem (K := Bool) ?_
  simp [boolTrueUpper_def]

/-- `boolSubfunctorTrue` lies strictly between `⊥` and `⊤` in
`Subfunctor (terminalPresheaf Boolᵒᵖ)`. -/
theorem bot_lt_boolSubfunctorTrue_lt_top :
    (⊥ : Subfunctor (terminalPresheaf Boolᵒᵖ)) < boolSubfunctorTrue ∧
      boolSubfunctorTrue < (⊤ : Subfunctor (terminalPresheaf Boolᵒᵖ)) := by
  constructor
  · exact (kripkeOmegaOrderIsoSubfunctorOne (K := Bool)).map_bot ▸
      ((kripkeOmegaOrderIsoSubfunctorOne (K := Bool)).lt_iff_lt.mpr bot_lt_boolTrueUpper)
  · exact (kripkeOmegaOrderIsoSubfunctorOne (K := Bool)).map_top ▸
      ((kripkeOmegaOrderIsoSubfunctorOne (K := Bool)).lt_iff_lt.mpr boolTrueUpper_lt_top)

/-- Non-upward-closed subsets such as `{false} ⊆ Bool` do not yield subfunctors of
`terminalPresheaf Boolᵒᵖ`. -/
theorem not_exists_subfunctor_singleton_false_bool :
    ¬ ∃ G : Subfunctor (terminalPresheaf Boolᵒᵖ),
      G.obj (op (op false)) = Set.univ ∧ G.obj (op (op true)) = ∅ := by
  rintro ⟨G, hfalse, htrue⟩
  have hmem : (PUnit.unit : (terminalPresheaf Boolᵒᵖ).obj (op (op false))) ∈
      G.obj (op (op false)) := by
    rw [hfalse]
    trivial
  have hmem' := G.map (homOfLE (Bool.false_le true)).op.op hmem
  change (PUnit.unit : (terminalPresheaf Boolᵒᵖ).obj (op (op true))) ∈
      G.obj (op (op true)) at hmem'
  rw [htrue] at hmem'
  exact hmem'

/-- Intuitionistic separation in `KripkeOmega Bool`: excluded middle `(var ()).or (var ()).neg`
evaluates to `boolTrueUpper ≠ ⊤` under `fun _ ↦ boolTrueUpper`. -/
theorem eval_em_boolTrueUpper_ne_top :
    ((IntFormula.var ()).or (IntFormula.var ()).neg).eval (fun _ : Unit ↦ boolTrueUpper) ≠ ⊤ := by
  intro htop
  have hf : false ∈ (OrderDual.ofDual
      (((IntFormula.var ()).or (IntFormula.var ()).neg).eval (fun _ : Unit ↦ boolTrueUpper)) :
        UpperSet Bool) := by
    rw [htop]
    exact mem_ofDual_kripkeOmega_top false
  rw [kripkeOmega_mem_eval_iff, IntFormula.forces_or, IntFormula.forces_var,
    IntFormula.forces_neg] at hf
  rcases hf with hf | hneg
  · exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hf)
  · exact hneg (Bool.false_le true) (by simp [boolTrueUpper_def])

end BoolWitness

/-! ### Finitary Consequence Relations (Appendix A) -/

section FinitaryConseqRel

/-- A finitary consequence relation `R : Finset F → F → Prop` satisfying reflexivity (`φ ∈ Γ`),
monotonicity (`Γ ⊆ Δ`), and single-formula cut (`R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ`). -/
def IsFinitaryConseqRel {F : Type u} [DecidableEq F] (R : Finset F → F → Prop) : Prop :=
  (∀ ⦃Γ : Finset F⦄ ⦃φ : F⦄, φ ∈ Γ → R Γ φ) ∧
  (∀ ⦃Γ Δ : Finset F⦄ ⦃φ : F⦄, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
  (∀ ⦃Γ Δ : Finset F⦄ ⦃φ ψ : F⦄, R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ)

/-- Definitional unfolding of `IsFinitaryConseqRel`. -/
theorem isFinitaryConseqRel_def {F : Type u} [DecidableEq F] (R : Finset F → F → Prop) :
    IsFinitaryConseqRel R =
      ((∀ ⦃Γ : Finset F⦄ ⦃φ : F⦄, φ ∈ Γ → R Γ φ) ∧
      (∀ ⦃Γ Δ : Finset F⦄ ⦃φ : F⦄, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
      (∀ ⦃Γ Δ : Finset F⦄ ⦃φ ψ : F⦄, R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ)) := rfl

section FinitaryConseqAPI

variable {F : Type u} [DecidableEq F] {R : Finset F → F → Prop}

/-- Reflexivity of a finitary consequence relation: `φ ∈ Γ → R Γ φ`. -/
theorem IsFinitaryConseqRel.refl (hR : IsFinitaryConseqRel R) {Γ : Finset F} {φ : F}
    (hφ : φ ∈ Γ) : R Γ φ :=
  hR.1 hφ

/-- Weakening / monotonicity of a finitary consequence relation: `Γ ⊆ Δ → R Γ φ → R Δ φ`. -/
theorem IsFinitaryConseqRel.mono (hR : IsFinitaryConseqRel R) {Γ Δ : Finset F} {φ : F}
    (hsub : Γ ⊆ Δ) (h : R Γ φ) : R Δ φ :=
  hR.2.1 hsub h

/-- Cut rule of a finitary consequence relation: `R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ`. -/
theorem IsFinitaryConseqRel.cut (hR : IsFinitaryConseqRel R) {Γ Δ : Finset F} {φ ψ : F}
    (h1 : R Γ φ) (h2 : R (insert φ Δ) ψ) : R (Γ ∪ Δ) ψ :=
  hR.2.2 h1 h2

/-- Equivalence between `IsFinitaryConseqRel R` and the singleton-reflexivity / single-step
weakening formulation (`φ ⊳ φ`, `Γ ⊳ φ → Γ, ψ ⊳ φ`, `cut`). -/
theorem isFinitaryConseqRel_iff_singleton_refl (R : Finset F → F → Prop) :
    IsFinitaryConseqRel R ↔
      (∀ φ : F, R {φ} φ) ∧
      (∀ (Γ : Finset F) (φ ψ : F), R Γ φ → R (insert ψ Γ) φ) ∧
      (∀ ⦃Γ Δ : Finset F⦄ ⦃φ ψ : F⦄, R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ) := by
  refine ⟨fun hR ↦ ⟨fun φ ↦ hR.refl (Finset.mem_singleton_self φ),
    fun Γ φ ψ h ↦ hR.mono (Finset.subset_insert ψ Γ) h, fun {Γ Δ} {φ ψ} h1 h2 ↦ hR.cut h1 h2⟩, ?_⟩
  rintro ⟨hrefl, hweak, hcut⟩
  have hmono : ∀ ⦃Γ Δ : Finset F⦄ ⦃φ : F⦄, Γ ⊆ Δ → R Γ φ → R Δ φ := by
    intro Γ Δ φ hsub hΓ
    have hadd : ∀ (S : Finset F), R Γ φ → R (Γ ∪ S) φ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h
        simpa using h
      | @insert a S _ ih =>
        intro h
        rw [Finset.union_insert]
        exact hweak (Γ ∪ S) φ a (ih h)
    simpa [Finset.union_sdiff_of_subset hsub] using hadd (Δ \ Γ) hΓ
  refine ⟨fun {Γ} {φ} hφ ↦ hmono (Finset.singleton_subset_iff.mpr hφ) (hrefl φ), hmono, hcut⟩

/-- Multi-cut helper for a finitary consequence relation: if every formula in `S` holds from `∅`,
then `R (S ∪ Δ) ψ` implies `R Δ ψ`. -/
theorem IsFinitaryConseqRel.cut_finset (hR : IsFinitaryConseqRel R)
    {S Δ : Finset F} {ψ : F} (hS : ∀ γ ∈ S, R ∅ γ) (hRψ : R (S ∪ Δ) ψ) : R Δ ψ := by
  induction S using Finset.induction_on generalizing Δ with
  | empty =>
    simpa using hRψ
  | @insert a S _ ih =>
    rw [Finset.insert_union] at hRψ
    have ha : R ∅ a := hS a (Finset.mem_insert_self a S)
    have hcut : R (∅ ∪ (S ∪ Δ)) ψ := hR.cut ha hRψ
    rw [Finset.empty_union] at hcut
    exact ih (fun γ hγ ↦ hS γ (Finset.mem_insert_of_mem hγ)) hcut

end FinitaryConseqAPI

/-- The finitary consequence relation generated from a validity predicate `valid : F → Prop`:
`Γ ⊳ ψ` holds iff validity of every `γ ∈ Γ` implies validity of `ψ`. -/
def generatedFinitaryConseq {F : Type u} (valid : F → Prop) (Γ : Finset F) (ψ : F) : Prop :=
  (∀ γ ∈ Γ, valid γ) → valid ψ

/-- Definitional unfolding of `generatedFinitaryConseq`. -/
theorem generatedFinitaryConseq_def {F : Type u} (valid : F → Prop) (Γ : Finset F) (ψ : F) :
    generatedFinitaryConseq valid Γ ψ = ((∀ γ ∈ Γ, valid γ) → valid ψ) := rfl

/-- The relation `generatedFinitaryConseq valid` is a finitary consequence relation. -/
theorem isFinitaryConseqRel_generatedFinitaryConseq {F : Type u} [DecidableEq F]
    (valid : F → Prop) : IsFinitaryConseqRel (generatedFinitaryConseq valid) := by
  refine ⟨fun {Γ} {φ} hφ h ↦ h φ hφ, fun {Γ} {Δ} {φ} hsub hΓ hΔ ↦ hΓ fun γ hγ ↦ hΔ γ (hsub hγ), ?_⟩
  intro Γ Δ φ ψ h1 h2 hGD
  have hφ : valid φ := h1 fun γ hγ ↦ hGD γ (Finset.mem_union_left Δ hγ)
  refine h2 fun γ hγ ↦ ?_
  rcases Finset.mem_insert.mp hγ with rfl | hγΔ
  · exact hφ
  · exact hGD γ (Finset.mem_union_right Γ hγΔ)

/-- Validity is recovered from `generatedFinitaryConseq valid` on the empty premise set `∅`. -/
theorem valid_iff_empty_generatedFinitaryConseq {F : Type u} (valid : F → Prop) (ψ : F) :
    valid ψ ↔ generatedFinitaryConseq valid ∅ ψ :=
  ⟨fun h _ ↦ h, fun h ↦ h fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩

/-- Maximality of `generatedFinitaryConseq valid`: every finitary consequence relation `R` agreeing
with `valid` on `∅` is contained in `generatedFinitaryConseq valid`. -/
theorem generatedFinitaryConseq_max {F : Type u} [DecidableEq F] {valid : F → Prop}
    {R : Finset F → F → Prop} (hR : IsFinitaryConseqRel R)
    (hvalid : ∀ ψ : F, valid ψ ↔ R ∅ ψ) :
    ∀ (Γ : Finset F) (ψ : F), R Γ ψ → generatedFinitaryConseq valid Γ ψ := by
  intro Γ ψ hΓ hall
  have hS : ∀ γ ∈ Γ, R ∅ γ := fun γ hγ ↦ (hvalid γ).mp (hall γ hγ)
  have hΓu : R (Γ ∪ ∅) ψ := by simpa using hΓ
  exact (hvalid ψ).mpr (hR.cut_finset hS hΓu)

/-- The minimal finitary consequence relation agreeing with `valid` on `∅`, given by
`valid ψ ∨ ψ ∈ Γ`. -/
def minFinitaryConseq {F : Type u} (valid : F → Prop) (Γ : Finset F) (ψ : F) : Prop :=
  valid ψ ∨ ψ ∈ Γ

/-- Definitional unfolding of `minFinitaryConseq`. -/
theorem minFinitaryConseq_def {F : Type u} (valid : F → Prop) (Γ : Finset F) (ψ : F) :
    minFinitaryConseq valid Γ ψ = (valid ψ ∨ ψ ∈ Γ) := rfl

/-- `minFinitaryConseq valid` is a finitary consequence relation. -/
theorem isFinitaryConseqRel_minFinitaryConseq {F : Type u} [DecidableEq F]
    (valid : F → Prop) : IsFinitaryConseqRel (minFinitaryConseq valid) := by
  refine ⟨fun {Γ} {φ} hφ ↦ Or.inr hφ, fun {Γ} {Δ} {φ} hsub h ↦ h.imp_right fun hφ ↦ hsub hφ, ?_⟩
  intro Γ Δ φ ψ h1 h2
  rcases h2 with hψ | hψ
  · exact Or.inl hψ
  · rcases Finset.mem_insert.mp hψ with rfl | hψΔ
    · exact h1.imp_right fun hφΓ ↦ Finset.mem_union_left Δ hφΓ
    · exact Or.inr (Finset.mem_union_right Γ hψΔ)

/-- Validity is recovered from `minFinitaryConseq valid` on `∅`. -/
theorem valid_iff_empty_minFinitaryConseq {F : Type u} (valid : F → Prop) (ψ : F) :
    valid ψ ↔ minFinitaryConseq valid ∅ ψ :=
  ⟨Or.inl, fun h ↦ h.elim id fun hmem ↦ (Finset.notMem_empty _ hmem).elim⟩

/-- Witness that distinct finitary consequence relations can induce the same validity:
on `ℕ` with `valid n := (n = 0)`, `minFinitaryConseq valid` and `generatedFinitaryConseq valid`
both agree with `valid` on `∅`, yet differ on `{1} ⊢ 2`. -/
theorem exists_distinct_finitaryConseqRel_same_valid :
    ∃ (R₁ R₂ : Finset ℕ → ℕ → Prop) (valid : ℕ → Prop),
      IsFinitaryConseqRel R₁ ∧ IsFinitaryConseqRel R₂ ∧
      (∀ ψ, valid ψ ↔ R₁ ∅ ψ) ∧ (∀ ψ, valid ψ ↔ R₂ ∅ ψ) ∧
      R₂ {1} 2 ∧ ¬ R₁ {1} 2 := by
  refine ⟨minFinitaryConseq (fun n : ℕ ↦ n = 0), generatedFinitaryConseq (fun n : ℕ ↦ n = 0),
    fun n : ℕ ↦ n = 0, isFinitaryConseqRel_minFinitaryConseq _,
    isFinitaryConseqRel_generatedFinitaryConseq _, valid_iff_empty_minFinitaryConseq _,
    valid_iff_empty_generatedFinitaryConseq _, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℕ) = 0 := h 1 (Finset.mem_singleton_self 1)
    exact absurd h1 (by decide)
  · rintro (h | h) <;> simp_all

end FinitaryConseqRel

/-! ### Infinitary Consequence Relations (Appendix A) -/

section InfinitaryConseqRel

/-- An infinitary consequence relation `R : Set F → F → Prop` satisfying reflexivity (`φ ∈ Γ`),
monotonicity (`Γ ⊆ Δ`), and single-formula cut (`R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ`). -/
def IsInfinitaryConseqRel {F : Type u} (R : Set F → F → Prop) : Prop :=
  (∀ ⦃Γ : Set F⦄ ⦃φ : F⦄, φ ∈ Γ → R Γ φ) ∧
  (∀ ⦃Γ Δ : Set F⦄ ⦃φ : F⦄, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
  (∀ ⦃Γ Δ : Set F⦄ ⦃φ ψ : F⦄, R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ)

/-- Definitional unfolding of `IsInfinitaryConseqRel`. -/
theorem isInfinitaryConseqRel_def {F : Type u} (R : Set F → F → Prop) :
    IsInfinitaryConseqRel R =
      ((∀ ⦃Γ : Set F⦄ ⦃φ : F⦄, φ ∈ Γ → R Γ φ) ∧
      (∀ ⦃Γ Δ : Set F⦄ ⦃φ : F⦄, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
      (∀ ⦃Γ Δ : Set F⦄ ⦃φ ψ : F⦄, R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ)) := rfl

section InfinitaryConseqAPI

variable {F : Type u} {R : Set F → F → Prop}

/-- Reflexivity of an infinitary consequence relation: `φ ∈ Γ → R Γ φ`. -/
theorem IsInfinitaryConseqRel.refl (hR : IsInfinitaryConseqRel R) {Γ : Set F} {φ : F}
    (hφ : φ ∈ Γ) : R Γ φ :=
  hR.1 hφ

/-- Weakening / monotonicity of an infinitary consequence relation: `Γ ⊆ Δ → R Γ φ → R Δ φ`. -/
theorem IsInfinitaryConseqRel.mono (hR : IsInfinitaryConseqRel R) {Γ Δ : Set F} {φ : F}
    (hsub : Γ ⊆ Δ) (h : R Γ φ) : R Δ φ :=
  hR.2.1 hsub h

/-- Cut rule of an infinitary consequence relation: `R Γ φ → R (insert φ Δ) ψ → R (Γ ∪ Δ) ψ`. -/
theorem IsInfinitaryConseqRel.cut (hR : IsInfinitaryConseqRel R) {Γ Δ : Set F} {φ ψ : F}
    (h1 : R Γ φ) (h2 : R (insert φ Δ) ψ) : R (Γ ∪ Δ) ψ :=
  hR.2.2 h1 h2

/-- Multi-cut helper over any finite subset `S : Finset F` for an infinitary consequence relation.
-/
theorem IsInfinitaryConseqRel.cut_finset (hR : IsInfinitaryConseqRel R)
    {S : Finset F} {Δ : Set F} {ψ : F} (hS : ∀ γ ∈ S, R ∅ γ)
    (hRψ : R ((S : Set F) ∪ Δ) ψ) : R Δ ψ := by
  classical
  induction S using Finset.induction_on generalizing Δ with
  | empty =>
    simpa using hRψ
  | @insert a S _ ih =>
    rw [Finset.coe_insert, Set.insert_union] at hRψ
    have ha : R ∅ a := hS a (Finset.mem_insert_self a S)
    have hcut : R (∅ ∪ ((S : Set F) ∪ Δ)) ψ := hR.cut ha hRψ
    rw [Set.empty_union] at hcut
    exact ih (fun γ hγ ↦ hS γ (Finset.mem_insert_of_mem hγ)) hcut

end InfinitaryConseqAPI

/-- The infinitary consequence relation generated from a validity predicate `valid : F → Prop`:
`Γ ⊳ ψ` holds iff validity of every `γ ∈ Γ` implies validity of `ψ`. -/
def generatedInfinitaryConseq {F : Type u} (valid : F → Prop) (Γ : Set F) (ψ : F) : Prop :=
  (∀ γ ∈ Γ, valid γ) → valid ψ

/-- Definitional unfolding of `generatedInfinitaryConseq`. -/
theorem generatedInfinitaryConseq_def {F : Type u} (valid : F → Prop) (Γ : Set F) (ψ : F) :
    generatedInfinitaryConseq valid Γ ψ = ((∀ γ ∈ Γ, valid γ) → valid ψ) := rfl

/-- `generatedInfinitaryConseq valid` is an infinitary consequence relation. -/
theorem isInfinitaryConseqRel_generatedInfinitaryConseq {F : Type u} (valid : F → Prop) :
    IsInfinitaryConseqRel (generatedInfinitaryConseq valid) := by
  refine ⟨fun {Γ} {φ} hφ h ↦ h φ hφ, fun {Γ} {Δ} {φ} hsub hΓ hΔ ↦ hΓ fun γ hγ ↦ hΔ γ (hsub hγ), ?_⟩
  intro Γ Δ φ ψ h1 h2 hGD
  have hφ : valid φ := h1 fun γ hγ ↦ hGD γ (Set.mem_union_left Δ hγ)
  refine h2 fun γ hγ ↦ ?_
  rcases Set.mem_insert_iff.mp hγ with rfl | hγΔ
  · exact hφ
  · exact hGD γ (Set.mem_union_right Γ hγΔ)

/-- Validity is recovered from `generatedInfinitaryConseq valid` on `∅`. -/
theorem valid_iff_empty_generatedInfinitaryConseq {F : Type u} (valid : F → Prop) (ψ : F) :
    valid ψ ↔ generatedInfinitaryConseq valid ∅ ψ :=
  ⟨fun h _ ↦ h, fun h ↦ h fun _ hmem ↦ (Set.notMem_empty _ hmem).elim⟩

/-- The largest infinitary consequence relation agreeing with `valid` on `∅`:
`Γ ⊳ ψ` iff either `Γ` is finite and `(∀ γ ∈ Γ, valid γ) → valid ψ`, or `Γ` is infinite. -/
def maxInfinitaryConseq {F : Type u} (valid : F → Prop) (Γ : Set F) (ψ : F) : Prop :=
  (Γ.Finite ∧ ((∀ γ ∈ Γ, valid γ) → valid ψ)) ∨ Γ.Infinite

/-- Definitional unfolding of `maxInfinitaryConseq`. -/
theorem maxInfinitaryConseq_def {F : Type u} (valid : F → Prop) (Γ : Set F) (ψ : F) :
    maxInfinitaryConseq valid Γ ψ =
      ((Γ.Finite ∧ ((∀ γ ∈ Γ, valid γ) → valid ψ)) ∨ Γ.Infinite) := rfl

/-- `maxInfinitaryConseq valid` is an infinitary consequence relation. -/
theorem isInfinitaryConseqRel_maxInfinitaryConseq {F : Type u} (valid : F → Prop) :
    IsInfinitaryConseqRel (maxInfinitaryConseq valid) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro Γ φ hφ
    by_cases hfin : Γ.Finite
    · exact Or.inl ⟨hfin, fun h ↦ h φ hφ⟩
    · exact Or.inr hfin
  · intro Γ Δ φ hsub hΓ
    by_cases hΔ : Δ.Finite
    · have hΓfin : Γ.Finite := hΔ.subset hsub
      rcases hΓ with ⟨_, hcons⟩ | hinf
      · exact Or.inl ⟨hΔ, fun hhall ↦ hcons fun γ hγ ↦ hhall γ (hsub hγ)⟩
      · exact (hinf hΓfin).elim
    · exact Or.inr hΔ
  · intro Γ Δ φ ψ h1 h2
    by_cases hGD : (Γ ∪ Δ).Finite
    · have hΓfin : Γ.Finite := hGD.subset Set.subset_union_left
      have hΔfin : Δ.Finite := hGD.subset Set.subset_union_right
      have hiΔfin : (insert φ Δ).Finite := hΔfin.insert φ
      rcases h1 with ⟨_, h1'⟩ | h1inf
      · rcases h2 with ⟨_, h2'⟩ | h2inf
        · refine Or.inl ⟨hGD, fun hhall ↦ h2' fun γ hγ ↦ ?_⟩
          rcases Set.mem_insert_iff.mp hγ with rfl | hγΔ
          · exact h1' fun δ hδ ↦ hhall δ (Set.mem_union_left Δ hδ)
          · exact hhall γ (Set.mem_union_right Γ hγΔ)
        · exact (h2inf hiΔfin).elim
      · exact (h1inf hΓfin).elim
    · exact Or.inr hGD

/-- Validity is recovered from `maxInfinitaryConseq valid` on `∅`. -/
theorem valid_iff_empty_maxInfinitaryConseq {F : Type u} (valid : F → Prop) (ψ : F) :
    valid ψ ↔ maxInfinitaryConseq valid ∅ ψ := by
  constructor
  · intro h
    exact Or.inl ⟨Set.finite_empty, fun _ ↦ h⟩
  · rintro (⟨_, h⟩ | hinf)
    · exact h fun _ hmem ↦ (Set.notMem_empty _ hmem).elim
    · exact (hinf Set.finite_empty).elim

/-- Maximality of `maxInfinitaryConseq valid`: every infinitary consequence relation `R` agreeing
with `valid` on `∅` is contained in `maxInfinitaryConseq valid`. -/
theorem maxInfinitaryConseq_max {F : Type u} {valid : F → Prop} {R : Set F → F → Prop}
    (hR : IsInfinitaryConseqRel R) (hvalid : ∀ ψ : F, valid ψ ↔ R ∅ ψ) :
    ∀ (Γ : Set F) (ψ : F), R Γ ψ → maxInfinitaryConseq valid Γ ψ := by
  classical
  intro Γ ψ hΓ
  by_cases hfin : Γ.Finite
  · refine Or.inl ⟨hfin, fun hhall ↦ ?_⟩
    have hS : ∀ γ ∈ hfin.toFinset, R ∅ γ := fun γ hγ ↦
      (hvalid γ).mp (hhall γ (hfin.mem_toFinset.mp hγ))
    have hΓu : R ((hfin.toFinset : Set F) ∪ ∅) ψ := by
      simpa [hfin.coe_toFinset] using hΓ
    exact (hvalid ψ).mpr (hR.cut_finset hS hΓu)
  · exact Or.inr hfin

/-- Concrete counterexample on `ℕ`: for `valid n := 0 < n`, `maxInfinitaryConseq valid` relates
`Set.Ici 1` to `0`, whereas `generatedInfinitaryConseq valid` does not. -/
theorem maxInfinitaryConseq_nat_pos_Ici_zero :
    maxInfinitaryConseq (fun n : ℕ ↦ 0 < n) (Set.Ici 1) 0 :=
  Or.inr (Set.infinite_of_injective_forall_mem Nat.succ_injective fun _ ↦ Nat.succ_pos _)

/-- Negation of `generatedInfinitaryConseq (fun n : ℕ ↦ 0 < n) (Set.Ici 1) 0`. -/
theorem not_generatedInfinitaryConseq_nat_pos_Ici_zero :
    ¬ generatedInfinitaryConseq (fun n : ℕ ↦ 0 < n) (Set.Ici 1) 0 := by
  intro h
  exact Nat.lt_irrefl 0 (h fun _ hmem ↦ hmem)

/-- `generatedInfinitaryConseq` is not the largest infinitary consequence relation agreeing with
a validity predicate on `∅`. -/
theorem exists_infinitaryConseqRel_not_le_generatedInfinitaryConseq :
    ∃ (R : Set ℕ → ℕ → Prop) (valid : ℕ → Prop),
      IsInfinitaryConseqRel R ∧ (∀ ψ, valid ψ ↔ R ∅ ψ) ∧
      ∃ (Γ : Set ℕ) (ψ : ℕ), R Γ ψ ∧ ¬ generatedInfinitaryConseq valid Γ ψ :=
  ⟨maxInfinitaryConseq (fun n : ℕ ↦ 0 < n), fun n : ℕ ↦ 0 < n,
    isInfinitaryConseqRel_maxInfinitaryConseq _, valid_iff_empty_maxInfinitaryConseq _,
    Set.Ici 1, 0, maxInfinitaryConseq_nat_pos_Ici_zero,
    not_generatedInfinitaryConseq_nat_pos_Ici_zero⟩

end InfinitaryConseqRel

end Papers.arxiv_2302_09031
