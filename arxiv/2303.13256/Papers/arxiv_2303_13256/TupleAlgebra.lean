module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13256.Defs

/-!
# Cost-Size Tuple Algebras and Innermost Compatibility (`arXiv:2303.13256`, §3)

This module formalizes Section 3 (*Tuple Interpretations*, `main.tex:1038–1440`) of Liye Guo
and Deivid Vale, *"Analyzing Innermost Runtime Complexity Through Tuple Interpretations"*
(`arXiv:2303.13256`, EPTCS 376, pp. 34–48, 2023), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2303.13256».InterpKey`, `Papers.«arxiv-2303.13256».CostFuncCarrier`,
  `Papers.«arxiv-2303.13256».CostCarrier`, `Papers.«arxiv-2303.13256».SizeCarrier`,
  `Papers.«arxiv-2303.13256».TypeInterp`: Definition 3 (`def:cost-size-sets`,
  `main.tex:1039–1061`) and Definition 4 (`def:cost-size-fct`, `main.tex:1134–1141`).
* `Papers.«arxiv-2303.13256».semApp`: Definition 5 (`def:semantic-app`, `main.tex:1180–1187`),
  semantic application `f · x` of cost-size tuples.
* `Papers.«arxiv-2303.13256».CostSizeTupleAlgebra`, `Papers.«arxiv-2303.13256».Valuation`,
  `Papers.«arxiv-2303.13256».interp`: Definitions 6–7 (`def:cs-tuple-alg`, `def:term-int`,
  `main.tex:1217–1258`).
* `Papers.«arxiv-2303.13256».Subst.IsZeroCost`, `Papers.«arxiv-2303.13256».Valuation.substLift`:
  Definition 8 (`def:subst-lift`, `main.tex:1343–1348`).
* `Papers.«arxiv-2303.13256».IsCompatible`: Definition 9 (`def:comp-trs-tuple-alg`,
  `main.tex:1396–1399`).

## Main results

* `Papers.«arxiv-2303.13256».typeInterp_is_costSizeProduct` (`lemma:cs-sets-cs-tuple`),
  `Papers.«arxiv-2303.13256».semApp_type_sound` (`lemma:semApp-type-sound`),
  `Papers.«arxiv-2303.13256».interp_type_sound` (`lemma:cs-int-is-sound`).
* `Papers.«arxiv-2303.13256».interp_subst` (`lemma:sbst:lemma`): substitution lemma for
  zero-cost substitutions.
* `Papers.«arxiv-2303.13256».semApp_isStronglyMonotonic₂` (`lemma:sem-app-is-sm`): strong
  monotonicity of semantic application in both arguments.
* `Papers.«arxiv-2303.13256».innermost_compatibility` (`thm:innermost-compatibility`) and
  `Papers.«arxiv-2303.13256».constructor_trs_innermost_compatibility_nf`: sharp compatibility
  and innermost-termination theorems for TRSs with zero-cost normal forms and for all
  constructor TRSs with zero-cost constructors.
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib PaperLib.TermRewriting

universe u v w z

/-! ### Type interpretations as cost-size products (§3.1, `main.tex:1038–1208`) -/

/-- Definition 3 (`def:cost-size-sets`, `main.tex:1040–1042`): an interpretation key `J_B`
mapping each sort `ι ∈ B` to a quasi-ordered set `(J_B(ι), ⊒)` with a minimum element. -/
structure InterpKey (B : Type u) : Type (max u (z + 1)) where
  /-- Underlying size carrier `J_B(ι)` for each sort `ι`. -/
  carrier : B → Type z
  /-- Quasi-order with minimum on `J_B(ι)`. -/
  qoset : ∀ ι : B, QuasiOrderedSetWithMin (carrier ι)

section TypeInterpretation

variable {B : Type u} (key : InterpKey.{u, z} B)

/-- Recursive size carrier `S_σ` and its `QuasiOrderedSetWithMin` structure
(`def:cost-size-sets` & `lemma:cs-sets-cs-tuple`, `main.tex:1049–1076`):
`S_ι = J_B(ι)` and `S_{ι ⇒ τ} = S_ι ⟹ S_τ`. -/
abbrev sizePackage : SimpleType B → Σ (A : Type z), QuasiOrderedSetWithMin A
  | .base ι => ⟨key.carrier ι, key.qoset ι⟩
  | .arrow ι τ =>
    let dom := (key.qoset ι).toQuasiOrderedSet
    let cod := (sizePackage τ).2
    ⟨WeaklyMonotonicFun dom cod.toQuasiOrderedSet,
      PaperLib.TermRewriting.WeaklyMonotonicFun.pointwiseQuasiOrderedSetWithMin dom cod⟩

/-- Size domain `S_σ` of a simple type `σ` (`main.tex:1049–1050`). -/
abbrev SizeCarrier (σ : SimpleType B) : Type z :=
  (sizePackage key σ).1

/-- Lemma 2 (`lemma:cs-sets-cs-tuple`, size half, `main.tex:1065`): `(S_σ, ⊒)` is a
quasi-ordered set with a minimum element for every simple type `σ`. -/
@[expose]
def sizeQuasiOrderedSetWithMin (σ : SimpleType B) :
    QuasiOrderedSetWithMin (SizeCarrier key σ) :=
  (sizePackage key σ).2

/-- Quasi-order `(S_σ, ⊒)` on `SizeCarrier key σ`. -/
@[expose]
def sizeQuasiOrderedSet (σ : SimpleType B) : QuasiOrderedSet (SizeCarrier key σ) :=
  (sizeQuasiOrderedSetWithMin key σ).toQuasiOrderedSet

instance instFunLikeSizeCarrierArrow (ι : B) (τ : SimpleType B) :
    DFunLike (SizeCarrier key (.arrow ι τ)) (key.carrier ι) (fun _ ↦ SizeCarrier key τ) :=
  PaperLib.TermRewriting.WeaklyMonotonicFun.instFunLike
    (key.qoset ι).toQuasiOrderedSet (sizeQuasiOrderedSet key τ)

theorem sizeQuasiOrderedSet_base_ge (ι : B) (x y : key.carrier ι) :
    (sizeQuasiOrderedSet key (.base ι)).ge x y ↔ (key.qoset ι).ge x y :=
  Iff.rfl

@[simp]
theorem sizeQuasiOrderedSetWithMin_base_bot (ι : B) :
    (sizeQuasiOrderedSetWithMin key (.base ι)).bot = (key.qoset ι).bot :=
  rfl

theorem sizeQuasiOrderedSetWithMin_arrow_bot_apply (ι : B) (τ : SimpleType B)
    (x : key.carrier ι) :
    (sizeQuasiOrderedSetWithMin key (.arrow ι τ)).bot x =
      (sizeQuasiOrderedSetWithMin key τ).bot :=
  rfl

@[simp]
theorem sizeQuasiOrderedSetWithMin_arrow_bot_apply₂ (ι₁ ι₂ : B) (τ : SimpleType B)
    (x : key.carrier ι₁) (y : key.carrier ι₂) :
    ((sizeQuasiOrderedSetWithMin key (.arrow ι₁ (.arrow ι₂ τ))).bot x) y =
      (sizeQuasiOrderedSetWithMin key τ).bot :=
  rfl

/-- Recursive functional-cost carrier `F^c_σ` and its `QuasiOrderedSetWithMin` structure
(`def:cost-size-sets` & `lemma:cs-sets-cs-tuple`, `main.tex:1048–1076`):
`F^c_ι = unit` and `F^c_{ι ⇒ τ} = S_ι ⟹ C_τ`, where `C_τ = ℕ × F^c_τ`. -/
@[expose]
def costFuncPackage : SimpleType B → Σ (A : Type z), QuasiOrderedSetWithMin A
  | .base _ =>
    ⟨PUnit.{z + 1}, PaperLib.TermRewriting.unitQuasiOrderedSetWithMin.{z}⟩
  | .arrow ι τ =>
    let ih := costFuncPackage τ
    let cEwf :=
      PaperLib.TermRewriting.CostSizeProduct.extendedWellFoundedSet
        PaperLib.TermRewriting.natExtendedWellFoundedSet ih.2.toQuasiOrderedSet
    let cMin : QuasiOrderedSetWithMin
        (CostSizeProduct PaperLib.TermRewriting.natExtendedWellFoundedSet
          ih.2.toQuasiOrderedSet) :=
      { toQuasiOrderedSet := cEwf.toQuasiOrderedSet
        bot := ⟨0, ih.2.bot⟩
        ge_bot := fun p ↦ ⟨Nat.zero_le p.cost, ih.2.ge_bot p.size⟩ }
    let dom := (key.qoset ι).toQuasiOrderedSet
    ⟨WeaklyMonotonicFun dom cEwf.toQuasiOrderedSet,
      PaperLib.TermRewriting.WeaklyMonotonicFun.pointwiseQuasiOrderedSetWithMin dom cMin⟩

/-- Functional cost carrier `F^c_σ` (`main.tex:1049–1050`). -/
@[expose]
def CostFuncCarrier (σ : SimpleType B) : Type z :=
  (costFuncPackage key σ).1

/-- Quasi-order with minimum `(F^c_σ, ≥)` on `CostFuncCarrier key σ`. -/
@[expose]
def costFuncQuasiOrderedSetWithMin (σ : SimpleType B) :
    QuasiOrderedSetWithMin (CostFuncCarrier key σ) :=
  (costFuncPackage key σ).2

/-- Cost domain `C_σ = ℕ × F^c_σ` (`main.tex:1048`). For `c : CostCarrier key σ`, `c.cost : ℕ`
is the numeric cost part and `c.size : CostFuncCarrier key σ` is the functional cost part. -/
abbrev CostCarrier (σ : SimpleType B) : Type z :=
  CostSizeProduct PaperLib.TermRewriting.natExtendedWellFoundedSet
    (costFuncQuasiOrderedSetWithMin key σ).toQuasiOrderedSet

/-- Lemma 2 (`lemma:cs-sets-cs-tuple`, cost half, `main.tex:1064`): `(C_σ, >, ≥)` is an
extended well-founded set for every simple type `σ`. -/
@[expose]
def costExtendedWellFoundedSet (σ : SimpleType B) :
    ExtendedWellFoundedSet (CostCarrier key σ) :=
  PaperLib.TermRewriting.CostSizeProduct.extendedWellFoundedSet
    PaperLib.TermRewriting.natExtendedWellFoundedSet
    (costFuncQuasiOrderedSetWithMin key σ).toQuasiOrderedSet

instance instFunLikeCostFuncCarrierArrow (ι : B) (τ : SimpleType B) :
    DFunLike (CostFuncCarrier key (.arrow ι τ)) (key.carrier ι) (fun _ ↦ CostCarrier key τ) :=
  PaperLib.TermRewriting.WeaklyMonotonicFun.instFunLike
    (key.qoset ι).toQuasiOrderedSet (costExtendedWellFoundedSet key τ).toQuasiOrderedSet

/-- Canonical zero cost `0_σ = (0, ⊥_{F^c_σ}) ∈ C_σ` at any simple type `σ`. -/
@[expose]
def zeroCost (σ : SimpleType B) : CostCarrier key σ :=
  ⟨0, (costFuncQuasiOrderedSetWithMin key σ).bot⟩

@[simp]
theorem zeroCost_cost (σ : SimpleType B) : (zeroCost key σ).cost = 0 :=
  rfl

@[simp]
theorem zeroCost_arrow_apply (ι : B) (τ : SimpleType B) (x : key.carrier ι) :
    (zeroCost key (.arrow ι τ)).size x = zeroCost key τ :=
  rfl

@[simp]
theorem zeroCost_arrow_apply₂ (ι₁ ι₂ : B) (τ : SimpleType B)
    (x : key.carrier ι₁) (y : key.carrier ι₂) :
    (((zeroCost key (.arrow ι₁ (.arrow ι₂ τ))).size x).size y) = zeroCost key τ :=
  rfl

/-- `zeroCost key σ` is a minimum of `(C_σ, ≥)`. -/
theorem ge_zeroCost (σ : SimpleType B) (c : CostCarrier key σ) :
    (costExtendedWellFoundedSet key σ).ge c (zeroCost key σ) :=
  ⟨Nat.zero_le c.cost, (costFuncQuasiOrderedSetWithMin key σ).ge_bot c.size⟩

/-- Left compatibility `c₁ ≥ c₂ > c₃ ⟹ c₁ > c₃` on `CostCarrier key σ`. -/
theorem costCarrier_gt_of_ge_of_gt {σ : SimpleType B} {c₁ c₂ c₃ : CostCarrier key σ}
    (h₁₂ : (costExtendedWellFoundedSet key σ).ge c₁ c₂)
    (h₂₃ : (costExtendedWellFoundedSet key σ).gt c₂ c₃) :
    (costExtendedWellFoundedSet key σ).gt c₁ c₃ :=
  ⟨show c₃.cost < c₁.cost from lt_of_lt_of_le h₂₃.1 h₁₂.1,
    (costFuncQuasiOrderedSetWithMin key σ).ge_trans h₁₂.2 h₂₃.2⟩

/-- Definition 3 (`def:cost-size-sets`, `main.tex:1045`): the cost-size interpretation
`⦇σ⦈ = C_σ × S_σ` of a simple type `σ`. -/
abbrev TypeInterp (σ : SimpleType B) : Type z :=
  CostSizeProduct (costExtendedWellFoundedSet key σ) (sizeQuasiOrderedSet key σ)

/-- Lemma 2 (`lemma:cs-sets-cs-tuple`, `main.tex:1062–1068`): for every type `σ`,
`⦇σ⦈ = C_σ × S_σ` is a cost-size product and hence an extended well-founded set. -/
@[expose]
def typeInterpExtendedWellFoundedSet (σ : SimpleType B) :
    ExtendedWellFoundedSet (TypeInterp key σ) :=
  PaperLib.TermRewriting.CostSizeProduct.extendedWellFoundedSet
    (costExtendedWellFoundedSet key σ) (sizeQuasiOrderedSet key σ)

/-- Strict tuple comparison `u ≻ v` on `TypeInterp key σ`. -/
@[expose]
def tupleGt {σ : SimpleType B} (u v : TypeInterp key σ) : Prop :=
  (typeInterpExtendedWellFoundedSet key σ).gt u v

/-- Weak tuple comparison `u ≽ v` on `TypeInterp key σ`. -/
@[expose]
def tupleGe {σ : SimpleType B} (u v : TypeInterp key σ) : Prop :=
  (typeInterpExtendedWellFoundedSet key σ).ge u v

/-- Characterization of `tupleGt` at base sort `ι`: strict decrease of numeric cost `u.cost.cost >
v.cost.cost` and weak decrease of size `(key.qoset ι).ge u.size v.size`. -/
theorem tupleGt_base_iff {ι : B} {u v : TypeInterp key (.base ι)} :
    tupleGt key u v ↔ u.cost.cost > v.cost.cost ∧ (key.qoset ι).ge u.size v.size :=
  ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨hc, trivial⟩, hs⟩⟩

/-- Characterization of `tupleGe` at base sort `ι`: weak decrease of numeric cost and size. -/
theorem tupleGe_base_iff {ι : B} {u v : TypeInterp key (.base ι)} :
    tupleGe key u v ↔ u.cost.cost ≥ v.cost.cost ∧ (key.qoset ι).ge u.size v.size :=
  ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨hc, trivial⟩, hs⟩⟩

/-- Left compatibility `u ≽ v ≻ w ⟹ u ≻ w` on `TypeInterp key σ`. -/
theorem tupleGt_of_tupleGe_of_tupleGt {σ : SimpleType B} {u v w : TypeInterp key σ}
    (h₁ : tupleGe key u v) (h₂ : tupleGt key v w) :
    tupleGt key u w :=
  PaperLib.TermRewriting.CostSizeProduct.gt_of_ge_of_gt
    (fun hge hgt ↦ costCarrier_gt_of_ge_of_gt key hge hgt) h₁ h₂

/-- Statement form of Lemma 2 (`lemma:cs-sets-cs-tuple`, `main.tex:1062–1068`): for every type
`σ`, `(C_σ, >, ≥)` is an extended well-founded set, `(S_σ, ⊒)` is a quasi-ordered set with a
minimum, and `(⦇σ⦈, ≻, ≽)` is an extended well-founded cost-size product. -/
theorem typeInterp_is_costSizeProduct (σ : SimpleType B) :
    Relation.Terminating (costExtendedWellFoundedSet key σ).gt ∧
      (∀ s : SizeCarrier key σ,
        (sizeQuasiOrderedSetWithMin key σ).ge s (sizeQuasiOrderedSetWithMin key σ).bot) ∧
      Relation.Terminating (tupleGt key (σ := σ)) :=
  ⟨(costExtendedWellFoundedSet key σ).gt_terminating,
    (sizeQuasiOrderedSetWithMin key σ).ge_bot,
    (typeInterpExtendedWellFoundedSet key σ).gt_terminating⟩

/-- Definition 4 (`def:cost-size-fct`, `main.tex:1134–1141`): numeric cost component `n ∈ ℕ` of
a tuple `⟨(n, f^c), f^s⟩ ∈ ⦇σ⦈`. -/
@[expose]
def numericCost {σ : SimpleType B} (t : TypeInterp key σ) : ℕ :=
  t.cost.cost

@[simp]
theorem numericCost_eq {σ : SimpleType B} (t : TypeInterp key σ) :
    numericCost key t = t.cost.cost :=
  rfl

/-- Definition 4 (`def:cost-size-fct`, `main.tex:1134–1141`): functional cost component
`f^c ∈ F^c_σ` of `⟨(n, f^c), f^s⟩ ∈ ⦇σ⦈`. -/
@[expose]
def costFunction {σ : SimpleType B} (t : TypeInterp key σ) : CostFuncCarrier key σ :=
  t.cost.size

/-- Definition 4 (`def:cost-size-fct`, `main.tex:1134–1141`): size component `f^s ∈ S_σ` of
`⟨(n, f^c), f^s⟩ ∈ ⦇σ⦈`. -/
@[expose]
def sizeFunction {σ : SimpleType B} (t : TypeInterp key σ) : SizeCarrier key σ :=
  t.size

/-- Remark 1 (`main.tex:1202–1207`): for any base sort `ι`, `C_ι = ℕ × unit` is order-isomorphic
to `ℕ` under both `>` and `≥`. -/
@[expose]
def baseCostEquivNat (ι : B) : CostCarrier key (.base ι) ≃ ℕ where
  toFun c := c.cost
  invFun n := ⟨n, PUnit.unit⟩
  left_inv c := by
    rcases c with ⟨n, ⟨⟩⟩
    rfl
  right_inv _ := rfl

@[simp]
theorem baseCostEquivNat_apply (ι : B) (c : CostCarrier key (.base ι)) :
    baseCostEquivNat key ι c = c.cost :=
  rfl

@[simp]
theorem baseCostEquivNat_symm_apply (ι : B) (n : ℕ) :
    (baseCostEquivNat key ι).symm n = ⟨n, PUnit.unit⟩ :=
  rfl

@[simp]
theorem baseCostEquivNat_gt_iff (ι : B) (c₁ c₂ : CostCarrier key (.base ι)) :
    (costExtendedWellFoundedSet key (.base ι)).gt c₁ c₂ ↔
      baseCostEquivNat key ι c₁ > baseCostEquivNat key ι c₂ := by
  change (c₁.cost > c₂.cost ∧ True) ↔ c₁.cost > c₂.cost
  simp

@[simp]
theorem baseCostEquivNat_ge_iff (ι : B) (c₁ c₂ : CostCarrier key (.base ι)) :
    (costExtendedWellFoundedSet key (.base ι)).ge c₁ c₂ ↔
      baseCostEquivNat key ι c₁ ≥ baseCostEquivNat key ι c₂ := by
  change (c₁.cost ≥ c₂.cost ∧ True) ↔ c₁.cost ≥ c₂.cost
  simp

/-- Construct a base-sort tuple `⟨m, x^s⟩ ∈ ⦇ι⦈` (`main.tex:1206`). -/
@[expose]
def mkBaseTuple {ι : B} (m : ℕ) (xs : key.carrier ι) : TypeInterp key (.base ι) :=
  ⟨⟨m, PUnit.unit⟩, xs⟩

@[simp]
theorem mkBaseTuple_cost_cost {ι : B} (m : ℕ) (xs : key.carrier ι) :
    (mkBaseTuple key m xs).cost.cost = m :=
  rfl

@[simp]
theorem mkBaseTuple_size {ι : B} (m : ℕ) (xs : key.carrier ι) :
    (mkBaseTuple key m xs).size = xs :=
  rfl

@[simp]
theorem isZeroCost_mkBaseTuple_zero {ι : B} (xs : key.carrier ι) :
    (mkBaseTuple key 0 xs).cost = zeroCost key (.base ι) :=
  rfl

/-- Definition 5 (`def:semantic-app`, `main.tex:1180–1187`): semantic application `f · x ∈ ⦇τ⦈`
of `f = ⟨(n, f^c), f^s⟩ ∈ ⦇ι ⇒ τ⦈` to `x = ⟨(m, U), x^s⟩ ∈ ⦇ι⦈`, yielding
`⟨(n + m + k, h), f^s(x^s)⟩` where `f^c(x^s) = (k, h)`. -/
@[expose]
def semApp {ι : B} {τ : SimpleType B}
    (f : TypeInterp key (.arrow ι τ)) (x : TypeInterp key (.base ι)) :
    TypeInterp key τ :=
  let kh : CostCarrier key τ := f.cost.size x.size
  ⟨⟨f.cost.cost + x.cost.cost + kh.cost, kh.size⟩, f.size x.size⟩

@[simp]
theorem semApp_cost_cost {ι : B} {τ : SimpleType B}
    (f : TypeInterp key (.arrow ι τ)) (x : TypeInterp key (.base ι)) :
    (semApp key f x).cost.cost =
      f.cost.cost + x.cost.cost + (f.cost.size x.size).cost :=
  rfl

@[simp]
theorem semApp_cost_size {ι : B} {τ : SimpleType B}
    (f : TypeInterp key (.arrow ι τ)) (x : TypeInterp key (.base ι)) :
    (semApp key f x).cost.size = (f.cost.size x.size).size :=
  rfl

@[simp]
theorem semApp_size {ι : B} {τ : SimpleType B}
    (f : TypeInterp key (.arrow ι τ)) (x : TypeInterp key (.base ι)) :
    (semApp key f x).size = f.size x.size :=
  rfl

/-- Lemma 3 (`lemma:semApp-type-sound`, `main.tex:1196–1200`): semantic application conforms to
types (`f ∈ ⦇ι ⇒ τ⦈` and `x ∈ ⦇ι⦈` yield `f · x ∈ ⦇τ⦈` with the exact components of
Definition 5). -/
theorem semApp_type_sound {ι : B} {τ : SimpleType B}
    (f : TypeInterp key (.arrow ι τ)) (x : TypeInterp key (.base ι)) :
    (semApp key f x).cost.cost =
        f.cost.cost + x.cost.cost + (f.cost.size x.size).cost ∧
      (semApp key f x).cost.size = (f.cost.size x.size).size ∧
      (semApp key f x).size = f.size x.size :=
  ⟨rfl, rfl, rfl⟩

/-- Lemma 6 (`lemma:sem-app-is-sm`, `main.tex:1353–1394`): the semantic application functional
`App(f, x) = f · x` is strongly monotonic in both arguments:
(i) `f ≻ g ∧ x ≽ y ⟹ f · x ≻ g · y`;
(ii) `f ≽ g ∧ x ≻ y ⟹ f · x ≻ g · y`;
(iii) `f ≽ g ∧ x ≽ y ⟹ f · x ≽ g · y`. -/
theorem semApp_isStronglyMonotonic₂ (ι : B) (τ : SimpleType B) :
    IsStronglyMonotonic₂
      (typeInterpExtendedWellFoundedSet key (.arrow ι τ))
      (typeInterpExtendedWellFoundedSet key (.base ι))
      (typeInterpExtendedWellFoundedSet key τ)
      (semApp key (ι := ι) (τ := τ)) := by
  have haux :
      ∀ {f g : TypeInterp key (.arrow ι τ)} {x y : TypeInterp key (.base ι)},
        (costFuncQuasiOrderedSetWithMin key (.arrow ι τ)).ge f.cost.size g.cost.size →
        (sizeQuasiOrderedSet key (.arrow ι τ)).ge f.size g.size →
        (sizeQuasiOrderedSet key (.base ι)).ge x.size y.size →
        (costExtendedWellFoundedSet key τ).ge (f.cost.size x.size) (g.cost.size y.size) ∧
          (sizeQuasiOrderedSet key τ).ge (f.size x.size) (g.size y.size) := by
    intro f g x y hfc hfs hxs
    have hc₁ : (costExtendedWellFoundedSet key τ).ge
        (f.cost.size x.size) (f.cost.size y.size) :=
      WeaklyMonotonicFun.map_ge f.cost.size hxs
    have hc₂ : (costExtendedWellFoundedSet key τ).ge
        (f.cost.size y.size) (g.cost.size y.size) := hfc y.size
    have hs₁ : (sizeQuasiOrderedSet key τ).ge (f.size x.size) (f.size y.size) :=
      WeaklyMonotonicFun.map_ge f.size hxs
    have hs₂ : (sizeQuasiOrderedSet key τ).ge (f.size y.size) (g.size y.size) := hfs y.size
    exact ⟨(costExtendedWellFoundedSet key τ).ge_trans hc₁ hc₂,
      (sizeQuasiOrderedSet key τ).ge_trans hs₁ hs₂⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f g x y hfg hxy
    obtain ⟨⟨hfn, hfc⟩, hfs⟩ := hfg
    obtain ⟨⟨hxm, _⟩, hxs⟩ := hxy
    obtain ⟨⟨hk, hh⟩, hs⟩ := haux hfc hfs hxs
    have hfn' : f.cost.cost > g.cost.cost := hfn
    have hxm' : x.cost.cost ≥ y.cost.cost := hxm
    have hk' : (f.cost.size x.size).cost ≥ (g.cost.size y.size).cost := hk
    refine ⟨⟨?_, hh⟩, hs⟩
    change f.cost.cost + x.cost.cost + (f.cost.size x.size).cost >
      g.cost.cost + y.cost.cost + (g.cost.size y.size).cost
    omega
  · intro f g x y hfg hxy
    obtain ⟨⟨hfn, hfc⟩, hfs⟩ := hfg
    obtain ⟨⟨hxm, _⟩, hxs⟩ := hxy
    obtain ⟨⟨hk, hh⟩, hs⟩ := haux hfc hfs hxs
    have hfn' : f.cost.cost ≥ g.cost.cost := hfn
    have hxm' : x.cost.cost > y.cost.cost := hxm
    have hk' : (f.cost.size x.size).cost ≥ (g.cost.size y.size).cost := hk
    refine ⟨⟨?_, hh⟩, hs⟩
    change f.cost.cost + x.cost.cost + (f.cost.size x.size).cost >
      g.cost.cost + y.cost.cost + (g.cost.size y.size).cost
    omega
  · intro f g x y hfg hxy
    obtain ⟨⟨hfn, hfc⟩, hfs⟩ := hfg
    obtain ⟨⟨hxm, _⟩, hxs⟩ := hxy
    obtain ⟨⟨hk, hh⟩, hs⟩ := haux hfc hfs hxs
    have hfn' : f.cost.cost ≥ g.cost.cost := hfn
    have hxm' : x.cost.cost ≥ y.cost.cost := hxm
    have hk' : (f.cost.size x.size).cost ≥ (g.cost.size y.size).cost := hk
    refine ⟨⟨?_, hh⟩, hs⟩
    change f.cost.cost + x.cost.cost + (f.cost.size x.size).cost ≥
      g.cost.cost + y.cost.cost + (g.cost.size y.size).cost
    omega

end TypeInterpretation

/-! ### Cost-size tuple algebras, valuations, and term interpretation (§3.2,
  `main.tex:1209–1330`) -/

/-- Definition 6 (`def:cs-tuple-alg`, `main.tex:1217–1234`): a cost-size tuple algebra
`(⦇·⦈, J)` over a syntax signature `(B, F, ar)` consists of an interpretation key inducing
the cost-size products `{⦇σ⦈}_{σ ∈ T_B}` together with an interpretation `J_f ∈ ⦇ar(f)⦈`
for each symbol `f ∈ F`. -/
structure CostSizeTupleAlgebra {B : Type u} {F : Type v}
    (sig : SyntaxSignature B F) : Type (max u v (z + 1)) where
  /-- Underlying sort interpretation key `J_B`. -/
  key : InterpKey.{u, z} B
  /-- Symbol interpretation `J_f ∈ ⦇ar(f)⦈`. -/
  symInterp : ∀ f : F, TypeInterp key (sig.arity f)

section TermInterpretation

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}

/-- A tuple `v ∈ ⦇σ⦈` has zero cost (`v.cost = 0_σ`, i.e. `e₀ = ⋯ = eₘ = 0` in form (1),
`main.tex:1246, 1276–1287, 1308–1310`). At a base sort `ι`, this reduces to numeric cost `0`
(`v = ⟨(0, U), x^s⟩`). -/
@[expose]
def IsZeroCostTuple (key : InterpKey.{u, z} B) {σ : SimpleType B}
    (v : TypeInterp key σ) : Prop :=
  v.cost = zeroCost key σ

@[simp]
theorem isZeroCostTuple_base_iff {key : InterpKey.{u, z} B} {ι : B}
    (v : TypeInterp key (.base ι)) :
    IsZeroCostTuple key v ↔ v.cost.cost = 0 :=
  ⟨fun h ↦ congrArg CostSizeProduct.cost h, fun h ↦ by
    rcases v with ⟨⟨n, ⟨⟩⟩, xs⟩
    dsimp at h
    subst h
    rfl⟩

/-- `⟨zeroCost, ⊥⟩` has zero cost at every type `σ`. -/
theorem isZeroCostTuple_zeroCost_pair (key : InterpKey.{u, z} B) (σ : SimpleType B)
    (sz : SizeCarrier key σ) :
    IsZeroCostTuple key (⟨zeroCost key σ, sz⟩ : TypeInterp key σ) :=
  rfl

/-- Semantic application of a zero-cost function tuple to a zero-cost argument tuple produces
a zero-cost tuple. -/
theorem isZeroCostTuple_semApp {key : InterpKey.{u, z} B} {ι : B} {τ : SimpleType B}
    {f : TypeInterp key (.arrow ι τ)} {x : TypeInterp key (.base ι)}
    (hf : IsZeroCostTuple key f) (hx : IsZeroCostTuple key x) :
    IsZeroCostTuple key (semApp key f x) := by
  rw [IsZeroCostTuple] at hf hx ⊢
  have hfn : f.cost.cost = 0 := congrArg CostSizeProduct.cost hf
  have hfc : f.cost.size = (costFuncQuasiOrderedSetWithMin key (.arrow ι τ)).bot :=
    congrArg CostSizeProduct.size hf
  have hxm : x.cost.cost = 0 := congrArg CostSizeProduct.cost hx
  refine CostSizeProduct.ext ?_ ?_
  · dsimp [semApp, zeroCost]
    rw [hfn, hxm, hfc]
    rfl
  · dsimp [semApp, zeroCost]
    rw [hfc]
    rfl

/-- Definition 7 (`def:term-int`, `main.tex:1242–1247`): a valuation `α` maps each variable
`x : ι` to a zero-cost tuple `⟨0, x^s⟩ ∈ ⦇ι⦈`. -/
@[ext]
structure Valuation (J : CostSizeTupleAlgebra.{u, v, z} sig) (V : B → Type w) :
    Type (max u w z) where
  /-- Tuple assigned to variable `x : V ι`. -/
  toFun : ∀ {ι : B}, V ι → TypeInterp J.key (.base ι)
  /-- Every variable is interpreted as a zero-cost tuple (`main.tex:1246`). -/
  zero_cost : ∀ {ι : B} (x : V ι), IsZeroCostTuple J.key (toFun x)

/-- Construct a `Valuation` directly from variable sizes `x ↦ x^s ∈ J_B(ι)`. -/
@[expose]
def Valuation.ofSizes (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (sz : ∀ {ι : B}, V ι → J.key.carrier ι) :
    Valuation J V where
  toFun x := mkBaseTuple J.key 0 (sz x)
  zero_cost _ := rfl

@[simp]
theorem Valuation.ofSizes_toFun (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (sz : ∀ {ι : B}, V ι → J.key.carrier ι) {ι : B} (x : V ι) :
    (Valuation.ofSizes J sz).toFun x = mkBaseTuple J.key 0 (sz x) :=
  rfl

/-- Canonical minimum valuation assigning `⟨0, ⊥_ι⟩` to every variable. -/
@[expose]
def Valuation.default (J : CostSizeTupleAlgebra.{u, v, z} sig) (V : B → Type w) :
    Valuation J V :=
  Valuation.ofSizes J fun {_} _ ↦ (J.key.qoset _).bot

@[simp]
theorem Valuation.default_toFun (J : CostSizeTupleAlgebra.{u, v, z} sig)
    {ι : B} (x : V ι) :
    (Valuation.default J V).toFun x = mkBaseTuple J.key 0 (J.key.qoset ι).bot :=
  rfl

/-- Definition 7 (`def:term-int`, `main.tex:1248–1257`): compositional interpretation
`⟦s⟧_α^J ∈ ⦇σ⦈` of a term `s : σ` under valuation `α`. -/
@[expose]
def interp (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V) :
    ∀ {σ : SimpleType B}, Term sig V σ → TypeInterp J.key σ
  | _, .sym f => J.symInterp f
  | _, .var x => α.toFun x
  | _, .app s t => semApp J.key (interp J α s) (interp J α t)

@[simp]
theorem interp_sym (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V) (f : F) :
    interp J α (.sym f) = J.symInterp f :=
  rfl

@[simp]
theorem interp_var (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V)
    {ι : B} (x : V ι) :
    interp J α (.var x) = α.toFun x :=
  rfl

@[simp]
theorem interp_app (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V)
    {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    interp J α (.app s t) = semApp J.key (interp J α s) (interp J α t) :=
  rfl

/-- `interp J α s` depends only on the values of `α` on `s.vars`. -/
theorem interp_congr_vars {J : CostSizeTupleAlgebra.{u, v, z} sig}
    {α₁ α₂ : Valuation J V} {σ : SimpleType B} (s : Term sig V σ)
    (h : ∀ {ι : B} (x : V ι), (⟨ι, x⟩ : Σ κ, V κ) ∈ s.vars → α₁.toFun x = α₂.toFun x) :
    interp J α₁ s = interp J α₂ s := by
  induction s with
  | sym _ => rfl
  | var x => exact h x (Set.mem_singleton _)
  | app u v ihu ihv =>
    simp only [interp_app]
    rw [ihu fun x hx ↦ h x (Or.inl hx), ihv fun x hx ↦ h x (Or.inr hx)]

/-- For any ground term `s`, `interp J α s` is independent of the valuation `α`. -/
theorem interp_eq_of_isGround {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (α₁ α₂ : Valuation J V) {σ : SimpleType B} {s : Term sig V σ} (hs : s.IsGround) :
    interp J α₁ s = interp J α₂ s := by
  refine interp_congr_vars s fun x hx ↦ ?_
  rw [Term.isGround_iff] at hs
  rw [hs] at hx
  cases hx

/-- Lemma 4 (`lemma:cs-int-is-sound`, `main.tex:1267–1270`): term interpretation conforms with
types — if a pre-term `p` satisfies `p : σ` (`p.HasType sig σ`), its canonical term
interpretation lies in `⦇σ⦈` and unfolds compositionally on symbols, variables, and
applications. -/
theorem interp_type_sound (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V) :
    (∀ f : F, interp J α (.sym f) = J.symInterp f) ∧
      (∀ {ι : B} (x : V ι), interp J α (.var x) = α.toFun x) ∧
      (∀ {ι : B} {τ : SimpleType B} (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)),
        interp J α (.app s t) = semApp J.key (interp J α s) (interp J α t)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ### Substitution lemma and compatibility theorem (§3.3, `main.tex:1331–1439`) -/

/-- Definition 8 (`def:subst-lift`, `main.tex:1343–1346`): a substitution `γ` is zero-cost under
valuation `α` if `⟦γ(x)⟧_α^J` is a zero-cost tuple for every variable `x`. -/
@[expose]
def Subst.IsZeroCost (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V)
    (γ : Subst sig V) : Prop :=
  ∀ {ι : B} (x : V ι), IsZeroCostTuple J.key (interp J α (γ.toFun x))

theorem Subst.isZeroCost_iff {J : CostSizeTupleAlgebra.{u, v, z} sig} {α : Valuation J V}
    {γ : Subst sig V} :
    γ.IsZeroCost J α ↔
      ∀ {ι : B} (x : V ι), IsZeroCostTuple J.key (interp J α (γ.toFun x)) :=
  Iff.rfl

theorem Subst.id_isZeroCost (J : CostSizeTupleAlgebra.{u, v, z} sig) (α : Valuation J V) :
    (Subst.id (sig := sig) (V := V)).IsZeroCost J α :=
  fun x ↦ α.zero_cost x

/-- Definition 8 (`def:subst-lift`, `main.tex:1346–1348`): lifted valuation `α^γ = ⟦γ(·)⟧_α^J`
associated with a zero-cost substitution `γ`. -/
@[expose]
def Valuation.substLift {J : CostSizeTupleAlgebra.{u, v, z} sig} (α : Valuation J V)
    (γ : Subst sig V) (hγ : γ.IsZeroCost J α) :
    Valuation J V where
  toFun x := interp J α (γ.toFun x)
  zero_cost x := hγ x

@[simp]
theorem Valuation.substLift_toFun {J : CostSizeTupleAlgebra.{u, v, z} sig} (α : Valuation J V)
    (γ : Subst sig V) (hγ : γ.IsZeroCost J α) {ι : B} (x : V ι) :
    (α.substLift γ hγ).toFun x = interp J α (γ.toFun x) :=
  rfl

/-- Lemma 5 (`lemma:sbst:lemma`, `main.tex:1349–1351`): if `γ` is a zero-cost substitution under
valuation `α`, then `⟦sγ⟧_α^J = ⟦s⟧_{α^γ}^J` for every term `s`. -/
theorem interp_subst {J : CostSizeTupleAlgebra.{u, v, z} sig} (α : Valuation J V)
    (γ : Subst sig V) (hγ : γ.IsZeroCost J α)
    {σ : SimpleType B} (s : Term sig V σ) :
    interp J α (s.subst γ) = interp J (α.substLift γ hγ) s := by
  induction s with
  | sym _ => rfl
  | var _ => rfl
  | app u v ihu ihv => simp only [Term.subst_app, interp_app, ihu, ihv]

/-- Definition 9 (`def:comp-trs-tuple-alg`, `main.tex:1396–1399`): a TRS `R` is compatible with
a cost-size tuple algebra `J` if `⟦ℓ⟧_α^J ≻ ⟦r⟧_α^J` for all rules `ℓ → r ∈ R` and all
valuations `α`. -/
@[expose]
def IsCompatible (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig) : Prop :=
  ∀ ρ ∈ R, ∀ α : Valuation J V, tupleGt J.key (interp J α ρ.lhs) (interp J α ρ.rhs)

/-- Condition that every base-sort normal form of `R` is interpreted as a zero-cost tuple under
`α` (implicitly assumed in the base case of the proof of Theorem 1, `main.tex:1408–1411`, where
Lemma 5 is applied to `γ` when all proper subterms of `ℓγ` are in `R`-normal form). -/
@[expose]
def HasZeroCostNormalForms (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (α : Valuation J V) : Prop :=
  ∀ {ι : B} (u : Term sig V (.base ι)),
    IsNormalForm R u → IsZeroCostTuple J.key (interp J α u)

/-- Every constructor `c ∈ C` is assigned zero cost (`e₀ = ⋯ = eₘ = 0` in form (1),
`main.tex:1308–1310`, `1837`, `1954`). -/
@[expose]
def HasZeroCostConstructors (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig) : Prop :=
  ∀ c : F, IsConstructor R c → IsZeroCostTuple J.key (J.symInterp c)

/-- Under `HasZeroCostConstructors R J`, every constructor spine (and in particular every data
term) has zero cost under every valuation `α`. -/
theorem IsConstructorSpine.isZeroCostTuple {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig} (hzc : HasZeroCostConstructors R J)
    (α : Valuation J V) {σ : SimpleType B} {s : Term sig V σ}
    (hs : IsConstructorSpine R s) :
    IsZeroCostTuple J.key (interp J α s) := by
  induction hs with
  | @sym c hc => exact hzc c hc
  | app _ _ ih₁ ih₂ => exact isZeroCostTuple_semApp ih₁ ih₂

/-- Theorem 1 (`thm:innermost-compatibility`, `main.tex:1401–1439`, exact repaired statement):
if `R` is compatible with `J` and base-sort `R`-normal forms have zero cost under `α`
(`HasZeroCostNormalForms R J α`), then every innermost step `s →_R^i t` satisfies
`⟦s⟧_α^J ≻ ⟦t⟧_α^J`. -/
theorem innermost_compatibility {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (hcomp : IsCompatible R J) (α : Valuation J V) (hnf_zero : HasZeroCostNormalForms R J α)
    {σ : SimpleType B} {s t : Term sig V σ} (hstep : InnermostStep R s t) :
    tupleGt J.key (interp J α s) (interp J α t) := by
  induction hstep with
  | root ρ hρ γ hnf =>
    let γ' : Subst sig V := Subst.ofFiniteMap ρ.lhs.vars ρ.lhs.vars_finite γ.toFun
    have hγ'_lhs : ρ.lhs.subst γ = ρ.lhs.subst γ' :=
      Term.subst_congr ρ.lhs fun x hx ↦ (Subst.ofFiniteMap_apply_mem _ _ _ hx).symm
    have hγ'_rhs : ρ.rhs.subst γ = ρ.rhs.subst γ' :=
      Term.subst_congr ρ.rhs fun x hx ↦
        (Subst.ofFiniteMap_apply_mem _ _ _ (ρ.vars_rhs_subset hx)).symm
    have hzc : γ'.IsZeroCost J α := by
      intro ι x
      by_cases hx : (⟨ι, x⟩ : Σ κ, V κ) ∈ ρ.lhs.vars
      · rw [Subst.ofFiniteMap_apply_mem _ _ _ hx]
        have hprop : IsProperSubterm (.var x) ρ.lhs :=
          isProperSubterm_var_of_headSymbol_isSome (by simp [ρ.lhs_head]) hx
        exact hnf_zero (γ.toFun x) (hnf (γ.toFun x) (hprop.subst γ))
      · rw [Subst.ofFiniteMap_apply_notMem _ _ _ hx]
        exact α.zero_cost x
    rw [hγ'_lhs, hγ'_rhs, interp_subst α γ' hzc, interp_subst α γ' hzc]
    exact hcomp ρ hρ (α.substLift γ' hzc)
  | app_left v _ ih =>
    exact (semApp_isStronglyMonotonic₂ J.key _ _).1 ih
      ((typeInterpExtendedWellFoundedSet J.key _).ge_refl _)
  | app_right u _ ih =>
    exact (semApp_isStronglyMonotonic₂ J.key _ _).2.1
      ((typeInterpExtendedWellFoundedSet J.key _).ge_refl _) ih

/-- General termination criterion via tuple interpretations: if `Φ : ∀ {σ}, Term sig V σ →
TypeInterp key σ` strictly decreases along `Rel`, then `PackedStep Rel` is terminating. -/
theorem terminating_packedStep_of_tupleGt {key : InterpKey.{u, z} B}
    {Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop}
    (Φ : ∀ {σ : SimpleType B}, Term sig V σ → TypeInterp key σ)
    (hstep : ∀ {σ : SimpleType B} {s t : Term sig V σ}, Rel s t → tupleGt key (Φ s) (Φ t)) :
    Relation.Terminating (PackedStep @Rel) := by
  let ltTuple : (Σ σ : SimpleType B, TypeInterp key σ) →
      (Σ σ : SimpleType B, TypeInterp key σ) → Prop :=
    fun q p ↦ ∃ h : p.1 = q.1, tupleGt key (h ▸ p.2) q.2
  have hwf_lt : WellFounded ltTuple :=
    WellFounded.intro fun p ↦ by
      rcases p with ⟨σ, v⟩
      have hwf := (typeInterpExtendedWellFoundedSet key σ).gt_terminating.apply v
      induction hwf with
      | intro w _ ih =>
        refine Acc.intro (r := ltTuple) ⟨σ, w⟩ fun q hq ↦ ?_
        rcases q with ⟨τ, u⟩
        rcases hq with ⟨hEq, hgt⟩
        dsimp at hEq hgt
        subst hEq
        exact ih u hgt
  refine Subrelation.wf
    (r := InvImage ltTuple (fun p : PackedTerm sig V ↦ ⟨p.1, Φ p.2⟩)) ?_
    (InvImage.wf _ hwf_lt)
  intro q p hpq
  cases hpq with
  | mk hs => exact ⟨rfl, hstep hs⟩

/-- Corollary of Theorem 1: under `IsCompatible R J` and `HasZeroCostNormalForms R J α`, the
innermost rewrite relation `InnermostStep R` is terminating and every base-sort term `s` has
innermost derivation height at most `numericCost (⟦s⟧_α^J)`. -/
theorem innermost_terminating_and_dh_le_of_zeroCostNormalForms
    {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (hcomp : IsCompatible R J) (α : Valuation J V) (hnf_zero : HasZeroCostNormalForms R J α) :
    Relation.Terminating (PackedStep (InnermostStep R)) ∧
      ∀ {ι : B} (s : Term sig V (.base ι)),
        termDerivationHeight (InnermostStep R) s ≤ (numericCost J.key (interp J α s) : ℕ∞) := by
  refine ⟨terminating_packedStep_of_tupleGt (interp J α)
    (innermost_compatibility hcomp α hnf_zero), fun {ι} s ↦ ?_⟩
  refine PaperLib.TermRewriting.derivationHeight_le_of_step_measure
    (fun u ↦ numericCost J.key (interp J α u)) fun x y _ hxy ↦ ?_
  exact (innermost_compatibility hcomp α hnf_zero hxy).1.1

/-! ### General Constructor-TRS Compatibility (zero-cost constructors, arbitrary normal forms) -/

/-- A constructor pattern is built solely from constructors `c ∈ C` and variables `x ∈ X`
(no defined symbols inside pattern subterms). -/
inductive IsConstructorPattern (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Prop
  /-- Constructor symbol `c ∈ C`. -/
  | sym {c : F} (hc : IsConstructor R c) : IsConstructorPattern R (.sym c)
  /-- Variable `x ∈ X_ι`. -/
  | var {ι : B} (x : V ι) : IsConstructorPattern R (.var x)
  /-- Application of constructor patterns. -/
  | app {ι : B} {τ : SimpleType B}
      {s : Term sig V (.arrow ι τ)} {t : Term sig V (.base ι)} :
      IsConstructorPattern R s → IsConstructorPattern R t → IsConstructorPattern R (.app s t)

/-- Left-hand-side spine of a constructor TRS rule `f p₁ … pₖ`: headed by a symbol `f ∈ F` with
all arguments `p₁, …, pₖ` being constructor patterns. -/
inductive IsConstructorLHS (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Prop
  /-- Head symbol `f ∈ F`. -/
  | sym (f : F) : IsConstructorLHS R (.sym f)
  /-- Application to a constructor-pattern argument `p`. -/
  | app {ι : B} {τ : SimpleType B}
      {s : Term sig V (.arrow ι τ)} {p : Term sig V (.base ι)} :
      IsConstructorLHS R s → IsConstructorPattern R p → IsConstructorLHS R (.app s p)

/-- A TRS `R` is a constructor TRS if every rule `ℓ → r ∈ R` has `ℓ = f p₁ … pₖ` where each
argument `pᵢ` contains only constructors and variables. -/
@[expose]
def IsConstructorTRS (R : TRS sig V) : Prop :=
  ∀ ρ ∈ R, IsConstructorLHS R ρ.lhs

/-- Reset the numeric cost of a base-sort tuple `⟨(n, U), s⟩` to `0`, leaving arrow-type tuples
unchanged. -/
@[expose]
def zeroBaseCost (key : InterpKey.{u, z} B) :
    ∀ {σ : SimpleType B}, TypeInterp key σ → TypeInterp key σ
  | .base _, ⟨⟨_, u⟩, sz⟩ => ⟨⟨0, u⟩, sz⟩
  | .arrow _ _, v => v

theorem zeroBaseCost_base (key : InterpKey.{u, z} B) {ι : B} (n : ℕ) (u : PUnit)
    (sz : SizeCarrier key (.base ι)) :
    zeroBaseCost key (⟨⟨n, u⟩, sz⟩ : TypeInterp key (.base ι)) = ⟨⟨0, u⟩, sz⟩ :=
  rfl

@[simp]
theorem zeroBaseCost_mkBaseTuple (key : InterpKey.{u, z} B) {ι : B} (m : ℕ)
    (xs : key.carrier ι) :
    zeroBaseCost key (mkBaseTuple key m xs) = mkBaseTuple key 0 xs :=
  rfl

@[simp]
theorem zeroBaseCost_arrow (key : InterpKey.{u, z} B) {ι : B} {τ : SimpleType B}
    (v : TypeInterp key (.arrow ι τ)) :
    zeroBaseCost key v = v :=
  rfl

/-- `zeroBaseCost` preserves `.size` and `.cost.size` and satisfies `v ≽ zeroBaseCost v`. -/
theorem tupleGe_zeroBaseCost (key : InterpKey.{u, z} B) {σ : SimpleType B}
    (v : TypeInterp key σ) :
    tupleGe key v (zeroBaseCost key v) ∧
      (zeroBaseCost key v).size = v.size ∧
      (zeroBaseCost key v).cost.size = v.cost.size := by
  cases σ with
  | base ι =>
    rcases v with ⟨⟨n, u⟩, sz⟩
    exact ⟨⟨⟨Nat.zero_le n, trivial⟩, (sizeQuasiOrderedSet key (.base ι)).ge_refl sz⟩, rfl, rfl⟩
  | arrow ι τ =>
    exact ⟨(typeInterpExtendedWellFoundedSet key (.arrow ι τ)).ge_refl v, rfl, rfl⟩

private theorem zeroBaseCost_idem (key : InterpKey.{u, z} B) {σ : SimpleType B}
    (v : TypeInterp key σ) :
    zeroBaseCost key (zeroBaseCost key v) = zeroBaseCost key v := by
  cases σ with
  | base _ =>
    rcases v with ⟨⟨_, _⟩, _⟩
    rfl
  | arrow _ _ => rfl

private theorem zeroBaseCost_eq_self_of_isZeroCostTuple {key : InterpKey.{u, z} B}
    {σ : SimpleType B} {v : TypeInterp key σ} (hv : IsZeroCostTuple key v) :
    zeroBaseCost key v = v := by
  cases σ with
  | base _ =>
    have hn : v.cost.cost = 0 := (isZeroCostTuple_base_iff v).mp hv
    rcases v with ⟨⟨n, u⟩, sz⟩
    dsimp at hn
    subst hn
    rfl
  | arrow _ _ => rfl

private theorem zeroBaseCost_eq_self_of_eq_arrow {key : InterpKey.{u, z} B}
    {σ : SimpleType B} (v : TypeInterp key σ) {ι : B} {τ : SimpleType B}
    (h : σ = .arrow ι τ) :
    zeroBaseCost key v = v := by
  subst h
  rfl

private theorem isZeroCostTuple_zeroBaseCost_base (key : InterpKey.{u, z} B) {ι : B}
    (v : TypeInterp key (.base ι)) :
    IsZeroCostTuple key (zeroBaseCost key v) := by
  rcases v with ⟨⟨_, ⟨⟩⟩, _⟩
  rfl

/-- Normal-form-aware term interpretation `interpNF R J α s`: resets the numeric cost of any
base-sort `R`-normal-form subterm to `0` while preserving all size and functional-cost
components. -/
@[expose]
noncomputable def interpNF (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (α : Valuation J V) :
    ∀ {σ : SimpleType B}, Term sig V σ → TypeInterp J.key σ
  | _, .sym f =>
    by
      classical
      exact if IsNormalForm R (.sym f) then zeroBaseCost J.key (J.symInterp f) else J.symInterp f
  | _, .var x => α.toFun x
  | _, .app s t =>
    by
      classical
      let raw := semApp J.key (interpNF R J α s) (interpNF R J α t)
      exact if IsNormalForm R (.app s t) then zeroBaseCost J.key raw else raw

@[simp]
theorem interpNF_var (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (α : Valuation J V) {ι : B} (x : V ι) :
    interpNF R J α (.var x) = α.toFun x :=
  rfl

@[simp]
theorem interpNF_sym_of_isNormalForm {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (α : Valuation J V) {f : F} (hf : IsNormalForm R (.sym f)) :
    interpNF R J α (.sym f) = zeroBaseCost J.key (J.symInterp f) := by
  dsimp [interpNF]
  simp [hf]

@[simp]
theorem interpNF_sym_of_not_isNormalForm {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (α : Valuation J V) {f : F} (hf : ¬ IsNormalForm R (.sym f)) :
    interpNF R J α (.sym f) = J.symInterp f := by
  dsimp [interpNF]
  simp [hf]

@[simp]
theorem interpNF_app_of_isNormalForm {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (α : Valuation J V) {ι : B} {τ : SimpleType B}
    {s : Term sig V (.arrow ι τ)} {t : Term sig V (.base ι)}
    (hst : IsNormalForm R (.app s t)) :
    interpNF R J α (.app s t) =
      zeroBaseCost J.key (semApp J.key (interpNF R J α s) (interpNF R J α t)) := by
  dsimp [interpNF]
  simp [hst]

@[simp]
theorem interpNF_app_of_not_isNormalForm {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (α : Valuation J V) {ι : B} {τ : SimpleType B}
    {s : Term sig V (.arrow ι τ)} {t : Term sig V (.base ι)}
    (hst : ¬ IsNormalForm R (.app s t)) :
    interpNF R J α (.app s t) =
      semApp J.key (interpNF R J α s) (interpNF R J α t) := by
  dsimp [interpNF]
  simp [hst]

private theorem interpNF_eq_zeroBaseCost_of_isNormalForm {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig} (α : Valuation J V)
    {σ : SimpleType B} (u : Term sig V σ) (hu : IsNormalForm R u) :
    interpNF R J α u = zeroBaseCost J.key (interpNF R J α u) := by
  cases u with
  | sym f =>
    dsimp [interpNF]
    simp only [hu, ↓reduceIte]
    exact (zeroBaseCost_idem J.key _).symm
  | var x =>
    exact (zeroBaseCost_eq_self_of_isZeroCostTuple (α.zero_cost x)).symm
  | app s t =>
    dsimp [interpNF]
    simp only [hu, ↓reduceIte]
    exact (zeroBaseCost_idem J.key _).symm

/-- Every base-sort `R`-normal form has zero cost under `interpNF R J α`. -/
theorem interpNF_isZeroCostTuple_of_isNormalForm {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig} (α : Valuation J V)
    {ι : B} {u : Term sig V (.base ι)} (hu : IsNormalForm R u) :
    IsZeroCostTuple J.key (interpNF R J α u) := by
  rw [interpNF_eq_zeroBaseCost_of_isNormalForm α u hu]
  exact isZeroCostTuple_zeroBaseCost_base J.key _

/-- `interp J α s` dominates `interpNF R J α s` (`⟦s⟧_α^J ≽ interpNF s`) and has identical
size and functional-cost components. -/
theorem interp_ge_interpNF (R : TRS sig V) (J : CostSizeTupleAlgebra.{u, v, z} sig)
    (α : Valuation J V) {σ : SimpleType B} (s : Term sig V σ) :
    tupleGe J.key (interp J α s) (interpNF R J α s) ∧
      (interpNF R J α s).size = (interp J α s).size ∧
      (interpNF R J α s).cost.size = (interp J α s).cost.size := by
  induction s with
  | sym f =>
    dsimp [interp, interpNF]
    split_ifs
    · exact tupleGe_zeroBaseCost J.key (J.symInterp f)
    · exact ⟨(typeInterpExtendedWellFoundedSet J.key _).ge_refl _, rfl, rfl⟩
  | var x =>
    exact ⟨(typeInterpExtendedWellFoundedSet J.key _).ge_refl _, rfl, rfl⟩
  | app u v ihu ihv =>
    have hraw_ge : tupleGe J.key (interp J α (.app u v))
        (semApp J.key (interpNF R J α u) (interpNF R J α v)) :=
      (semApp_isStronglyMonotonic₂ J.key _ _).2.2 ihu.1 ihv.1
    have hraw_sz : (semApp J.key (interpNF R J α u) (interpNF R J α v)).size =
        (interp J α (.app u v)).size := by
      dsimp [interp, semApp]
      rw [ihu.2.1, ihv.2.1]
    have hraw_fc : (semApp J.key (interpNF R J α u) (interpNF R J α v)).cost.size =
        (interp J α (.app u v)).cost.size := by
      dsimp [interp, semApp]
      rw [ihu.2.2, ihv.2.1]
    dsimp [interpNF]
    split_ifs
    · obtain ⟨hz_ge, hz_sz, hz_fc⟩ :=
        tupleGe_zeroBaseCost J.key (semApp J.key (interpNF R J α u) (interpNF R J α v))
      exact ⟨(typeInterpExtendedWellFoundedSet J.key _).ge_trans hraw_ge hz_ge,
        hz_sz.trans hraw_sz, hz_fc.trans hraw_fc⟩
    · exact ⟨hraw_ge, hraw_sz, hraw_fc⟩

/-- Auxiliary dominance under substitution: if `α'` agrees with `interpNF R J α (γ x)` on all
`x ∈ vars(u)`, then `interp J α' u ≽ interpNF R J α (u.subst γ)`. -/
private theorem interp_ge_interpNF_subst {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig} (α α' : Valuation J V) (γ : Subst sig V)
    {σ : SimpleType B} (u : Term sig V σ)
    (hvars : ∀ {ι : B} (x : V ι),
      (⟨ι, x⟩ : Σ κ, V κ) ∈ u.vars → α'.toFun x = interpNF R J α (γ.toFun x)) :
    tupleGe J.key (interp J α' u) (interpNF R J α (u.subst γ)) := by
  induction u with
  | sym f =>
    rw [Term.subst_sym]
    dsimp [interp, interpNF]
    split_ifs
    · exact (tupleGe_zeroBaseCost J.key (J.symInterp f)).1
    · exact (typeInterpExtendedWellFoundedSet J.key _).ge_refl _
  | var x =>
    rw [Term.subst_var, interp_var, hvars x (Set.mem_singleton _)]
    exact (typeInterpExtendedWellFoundedSet J.key _).ge_refl _
  | app u₁ u₂ ih₁ ih₂ =>
    have hraw := (semApp_isStronglyMonotonic₂ J.key _ _).2.2
      (ih₁ fun x hx ↦ hvars x (Or.inl hx))
      (ih₂ fun x hx ↦ hvars x (Or.inr hx))
    rw [Term.subst_app, interp_app]
    dsimp [interpNF]
    split_ifs
    · exact (typeInterpExtendedWellFoundedSet J.key _).ge_trans hraw
        (tupleGe_zeroBaseCost J.key _).1
    · exact hraw

/-- On a constructor pattern `p` with zero-cost constructors, `interpNF R J α (p.subst γ)`
equals `interp J α' p` on the nose whenever `α'` agrees with `interpNF R J α (γ x)` on
`vars(p)`. -/
private theorem interpNF_subst_eq_interp_of_isConstructorPattern {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig} (hzc : HasZeroCostConstructors R J)
    (α α' : Valuation J V) (γ : Subst sig V)
    {σ : SimpleType B} {p : Term sig V σ} (hp : IsConstructorPattern R p)
    (hvars : ∀ {ι : B} (x : V ι),
      (⟨ι, x⟩ : Σ κ, V κ) ∈ p.vars → α'.toFun x = interpNF R J α (γ.toFun x)) :
    interpNF R J α (p.subst γ) = interp J α' p ∧
      IsZeroCostTuple J.key (interp J α' p) := by
  induction hp with
  | @sym c hc =>
    have hz : IsZeroCostTuple J.key (J.symInterp c) := hzc c hc
    rw [Term.subst_sym, interp_sym]
    refine ⟨?_, hz⟩
    dsimp [interpNF]
    split_ifs
    · exact zeroBaseCost_eq_self_of_isZeroCostTuple hz
    · rfl
  | var x =>
    rw [Term.subst_var, interp_var]
    exact ⟨(hvars x (Set.mem_singleton _)).symm, α'.zero_cost x⟩
  | app hp₁ hp₂ ih₁ ih₂ =>
    obtain ⟨heq₁, hzc₁⟩ := ih₁ fun x hx ↦ hvars x (Or.inl hx)
    obtain ⟨heq₂, hzc₂⟩ := ih₂ fun x hx ↦ hvars x (Or.inr hx)
    have hzc_app : IsZeroCostTuple J.key (semApp J.key (interp J α' _) (interp J α' _)) :=
      isZeroCostTuple_semApp hzc₁ hzc₂
    rw [Term.subst_app, interp_app]
    refine ⟨?_, hzc_app⟩
    dsimp [interpNF]
    rw [heq₁, heq₂]
    split_ifs
    · exact zeroBaseCost_eq_self_of_isZeroCostTuple hzc_app
    · rfl

/-- Constructor-TRS Innermost Compatibility Theorem: for **any** constructor TRS `R` compatible
with a cost-size tuple algebra `J` having zero-cost constructors, every innermost step
`s →_R^i t` strictly decreases `interpNF R J α` (`interpNF R J α s ≻ interpNF R J α t`). -/
theorem constructor_trs_innermost_compatibility_nf {R : TRS sig V}
    {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (hctrs : IsConstructorTRS R) (hzc : HasZeroCostConstructors R J)
    (hcomp : IsCompatible R J) (α : Valuation J V)
    {σ : SimpleType B} {s t : Term sig V σ} (hstep : InnermostStep R s t) :
    tupleGt J.key (interpNF R J α s) (interpNF R J α t) := by
  induction hstep with
  | root ρ hρ γ hnf =>
    let α' : Valuation J V :=
      { toFun := fun {ι} x ↦ by
          classical
          exact if (⟨ι, x⟩ : Σ κ, V κ) ∈ ρ.lhs.vars then interpNF R J α (γ.toFun x)
            else α.toFun x
        zero_cost := fun {ι} x ↦ by
          classical
          split_ifs with hx
          · have hprop : IsProperSubterm (.var x) ρ.lhs :=
              isProperSubterm_var_of_headSymbol_isSome (by simp [ρ.lhs_head]) hx
            exact interpNF_isZeroCostTuple_of_isNormalForm α (hnf (γ.toFun x) (hprop.subst γ))
          · exact α.zero_cost x }
    have hα'_lhs : ∀ {ι : B} (x : V ι),
        (⟨ι, x⟩ : Σ κ, V κ) ∈ ρ.lhs.vars → α'.toFun x = interpNF R J α (γ.toFun x) := by
      intro ι x hx
      simp [α', hx]
    have hlhs_eq :
        ∀ {τ : SimpleType B} (l : Term sig V τ),
          IsConstructorLHS R l →
          (∀ {ι : B} (x : V ι),
            (⟨ι, x⟩ : Σ κ, V κ) ∈ l.vars → α'.toFun x = interpNF R J α (γ.toFun x)) →
          (¬ IsNormalForm R (l.subst γ) ∨ ∃ ι ρ', τ = .arrow ι ρ') →
          interpNF R J α (l.subst γ) = interp J α' l := by
      intro τ l hl hvl hnotnf
      induction hl with
      | sym f =>
        rw [Term.subst_sym, interp_sym]
        dsimp [interpNF]
        split_ifs with hfnf
        · rcases hnotnf with hnot | ⟨ι, ρ', hEq⟩
          · exact False.elim (hnot hfnf)
          · exact zeroBaseCost_eq_self_of_eq_arrow (J.symInterp f) hEq
        · rfl
      | app hl₁ hp ih =>
        have hsub₁ := ih (fun x hx ↦ hvl x (Or.inl hx)) (Or.inr ⟨_, _, rfl⟩)
        obtain ⟨hsub₂, _⟩ := interpNF_subst_eq_interp_of_isConstructorPattern hzc α α' γ hp
          (fun x hx ↦ hvl x (Or.inr hx))
        rw [Term.subst_app, interp_app]
        dsimp [interpNF]
        rw [hsub₁, hsub₂]
        split_ifs with hapnf
        · rcases hnotnf with hnot | ⟨ι, ρ', hEq⟩
          · exact False.elim (hnot hapnf)
          · exact zeroBaseCost_eq_self_of_eq_arrow _ hEq
        · rfl
    have hnot_nf_root : ¬ IsNormalForm R (ρ.lhs.subst γ) :=
      fun h ↦ h (ρ.lhs.subst γ) (.refl _) ⟨ρ, hρ, rfl, γ, rfl⟩
    have hlhs := hlhs_eq ρ.lhs (hctrs ρ hρ) hα'_lhs (Or.inl hnot_nf_root)
    have hrhs := interp_ge_interpNF_subst α α' γ ρ.rhs
      (fun x hx ↦ hα'_lhs x (ρ.vars_rhs_subset hx))
    rw [hlhs]
    exact (typeInterpExtendedWellFoundedSet J.key _).gt_of_gt_of_ge (hcomp ρ hρ α') hrhs
  | @app_left _ _ u₁ u₂ v hstep₁ ih =>
    have hnot_nf : ¬ IsNormalForm R (.app u₁ v) := fun hnf ↦
      (isNormalForm_iff_normal_fullStep _).mp hnf
        ⟨_, (InnermostStep.app_left v hstep₁).toFullStep⟩
    have hlhs : interpNF R J α (.app u₁ v) =
        semApp J.key (interpNF R J α u₁) (interpNF R J α v) := by
      simp [interpNF, hnot_nf]
    have hrhs : tupleGe J.key
        (semApp J.key (interpNF R J α u₂) (interpNF R J α v))
        (interpNF R J α (.app u₂ v)) := by
      dsimp [interpNF]
      split_ifs
      · exact (tupleGe_zeroBaseCost J.key _).1
      · exact (typeInterpExtendedWellFoundedSet J.key _).ge_refl _
    rw [hlhs]
    exact (typeInterpExtendedWellFoundedSet J.key _).gt_of_gt_of_ge
      ((semApp_isStronglyMonotonic₂ J.key _ _).1 ih
        ((typeInterpExtendedWellFoundedSet J.key _).ge_refl _))
      hrhs
  | @app_right _ _ u v₁ v₂ hstep₂ ih =>
    have hnot_nf : ¬ IsNormalForm R (.app u v₁) := fun hnf ↦
      (isNormalForm_iff_normal_fullStep _).mp hnf
        ⟨_, (InnermostStep.app_right u hstep₂).toFullStep⟩
    have hlhs : interpNF R J α (.app u v₁) =
        semApp J.key (interpNF R J α u) (interpNF R J α v₁) := by
      simp [interpNF, hnot_nf]
    have hrhs : tupleGe J.key
        (semApp J.key (interpNF R J α u) (interpNF R J α v₂))
        (interpNF R J α (.app u v₂)) := by
      dsimp [interpNF]
      split_ifs
      · exact (tupleGe_zeroBaseCost J.key _).1
      · exact (typeInterpExtendedWellFoundedSet J.key _).ge_refl _
    rw [hlhs]
    exact (typeInterpExtendedWellFoundedSet J.key _).gt_of_gt_of_ge
      ((semApp_isStronglyMonotonic₂ J.key _ _).2.1
        ((typeInterpExtendedWellFoundedSet J.key _).ge_refl _) ih)
      hrhs

/-- Every compatible constructor TRS with zero-cost constructors is innermost terminating, and
every base-sort term `s` has innermost derivation height at most `numericCost (⟦s⟧_α^J)`. -/
theorem constructor_trs_terminating_and_dh_le
    {R : TRS sig V} {J : CostSizeTupleAlgebra.{u, v, z} sig}
    (hctrs : IsConstructorTRS R) (hzc : HasZeroCostConstructors R J)
    (hcomp : IsCompatible R J) (α : Valuation J V) :
    Relation.Terminating (PackedStep (InnermostStep R)) ∧
      ∀ {ι : B} (s : Term sig V (.base ι)),
        termDerivationHeight (InnermostStep R) s ≤ (numericCost J.key (interp J α s) : ℕ∞) := by
  refine ⟨terminating_packedStep_of_tupleGt (interpNF R J α)
    (constructor_trs_innermost_compatibility_nf hctrs hzc hcomp α), fun {ι} s ↦ ?_⟩
  have h₁ : termDerivationHeight (InnermostStep R) s ≤
      (numericCost J.key (interpNF R J α s) : ℕ∞) :=
    PaperLib.TermRewriting.derivationHeight_le_of_step_measure
      (fun u ↦ numericCost J.key (interpNF R J α u)) fun x y _ hxy ↦
        (constructor_trs_innermost_compatibility_nf hctrs hzc hcomp α hxy).1.1
  have h₂ : numericCost J.key (interpNF R J α s) ≤ numericCost J.key (interp J α s) :=
    (interp_ge_interpNF R J α s).1.1.1
  exact h₁.trans (Nat.cast_le.mpr h₂)

end TermInterpretation

/-! ### Shorthand constructors for Equation (1) (`eq:cost-tuple-full-form`, `main.tex:1276–1287`) -/

section CostShorthands

variable {B : Type u} (key : InterpKey.{u, z} B)

/-- Unary shorthand `(λ x. e(x))` with `e₀ = 0` (`main.tex:1285–1287`). -/
@[expose]
def zeroPrefixCost₁ {ι₁ κ : B} (e : key.carrier ι₁ → ℕ)
    (he : ∀ {x y : key.carrier ι₁}, (key.qoset ι₁).ge x y → e x ≥ e y) :
    CostCarrier key (.arrow ι₁ (.base κ)) :=
  ⟨0, ⟨fun x ↦ ⟨e x, PUnit.unit⟩, fun h ↦ ⟨he h, trivial⟩⟩⟩

@[simp]
theorem zeroPrefixCost₁_cost {ι₁ κ : B} (e : key.carrier ι₁ → ℕ)
    (he : ∀ {x y : key.carrier ι₁}, (key.qoset ι₁).ge x y → e x ≥ e y) :
    (zeroPrefixCost₁ key (κ := κ) e he).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₁_size_apply_cost {ι₁ κ : B} (e : key.carrier ι₁ → ℕ)
    (he : ∀ {x y : key.carrier ι₁}, (key.qoset ι₁).ge x y → e x ≥ e y)
    (x : key.carrier ι₁) :
    ((zeroPrefixCost₁ key (κ := κ) e he).size x).cost = e x :=
  rfl

@[simp]
theorem isZeroCost_zeroPrefixCost₁_zero {ι₁ κ : B} :
    zeroPrefixCost₁ key (ι₁ := ι₁) (κ := κ) (fun _ ↦ 0) (fun _ ↦ le_rfl) =
      zeroCost key (.arrow ι₁ (.base κ)) :=
  rfl

/-- Binary shorthand `(λ x y. e(x, y))` with `e₀ = e₁ = 0` (`main.tex:1285–1287`). -/
@[expose]
def zeroPrefixCost₂ {ι₁ ι₂ κ : B} (e : key.carrier ι₁ → key.carrier ι₂ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → e x₁ y₁ ≥ e x₂ y₂) :
    CostCarrier key (.arrow ι₁ (.arrow ι₂ (.base κ))) :=
  ⟨0,
    ⟨fun x ↦ ⟨0, ⟨fun y ↦ ⟨e x y, PUnit.unit⟩,
        fun hy ↦ ⟨he ((key.qoset ι₁).ge_refl x) hy, trivial⟩⟩⟩,
      fun hx ↦ ⟨show (0 : ℕ) ≤ 0 from le_rfl,
        fun y ↦ ⟨he hx ((key.qoset ι₂).ge_refl y), trivial⟩⟩⟩⟩

@[simp]
theorem zeroPrefixCost₂_cost {ι₁ ι₂ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → e x₁ y₁ ≥ e x₂ y₂) :
    (zeroPrefixCost₂ key (κ := κ) e he).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₂_size_apply_cost {ι₁ ι₂ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → e x₁ y₁ ≥ e x₂ y₂)
    (x : key.carrier ι₁) :
    ((zeroPrefixCost₂ key (κ := κ) e he).size x).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₂_size_apply₂_cost {ι₁ ι₂ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → e x₁ y₁ ≥ e x₂ y₂)
    (x : key.carrier ι₁) (y : key.carrier ι₂) :
    (((zeroPrefixCost₂ key (κ := κ) e he).size x).size y).cost = e x y :=
  rfl

@[simp]
theorem isZeroCost_zeroPrefixCost₂_zero {ι₁ ι₂ κ : B} :
    zeroPrefixCost₂ key (ι₁ := ι₁) (ι₂ := ι₂) (κ := κ) (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) =
      zeroCost key (.arrow ι₁ (.arrow ι₂ (.base κ))) :=
  CostSizeProduct.ext rfl (WeaklyMonotonicFun.ext (funext fun _ ↦
    CostSizeProduct.ext rfl (WeaklyMonotonicFun.ext (funext fun _ ↦ rfl))))

/-- Ternary shorthand `(λ x y z. e(x, y, z))` with `e₀ = e₁ = e₂ = 0` (`main.tex:1285–1287`). -/
@[expose]
def zeroPrefixCost₃ {ι₁ ι₂ ι₃ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → key.carrier ι₃ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂} {z₁ z₂ : key.carrier ι₃},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → (key.qoset ι₃).ge z₁ z₂ →
      e x₁ y₁ z₁ ≥ e x₂ y₂ z₂) :
    CostCarrier key (.arrow ι₁ (.arrow ι₂ (.arrow ι₃ (.base κ)))) :=
  ⟨0,
    ⟨fun x ↦ ⟨0,
      ⟨fun y ↦ ⟨0, ⟨fun z ↦ ⟨e x y z, PUnit.unit⟩,
          fun hz ↦ ⟨he ((key.qoset ι₁).ge_refl x) ((key.qoset ι₂).ge_refl y) hz, trivial⟩⟩⟩,
        fun hy ↦ ⟨show (0 : ℕ) ≤ 0 from le_rfl, fun z ↦
          ⟨he ((key.qoset ι₁).ge_refl x) hy ((key.qoset ι₃).ge_refl z), trivial⟩⟩⟩⟩,
      fun hx ↦ ⟨show (0 : ℕ) ≤ 0 from le_rfl, fun y ↦
        ⟨show (0 : ℕ) ≤ 0 from le_rfl, fun z ↦
          ⟨he hx ((key.qoset ι₂).ge_refl y) ((key.qoset ι₃).ge_refl z), trivial⟩⟩⟩⟩⟩

@[simp]
theorem zeroPrefixCost₃_cost {ι₁ ι₂ ι₃ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → key.carrier ι₃ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂} {z₁ z₂ : key.carrier ι₃},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → (key.qoset ι₃).ge z₁ z₂ →
      e x₁ y₁ z₁ ≥ e x₂ y₂ z₂) :
    (zeroPrefixCost₃ key (κ := κ) e he).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₃_size_apply_cost {ι₁ ι₂ ι₃ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → key.carrier ι₃ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂} {z₁ z₂ : key.carrier ι₃},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → (key.qoset ι₃).ge z₁ z₂ →
      e x₁ y₁ z₁ ≥ e x₂ y₂ z₂)
    (x : key.carrier ι₁) :
    ((zeroPrefixCost₃ key (κ := κ) e he).size x).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₃_size_apply₂_cost {ι₁ ι₂ ι₃ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → key.carrier ι₃ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂} {z₁ z₂ : key.carrier ι₃},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → (key.qoset ι₃).ge z₁ z₂ →
      e x₁ y₁ z₁ ≥ e x₂ y₂ z₂)
    (x : key.carrier ι₁) (y : key.carrier ι₂) :
    (((zeroPrefixCost₃ key (κ := κ) e he).size x).size y).cost = 0 :=
  rfl

@[simp]
theorem zeroPrefixCost₃_size_apply₃_cost {ι₁ ι₂ ι₃ κ : B}
    (e : key.carrier ι₁ → key.carrier ι₂ → key.carrier ι₃ → ℕ)
    (he : ∀ {x₁ x₂ : key.carrier ι₁} {y₁ y₂ : key.carrier ι₂} {z₁ z₂ : key.carrier ι₃},
      (key.qoset ι₁).ge x₁ x₂ → (key.qoset ι₂).ge y₁ y₂ → (key.qoset ι₃).ge z₁ z₂ →
      e x₁ y₁ z₁ ≥ e x₂ y₂ z₂)
    (x : key.carrier ι₁) (y : key.carrier ι₂) (z : key.carrier ι₃) :
    ((((zeroPrefixCost₃ key (κ := κ) e he).size x).size y).size z).cost = e x y z :=
  rfl

end CostShorthands

end Papers.arxiv_2303_13256
