module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.FirstOrder
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Core Definitions, Stalk Isomorphisms, and Feferman–Vaught Axioms

This module formalizes the foundational definitions and basic results from Section 1 and Section 2
of Paola D'Aquino and Angus Macintyre, *Commutative unital rings elementarily equivalent to
prescribed product rings* (`arXiv:2307.10465`), strictly under standard Lean axioms.

## Main declarations

- **Scoped model-theory instances and carriers**: `instCompatibleRing`,
  `instCompatibleBooleanAlgebra`, `IdemBool`, `AtomIdem`, `Stalk`, `CornerStalk`, `QuotStalk`,
  `stalkMap`, `stalkTuple`.
- **Examples of connected rings** (Section 1): `connectedSpace_primeSpectrum_of_isDomain`,
  `isIdempotentElem_eq_zero_or_one_of_isLocalRing`,
  `connectedSpace_primeSpectrum_of_isLocalRing'`.
- **Boolean ring structure on idempotents** (Section 2.1): `idemXor`, `idemAnd`, and their
  Boolean ring identities.
- **One-sorted interpretation of `L_B` in `L_ring`** (Remark `onesort`, Section 2.1):
  `isIdemFormula`, `isAtomFormula`, `translateBoolTerm`, `translateBoolFormula`, and their
  realization equivalences.
- **Stalk isomorphisms and atom–connectedness equivalence** (Lemma `localized` and its Corollary,
  Section 2.1): `quotStalkEquivCornerStalk`, `cornerStalkEquivStalk`, `quotStalkEquivStalk`,
  `isAtom_iff_nontrivial_and_idempotents_stalk`, `isAtom_iff_connectedSpace_primeSpectrum_stalk`,
  `connectedSpace_primeSpectrum_stalk_of_isAtom`.
- **Atomic join characterization** (Lemma `vee`, Section 2.1): `isAtomic_idemBool_tfae`,
  `isLUB_atoms_le_idem`, `idemBool_le_iff_forall_atom`, `idemBool_eq_iff_forall_atom`.
- **Boolean partitions, `partFormula`, `starFormula`, `existsLastFormula`, and Axioms 1–5**
  (Sections 2.2–2.5): `existsLastFormula`, `IsBoolPartition`, `partFormula`, `starFormula`,
  `HasAxiom1`, `HasBooleanValue`, `HasAxiom2`, `boolVal`, `HasAxiom3`, `HasAxiom4`,
  `IsPartitionOnRing`, `HasAxiom5`, and `SatisfiesFefermanVaughtAxioms`.
-/

public section

open scoped FirstOrder

namespace Papers.arxiv_2307_10465

open FirstOrder (Language)
open FirstOrder.Language (BoundedFormula Formula Term)

/-! ### 1. Scoped Model-Theory Instances and Basic Carriers -/

/-- Scoped first-order ring structure on any commutative ring. -/
scoped instance instCompatibleRing (R : Type*) [CommRing R] :
    FirstOrder.Ring.CompatibleRing R :=
  FirstOrder.Ring.compatibleRingOfRing R

/-- Scoped first-order Boolean algebra structure on any Boolean algebra. -/
scoped instance instCompatibleBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B :=
  FirstOrder.BooleanAlgebra.compatibleBooleanAlgebraOfBooleanAlgebra B

/-- The Boolean algebra of idempotent elements of a commutative ring `R`. -/
abbrev IdemBool (R : Type*) [CommRing R] := TauCeti.centralIdempotents R

/-- Membership in the idempotent Boolean algebra of a commutative ring is idempotence. -/
theorem mem_idemBool_iff {R : Type*} [CommRing R] {e : R} :
    e ∈ IdemBool R ↔ IsIdempotentElem e := by
  rw [TauCeti.mem_centralIdempotents]
  exact and_iff_left (Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _)

/-- Every element of `IdemBool R` is idempotent in `R`. -/
theorem isIdempotentElem_coe {R : Type*} [CommRing R] (e : IdemBool R) :
    IsIdempotentElem (e : R) :=
  TauCeti.isIdempotentElem_of_mem_centralIdempotents e.2

/-- Construct an element of `IdemBool R` from an idempotent element of `R`. -/
def mkIdem {R : Type*} [CommRing R] (e : R) (he : IsIdempotentElem e) : IdemBool R :=
  ⟨e, mem_idemBool_iff.mpr he⟩

/-- Coercion of `mkIdem` back to `R`. -/
@[simp]
theorem coe_mkIdem {R : Type*} [CommRing R] (e : R) (he : IsIdempotentElem e) :
    (mkIdem e he : R) = e := by rfl

/-- The type of atoms in the Boolean algebra of idempotents of `R`. -/
abbrev AtomIdem (R : Type*) [CommRing R] := {e : IdemBool R // IsAtom e}

/-- The stalk of `R` at an idempotent `e`, defined as the localization away from `e`. -/
abbrev Stalk (R : Type*) [CommRing R] (e : IdemBool R) := Localization.Away (e : R)

/-- The corner ring `eRe = eR` associated to an idempotent `e` of `R`. -/
abbrev CornerStalk (R : Type*) [CommRing R] (e : IdemBool R) :=
  (TauCeti.isIdempotentElem_of_mem_centralIdempotents e.2).Corner

/-- The quotient ring `R / (1 - e)R` associated to an idempotent `e` of `R`. -/
abbrev QuotStalk (R : Type*) [CommRing R] (e : IdemBool R) :=
  R ⧸ Ideal.span {(1 : R) - (e : R)}

/-- The canonical localization map from `R` to its stalk `Stalk R e`. -/
def stalkMap {R : Type*} [CommRing R] (e : IdemBool R) : R →+* Stalk R e :=
  algebraMap R (Localization.Away (e : R))

/-- Unfolding identity for `stalkMap`. -/
theorem stalkMap_def {R : Type*} [CommRing R] (e : IdemBool R) :
    stalkMap e = algebraMap R (Localization.Away (e : R)) := by rfl

/-- Image of a finite tuple in `R` under `stalkMap e`. -/
def stalkTuple {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) (e : IdemBool R) :
    Fin k → Stalk R e :=
  fun i ↦ stalkMap e (f i)

/-- Unfolding identity for `stalkTuple`. -/
theorem stalkTuple_def {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) (e : IdemBool R) :
    stalkTuple f e = fun i ↦ stalkMap e (f i) := by rfl

/-- Evaluation of `stalkTuple` at an index. -/
@[simp]
theorem stalkTuple_apply {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) (e : IdemBool R)
    (i : Fin k) : stalkTuple f e i = stalkMap e (f i) := by rfl

/-! ### 2. Examples of Connected Rings -/

/-- Every integral domain has a connected prime spectrum. -/
theorem connectedSpace_primeSpectrum_of_isDomain (R : Type*) [CommRing R] [IsDomain R] :
    ConnectedSpace (PrimeSpectrum R) := by
  rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
  intro e he
  have h0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  exact (mul_eq_zero.mp h0).imp id sub_eq_zero.mp

/-- Every idempotent element of a commutative local ring is `0` or `1`. -/
theorem isIdempotentElem_eq_zero_or_one_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e) (add_sub_cancel e 1) with
    hu | hu
  · right
    have h0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp h0)
  · left
    have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    exact (hu.mul_right_eq_zero).mp h0

/-- Every commutative local ring has a connected prime spectrum. -/
theorem connectedSpace_primeSpectrum_of_isLocalRing' (R : Type*) [CommRing R] [IsLocalRing R] :
    ConnectedSpace (PrimeSpectrum R) :=
  TauCeti.connectedSpace_primeSpectrum_of_isLocalRing

/-! ### 3. Boolean Ring Structure on `IdemBool R` -/

/-- Symmetric difference (Boolean ring addition) on `IdemBool R`. -/
def idemXor {R : Type*} [CommRing R] (x y : IdemBool R) : IdemBool R :=
  (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)

/-- Unfolding identity for `idemXor`. -/
theorem idemXor_def {R : Type*} [CommRing R] (x y : IdemBool R) :
    idemXor x y = (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) := by rfl

/-- Meet (Boolean ring multiplication) on `IdemBool R`. -/
def idemAnd {R : Type*} [CommRing R] (x y : IdemBool R) : IdemBool R :=
  x ⊓ y

/-- Unfolding identity for `idemAnd`. -/
theorem idemAnd_def {R : Type*} [CommRing R] (x y : IdemBool R) :
    idemAnd x y = x ⊓ y := by rfl

/-- Coercion of `idemAnd` into the ambient commutative ring `R`. -/
@[simp]
theorem coe_idemAnd {R : Type*} [CommRing R] (x y : IdemBool R) :
    (idemAnd x y : R) = (x : R) * (y : R) :=
  TauCeti.coe_centralIdempotents_inf x y

/-- Coercion of `idemXor` into the ambient commutative ring `R`. -/
theorem coe_idemXor {R : Type*} [CommRing R] (x y : IdemBool R) :
    (idemXor x y : R) = (x : R) + (y : R) - 2 * (x : R) * (y : R) := by
  rw [idemXor_def, TauCeti.coe_centralIdempotents_sup,
    TauCeti.coe_centralIdempotents_inf, TauCeti.coe_centralIdempotents_inf,
    TauCeti.coe_centralIdempotents_compl, TauCeti.coe_centralIdempotents_compl]
  have hx : (x : R) * (x : R) = (x : R) := (isIdempotentElem_coe x).eq
  have hy : (y : R) * (y : R) = (y : R) := (isIdempotentElem_coe y).eq
  calc
    (x : R) * (1 - (y : R)) + (1 - (x : R)) * (y : R) -
        (x : R) * (1 - (y : R)) * ((1 - (x : R)) * (y : R))
      = (x : R) + (y : R) - 2 * (x : R) * (y : R) -
          ((x : R) - (x : R) * (x : R)) * ((y : R) - (y : R) * (y : R)) := by ring
    _ = (x : R) + (y : R) - 2 * (x : R) * (y : R) := by rw [hx, hy]; ring

/-- Commutativity of `idemXor`. -/
theorem idemXor_comm {R : Type*} [CommRing R] (x y : IdemBool R) :
    idemXor x y = idemXor y x := by
  apply Subtype.ext; rw [coe_idemXor, coe_idemXor]; ring

/-- Associativity of `idemXor`. -/
theorem idemXor_assoc {R : Type*} [CommRing R] (x y z : IdemBool R) :
    idemXor (idemXor x y) z = idemXor x (idemXor y z) := by
  apply Subtype.ext; rw [coe_idemXor, coe_idemXor, coe_idemXor, coe_idemXor]; ring

/-- Right identity `⊥` for `idemXor`. -/
@[simp]
theorem idemXor_bot {R : Type*} [CommRing R] (x : IdemBool R) : idemXor x ⊥ = x := by
  simp [idemXor_def]

/-- Every element is self-inverse under `idemXor`. -/
@[simp]
theorem idemXor_self {R : Type*} [CommRing R] (x : IdemBool R) : idemXor x x = ⊥ := by
  simp [idemXor_def]

/-- Left distributivity of `idemAnd` over `idemXor`. -/
theorem idemAnd_idemXor_distrib {R : Type*} [CommRing R] (x y z : IdemBool R) :
    idemAnd x (idemXor y z) = idemXor (idemAnd x y) (idemAnd x z) := by
  apply Subtype.ext
  rw [coe_idemAnd, coe_idemXor, coe_idemXor, coe_idemAnd, coe_idemAnd]
  have hx : (x : R) * (x : R) = (x : R) := (isIdempotentElem_coe x).eq
  calc
    (x : R) * ((y : R) + (z : R) - 2 * (y : R) * (z : R))
      = (x : R) * (y : R) + (x : R) * (z : R) - 2 * (x : R) * (y : R) * (z : R) := by ring
    _ = (x : R) * (y : R) + (x : R) * (z : R) -
          2 * ((x : R) * (x : R)) * (y : R) * (z : R) := by rw [hx]
    _ = (x : R) * (y : R) + (x : R) * (z : R) -
          2 * ((x : R) * (y : R)) * ((x : R) * (z : R)) := by ring

/-- Idempotence of `idemAnd`. -/
@[simp]
theorem idemAnd_self {R : Type*} [CommRing R] (x : IdemBool R) : idemAnd x x = x := by
  simp [idemAnd_def]

/-! ### 4. One-Sorted Interpretation of `L_B` in `L_ring` -/

/-- The quantifier-free ring formula expressing that a ring term `t` is idempotent (`t * t = t`). -/
def isIdemFormula {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  (t * t) =' t

/-- Unfolding identity for `isIdemFormula`. -/
theorem isIdemFormula_def {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    isIdemFormula t = ((t * t) =' t) := by rfl

/-- Realization of `isIdemFormula` in a commutative ring is `IsIdempotentElem`. -/
@[simp]
theorem realize_isIdemFormula {R : Type*} [CommRing R] {α : Type*} {n : ℕ}
    (t : Language.ring.Term (α ⊕ Fin n)) (v : α → R) (xs : Fin n → R) :
    (isIdemFormula t).Realize v xs ↔ IsIdempotentElem (t.realize (Sum.elim v xs)) := by
  simp [isIdemFormula_def, IsIdempotentElem]

/-- The first-order ring formula expressing that a term `t` evaluates to an atom of `IdemBool R`. -/
def isAtomFormula {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  let t' := t.relabel (Sum.map id Fin.castSucc)
  let y : Language.ring.Term (α ⊕ Fin (n + 1)) := .var (.inr (Fin.last n))
  isIdemFormula t ⊓ ∼(t =' 0) ⊓
    ∀' (isIdemFormula y ⟹ ((y * t') =' y) ⟹ (y =' 0 ⊔ y =' t'))

/-- Realization of `isAtomFormula` characterizes atoms of `IdemBool R`. -/
theorem realize_isAtomFormula {R : Type*} [CommRing R] {α : Type*} {n : ℕ}
    (t : Language.ring.Term (α ⊕ Fin n)) (v : α → R) (xs : Fin n → R) :
    (isAtomFormula t).Realize v xs ↔
      ∃ h : t.realize (Sum.elim v xs) ∈ IdemBool R,
        IsAtom (⟨t.realize (Sum.elim v xs), h⟩ : IdemBool R) := by
  have hrel : ∀ y : R,
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs y)) =
        t.realize (Sum.elim v xs) := fun y ↦ by
    rw [Term.realize_relabel]
    congr 1; funext x; cases x with
    | inl a => rfl
    | inr i => simp [Fin.snoc_castSucc]
  simp only [isAtomFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_isIdemFormula, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inr, Fin.snoc_last, hrel]
  constructor
  · rintro ⟨⟨hidem, hne⟩, hall⟩
    have hmem : t.realize (Sum.elim v xs) ∈ IdemBool R := mem_idemBool_iff.mpr hidem
    refine ⟨hmem, fun hbot ↦ hne ?_, fun b hb ↦ ?_⟩
    · simpa [TauCeti.coe_centralIdempotents_bot] using congrArg Subtype.val hbot
    · have hle : (b : R) * t.realize (Sum.elim v xs) = (b : R) :=
        (TauCeti.centralIdempotents_le_iff b ⟨_, hmem⟩).mp hb.le
      rcases hall (b : R) (isIdempotentElem_coe b) hle with h0 | heq
      · exact Subtype.ext (by simpa [TauCeti.coe_centralIdempotents_bot] using h0)
      · exact False.elim (hb.ne (Subtype.ext heq))
  · rintro ⟨hmem, hatom⟩
    refine ⟨⟨mem_idemBool_iff.mp hmem, fun h0 ↦ hatom.1 ?_⟩, fun y hy hmul ↦ ?_⟩
    · exact Subtype.ext (by simpa [TauCeti.coe_centralIdempotents_bot] using h0)
    · let b : IdemBool R := mkIdem y hy
      have hle : b ≤ ⟨t.realize (Sum.elim v xs), hmem⟩ :=
        (TauCeti.centralIdempotents_le_iff b ⟨_, hmem⟩).mpr hmul
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr (congrArg Subtype.val heq)
      · exact Or.inl (by
          simpa [b, coe_mkIdem, TauCeti.coe_centralIdempotents_bot] using
            congrArg Subtype.val (hatom.2 b hlt))

/-- Translation of Boolean algebra terms into ring terms via the idempotent interpretation. -/
def translateBoolTerm {α : Type*} : Language.booleanAlgebra.Term α → Language.ring.Term α
  | .var a => .var a
  | .func f ts =>
      match f with
      | .bot => 0
      | .top => 1
      | .compl => 1 + -(translateBoolTerm (ts 0))
      | .inf => translateBoolTerm (ts 0) * translateBoolTerm (ts 1)
      | .sup =>
          (translateBoolTerm (ts 0) + translateBoolTerm (ts 1)) +
            -(translateBoolTerm (ts 0) * translateBoolTerm (ts 1))

/-- Realization of `translateBoolTerm` agrees with coercion from `IdemBool R` to `R`. -/
theorem realize_translateBoolTerm {R : Type*} [CommRing R] {α : Type*}
    (t : Language.booleanAlgebra.Term α) (v : α → IdemBool R) :
    (translateBoolTerm t).realize (fun a ↦ (v a : R)) = ((t.realize v : IdemBool R) : R) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      cases f with
      | bot =>
          simp only [translateBoolTerm, FirstOrder.Ring.realize_zero]
          change (0 : R) = ((Language.Structure.funMap FirstOrder.BooleanAlgebra.botFunc
            (fun i ↦ (ts i).realize v) : IdemBool R) : R)
          rw [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra.funMap_bot,
            TauCeti.coe_centralIdempotents_bot]
      | top =>
          simp only [translateBoolTerm, FirstOrder.Ring.realize_one]
          change (1 : R) = ((Language.Structure.funMap FirstOrder.BooleanAlgebra.topFunc
            (fun i ↦ (ts i).realize v) : IdemBool R) : R)
          rw [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra.funMap_top,
            TauCeti.coe_centralIdempotents_top]
      | compl =>
          simp only [translateBoolTerm, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_one,
            FirstOrder.Ring.realize_neg, ih 0]
          change 1 + -(((ts 0).realize v : IdemBool R) : R) =
            ((Language.Structure.funMap FirstOrder.BooleanAlgebra.complFunc
              (fun i ↦ (ts i).realize v) : IdemBool R) : R)
          rw [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra.funMap_compl,
            TauCeti.coe_centralIdempotents_compl, sub_eq_add_neg]
      | inf =>
          simp only [translateBoolTerm, FirstOrder.Ring.realize_mul, ih 0, ih 1]
          change (((ts 0).realize v : IdemBool R) : R) * (((ts 1).realize v : IdemBool R) : R) =
            ((Language.Structure.funMap FirstOrder.BooleanAlgebra.infFunc
              (fun i ↦ (ts i).realize v) : IdemBool R) : R)
          rw [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra.funMap_inf,
            TauCeti.coe_centralIdempotents_inf]
      | sup =>
          simp only [translateBoolTerm, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg,
            FirstOrder.Ring.realize_mul, ih 0, ih 1]
          change ((((ts 0).realize v : IdemBool R) : R) + (((ts 1).realize v : IdemBool R) : R)) +
              -((((ts 0).realize v : IdemBool R) : R) * (((ts 1).realize v : IdemBool R) : R)) =
            ((Language.Structure.funMap FirstOrder.BooleanAlgebra.supFunc
              (fun i ↦ (ts i).realize v) : IdemBool R) : R)
          rw [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra.funMap_sup,
            TauCeti.coe_centralIdempotents_sup, sub_eq_add_neg]

/-- Translation of bounded Boolean algebra formulas into bounded ring formulas by relativizing
quantifiers to idempotents. -/
def translateBoolFormula {α : Type*} :
    ∀ {n : ℕ}, Language.booleanAlgebra.BoundedFormula α n → Language.ring.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (translateBoolTerm t₁).bdEqual (translateBoolTerm t₂)
  | _, .rel r _ => r.elim
  | _, .imp φ₁ φ₂ => (translateBoolFormula φ₁).imp (translateBoolFormula φ₂)
  | n, .all φ => ∀' (isIdemFormula (.var (.inr (Fin.last n))) ⟹ translateBoolFormula φ)

/-- Realization of `translateBoolFormula` in `R` agrees with realization in `IdemBool R`. -/
theorem realize_translateBoolFormula {R : Type*} [CommRing R] {α : Type*} :
    ∀ {n : ℕ} (φ : Language.booleanAlgebra.BoundedFormula α n)
      (v : α → IdemBool R) (xs : Fin n → IdemBool R),
      (translateBoolFormula φ).Realize (fun a ↦ (v a : R)) (fun i ↦ (xs i : R)) ↔
        φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      have hsum : Sum.elim (fun a ↦ (v a : R)) (fun i ↦ (xs i : R)) =
          fun x ↦ ((Sum.elim v xs x : IdemBool R) : R) := by
        funext x; cases x <;> rfl
      change (translateBoolTerm t₁).realize (Sum.elim (fun a ↦ (v a : R)) (fun i ↦ (xs i : R))) =
          (translateBoolTerm t₂).realize (Sum.elim (fun a ↦ (v a : R)) (fun i ↦ (xs i : R))) ↔
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
      rw [hsum, realize_translateBoolTerm, realize_translateBoolTerm, Subtype.coe_inj]
  | _, .rel r _, _, _ => r.elim
  | _, .imp φ₁ φ₂, v, xs => by
      simp [translateBoolFormula, realize_translateBoolFormula φ₁,
        realize_translateBoolFormula φ₂]
  | n, .all φ, v, xs => by
      simp only [translateBoolFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_isIdemFormula, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
      constructor
      · intro h y
        have hsnoc : Fin.snoc (fun i ↦ (xs i : R)) (y : R) =
            fun i ↦ ((Fin.snoc (α := fun _ ↦ IdemBool R) xs y i : IdemBool R) : R) := by
          funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
        have hy := h (y : R) (isIdempotentElem_coe y)
        rw [hsnoc] at hy
        exact (realize_translateBoolFormula φ v (Fin.snoc xs y)).mp hy
      · intro h x hx
        let y : IdemBool R := mkIdem x hx
        have hsnoc : Fin.snoc (fun i ↦ (xs i : R)) x =
            fun i ↦ ((Fin.snoc (α := fun _ ↦ IdemBool R) xs y i : IdemBool R) : R) := by
          funext i; refine Fin.lastCases (by simp [y]) (fun j ↦ by simp) i
        rw [hsnoc]
        exact (realize_translateBoolFormula φ v (Fin.snoc xs y)).mpr (h y)

/-- Realization of `translateBoolFormula` on formulas (`n = 0`). -/
theorem realize_translateBoolFormula₀ {R : Type*} [CommRing R] {α : Type*}
    (φ : Language.booleanAlgebra.Formula α) (v : α → IdemBool R) :
    Formula.Realize (translateBoolFormula φ) (fun a ↦ (v a : R)) ↔ φ.Realize v := by
  have h := realize_translateBoolFormula (R := R) φ v default
  have hdef : (fun i : Fin 0 ↦ ((default : Fin 0 → IdemBool R) i : R)) = default :=
    Subsingleton.elim _ _
  simpa [Formula.Realize, hdef] using h

/-! ### 5. Stalk Isomorphisms and Atom–Connectedness Equivalence -/

/-- For an idempotent `e` and any `r : R`, the product `e * r` lies in the corner subsemigroup. -/
theorem mul_mem_cornerStalk {R : Type*} [CommRing R] (e : IdemBool R) (r : R) :
    (e : R) * r ∈ Subsemigroup.corner (e : R) := by
  have hval : ((isIdempotentElem_coe e).compress r).1 = (e : R) * r := by
    rw [IsIdempotentElem.val_compress, mul_right_comm, (isIdempotentElem_coe e).eq]
  rw [← hval]
  exact ((isIdempotentElem_coe e).compress r).2

/-- The canonical ring isomorphism `R / (1 - e)R ≃+* eR` for an idempotent `e`. -/
def quotStalkEquivCornerStalk {R : Type*} [CommRing R] (e : IdemBool R) :
    QuotStalk R e ≃+* CornerStalk R e := by
  let f : R →+* CornerStalk R e := algebraMap R (CornerStalk R e)
  have hf_ker : ∀ r ∈ Ideal.span {(1 : R) - (e : R)}, f r = 0 := by
    intro r hr
    rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
    apply Subtype.ext
    change ((1 - (e : R)) * a) • (e : R) = 0
    rw [smul_eq_mul]
    calc
      (1 - (e : R)) * a * (e : R) = a * ((e : R) - (e : R) * (e : R)) := by ring
      _ = 0 := by rw [(isIdempotentElem_coe e).eq, sub_self, mul_zero]
  let toF : QuotStalk R e →+* CornerStalk R e :=
    Ideal.Quotient.lift (Ideal.span {(1 : R) - (e : R)}) f hf_ker
  let invF : CornerStalk R e →+* QuotStalk R e :=
    { toFun := fun x ↦ Ideal.Quotient.mk _ x.1
      map_one' := by
        rw [IsIdempotentElem.Corner.val_one]; symm
        rw [← map_one (Ideal.Quotient.mk (Ideal.span {(1 : R) - (e : R)})), Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      map_mul' := fun x y ↦ by rw [IsIdempotentElem.Corner.val_mul, map_mul]
      map_zero' := by rw [IsIdempotentElem.Corner.val_zero, map_zero]
      map_add' := fun x y ↦ by rw [IsIdempotentElem.Corner.val_add, map_add] }
  refine RingEquiv.ofRingHom toF invF ?_ ?_
  · ext x; apply Subtype.ext
    change x.1 • (e : R) = x.1
    rw [smul_eq_mul, IsIdempotentElem.corner_val_mul]
  · apply Ideal.Quotient.ringHom_ext; ext r
    change Ideal.Quotient.mk (Ideal.span {(1 : R) - (e : R)}) (r • (e : R)) =
      Ideal.Quotient.mk (Ideal.span {(1 : R) - (e : R)}) r
    rw [smul_eq_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-r, by ring⟩

/-- Value of `quotStalkEquivCornerStalk` on a quotient class. -/
@[simp]
theorem quotStalkEquivCornerStalk_mk {R : Type*} [CommRing R] (e : IdemBool R) (r : R) :
    quotStalkEquivCornerStalk e (Ideal.Quotient.mk _ r) =
      ⟨(e : R) * r, mul_mem_cornerStalk e r⟩ := by
  apply Subtype.ext; change r • (e : R) = (e : R) * r; rw [smul_eq_mul, mul_comm]

/-- Value of `(quotStalkEquivCornerStalk e).symm` on an element of the corner ring. -/
@[simp]
theorem quotStalkEquivCornerStalk_symm_apply {R : Type*} [CommRing R] (e : IdemBool R)
    (x : CornerStalk R e) :
    (quotStalkEquivCornerStalk e).symm x = Ideal.Quotient.mk _ x.1 := by rfl

/-- The idempotent `e` maps to `1` in its localization `Stalk R e`. -/
@[simp]
theorem stalkMap_self {R : Type*} [CommRing R] (e : IdemBool R) :
    stalkMap e (e : R) = 1 := by
  have hu : IsUnit (stalkMap e (e : R)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e : R)) (e : R)
  have h0 : stalkMap e (e : R) * (stalkMap e (e : R) - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, (isIdempotentElem_coe e).eq, sub_self]
  exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp h0)

/-- The canonical ring isomorphism `eR ≃+* R_e` for an idempotent `e`. -/
noncomputable def cornerStalkEquivStalk {R : Type*} [CommRing R] (e : IdemBool R) :
    CornerStalk R e ≃+* Stalk R e := by
  let toF : CornerStalk R e →+* Stalk R e :=
    { toFun := fun x ↦ stalkMap e x.1
      map_one' := by rw [IsIdempotentElem.Corner.val_one, stalkMap_self]
      map_mul' := fun x y ↦ by rw [IsIdempotentElem.Corner.val_mul, map_mul]
      map_zero' := by rw [IsIdempotentElem.Corner.val_zero, map_zero]
      map_add' := fun x y ↦ by rw [IsIdempotentElem.Corner.val_add, map_add] }
  have hu : IsUnit (algebraMap R (CornerStalk R e) (e : R)) := by
    have h1 : algebraMap R (CornerStalk R e) (e : R) = 1 := by
      apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_algebraMap, smul_eq_mul, (isIdempotentElem_coe e).eq,
        IsIdempotentElem.Corner.val_one]
    rw [h1]; exact isUnit_one
  let invF : Stalk R e →+* CornerStalk R e :=
    IsLocalization.Away.lift (x := (e : R)) (g := algebraMap R (CornerStalk R e)) hu
  refine RingEquiv.ofRingHom toF invF ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (e : R)); ext r
    change stalkMap e (invF (stalkMap e r)).1 = stalkMap e r
    have hlift : invF (stalkMap e r) = algebraMap R (CornerStalk R e) r :=
      IsLocalization.Away.lift_eq (x := (e : R)) hu r
    rw [hlift, IsIdempotentElem.Corner.val_algebraMap, smul_eq_mul, map_mul, stalkMap_self,
      mul_one]
  · ext x; change invF (stalkMap e x.1) = x
    have hlift : invF (stalkMap e x.1) = algebraMap R (CornerStalk R e) x.1 :=
      IsLocalization.Away.lift_eq (x := (e : R)) hu x.1
    rw [hlift]
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_algebraMap, smul_eq_mul, IsIdempotentElem.corner_val_mul]

/-- Evaluation of `cornerStalkEquivStalk` on an element of the corner ring. -/
theorem cornerStalkEquivStalk_apply {R : Type*} [CommRing R] (e : IdemBool R)
    (x : CornerStalk R e) : cornerStalkEquivStalk e x = stalkMap e x.1 := by rfl

/-- `cornerStalkEquivStalk` maps `⟨e * r, _⟩` to `stalkMap e r`. -/
@[simp]
theorem cornerStalkEquivStalk_mk_mul {R : Type*} [CommRing R] (e : IdemBool R) (r : R)
    (hr : (e : R) * r ∈ Subsemigroup.corner (e : R)) :
    cornerStalkEquivStalk e (⟨(e : R) * r, hr⟩ : CornerStalk R e) = stalkMap e r := by
  have h := cornerStalkEquivStalk_apply e (⟨(e : R) * r, hr⟩ : CornerStalk R e)
  rw [h, map_mul, stalkMap_self, one_mul]

/-- `(cornerStalkEquivStalk e).symm` maps `stalkMap e r` to `⟨e * r, _⟩`. -/
@[simp]
theorem cornerStalkEquivStalk_symm_stalkMap {R : Type*} [CommRing R] (e : IdemBool R) (r : R) :
    (cornerStalkEquivStalk e).symm (stalkMap e r) =
      ⟨(e : R) * r, mul_mem_cornerStalk e r⟩ := by
  apply (cornerStalkEquivStalk e).injective
  rw [RingEquiv.apply_symm_apply, cornerStalkEquivStalk_mk_mul]

/-- `(cornerStalkEquivStalk e).symm` sends any fraction `r / s` in `Stalk R e` to `⟨e * r, _⟩`. -/
@[simp]
theorem cornerStalkEquivStalk_symm_mk {R : Type*} [CommRing R] (e : IdemBool R) (r : R)
    (s : Submonoid.powers (e : R)) :
    (cornerStalkEquivStalk e).symm (Localization.mk r s) =
      ⟨(e : R) * r, mul_mem_cornerStalk e r⟩ := by
  have hs : stalkMap e s.1 = 1 := by
    rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow, stalkMap_self, one_pow]
  have hmk : Localization.mk r s = stalkMap e r := by
    have hmul : stalkMap e s.1 * Localization.mk r s = stalkMap e r := by
      rw [Localization.mk_eq_mk', stalkMap_def]
      exact IsLocalization.mk'_spec' (Localization.Away (e : R)) r s
    simpa [hs] using hmul
  rw [hmk, cornerStalkEquivStalk_symm_stalkMap]

/-- The canonical ring isomorphism `R / (1 - e)R ≃+* R_e` for an idempotent `e`. -/
noncomputable def quotStalkEquivStalk {R : Type*} [CommRing R] (e : IdemBool R) :
    QuotStalk R e ≃+* Stalk R e :=
  (quotStalkEquivCornerStalk e).trans (cornerStalkEquivStalk e)

/-- `quotStalkEquivStalk` sends the quotient class of `r` to `stalkMap e r`. -/
@[simp]
theorem quotStalkEquivStalk_mk {R : Type*} [CommRing R] (e : IdemBool R) (r : R) :
    quotStalkEquivStalk e (Ideal.Quotient.mk _ r) = stalkMap e r := by
  simp [quotStalkEquivStalk]

/-- An idempotent `e` is an atom of `IdemBool R` if and only if the stalk `Stalk R e` is
nontrivial and has only trivial idempotents `0` and `1`. -/
theorem isAtom_iff_nontrivial_and_idempotents_stalk {R : Type*} [CommRing R] {e : IdemBool R} :
    IsAtom e ↔
      Nontrivial (Stalk R e) ∧ ∀ x : Stalk R e, IsIdempotentElem x → x = 0 ∨ x = 1 := by
  rw [Ring.isAtom_centralIdempotents_iff_corner_eq_pair e.2]
  let σ : CornerStalk R e ≃+* Stalk R e := cornerStalkEquivStalk e
  constructor
  · rintro ⟨hnt, hpair⟩
    have : Nontrivial (CornerStalk R e) := hnt
    refine ⟨σ.injective.nontrivial, fun x hx ↦ ?_⟩
    have hx' : σ.symm x ∈ TauCeti.centralIdempotents (CornerStalk R e) :=
      mem_idemBool_iff.mpr (hx.map σ.symm.toRingHom)
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    exact hx'.imp (fun h0 ↦ by simpa using congrArg σ h0) (fun h1 ↦ by simpa using congrArg σ h1)
  · rintro ⟨hnt, hidem⟩
    have : Nontrivial (Stalk R e) := hnt
    refine ⟨σ.symm.injective.nontrivial, ?_⟩
    ext y
    rw [mem_idemBool_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ (hidem (σ y) (hy.map σ.toRingHom)).imp
      (fun h0 ↦ σ.injective (by simpa using h0)) (fun h1 ↦ σ.injective (by simpa using h1)), ?_⟩
    rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- A nonzero idempotent `e` of `R` is an atom if and only if its stalk `Stalk R e` has a
connected prime spectrum. -/
theorem isAtom_iff_connectedSpace_primeSpectrum_stalk {R : Type*} [CommRing R] {e : IdemBool R}
    (he : e ≠ ⊥) : IsAtom e ↔ ConnectedSpace (PrimeSpectrum (Stalk R e)) := by
  have hnt_corner : Nontrivial (CornerStalk R e) := by
    refine ⟨⟨1, 0, fun h10 ↦ he (Subtype.ext ?_)⟩⟩
    simpa [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero,
      TauCeti.coe_centralIdempotents_bot] using congrArg Subtype.val h10
  have hnt_stalk : Nontrivial (Stalk R e) := (cornerStalkEquivStalk e).injective.nontrivial
  rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one,
    isAtom_iff_nontrivial_and_idempotents_stalk]
  exact and_iff_right hnt_stalk

/-- The stalk at any atom of `IdemBool R` has a connected prime spectrum. -/
theorem connectedSpace_primeSpectrum_stalk_of_isAtom {R : Type*} [CommRing R] {e : IdemBool R}
    (he : IsAtom e) : ConnectedSpace (PrimeSpectrum (Stalk R e)) :=
  (isAtom_iff_connectedSpace_primeSpectrum_stalk he.1).mp he

/-! ### 6. Atomic Join Characterization -/

/-- Equivalent characterizations of atomicity for `IdemBool R`. -/
theorem isAtomic_idemBool_tfae (R : Type*) [CommRing R] :
    List.TFAE
      [IsAtomic (IdemBool R),
       ∀ b : IdemBool R, IsLUB {a : IdemBool R | IsAtom a ∧ a ≤ b} b,
       IsLUB {a : IdemBool R | IsAtom a} (⊤ : IdemBool R)] :=
  BooleanAlgebra.isAtomic_tfae (IdemBool R)

/-- When `IdemBool R` is atomic, every idempotent is the supremum of the atoms below it. -/
theorem isLUB_atoms_le_idem {R : Type*} [CommRing R] [IsAtomic (IdemBool R)] (f : IdemBool R) :
    IsLUB {e : IdemBool R | IsAtom e ∧ e ≤ f} f :=
  BooleanAlgebra.isLUB_atoms_le f

/-- In an atomic `IdemBool R`, order is determined by atoms below each element. -/
theorem idemBool_le_iff_forall_atom {R : Type*} [CommRing R] [IsAtomic (IdemBool R)]
    {x y : IdemBool R} : x ≤ y ↔ ∀ e : AtomIdem R, e.1 ≤ x → e.1 ≤ y := by
  rw [BooleanAlgebra.le_iff_forall_isAtom_le]
  exact ⟨fun h e ↦ h e.1 e.2, fun h a ha ↦ h ⟨a, ha⟩⟩

/-- In an atomic `IdemBool R`, equality is determined by atoms below each element. -/
theorem idemBool_eq_iff_forall_atom {R : Type*} [CommRing R] [IsAtomic (IdemBool R)]
    {x y : IdemBool R} : x = y ↔ ∀ e : AtomIdem R, e.1 ≤ x ↔ e.1 ≤ y := by
  rw [BooleanAlgebra.eq_iff_forall_isAtom_le]
  exact ⟨fun h e ↦ h e.1 e.2, fun h a ha ↦ h ⟨a, ha⟩⟩

/-! ### 7. Boolean Partitions, Formulas, and Axioms 1–5 -/

/-- Existential quantification over the last free variable of a `(k + 1)`-ary ring formula. -/
def existsLastFormula {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) :
    Language.ring.Formula (Fin k) :=
  ∃' (BoundedFormula.relabel
    (Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin 1) (Sum.inr 0) Sum.inl) θ)

/-- Realization of `existsLastFormula` in any `Language.ring.Structure`. -/
theorem existsLastFormula_realize_general {S : Type*} [Language.ring.Structure S]
    {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → S) :
    (existsLastFormula θ).Realize f ↔ ∃ g : S, θ.Realize (Fin.snoc f g) := by
  simp only [existsLastFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_relabel]
  refine exists_congr fun g ↦ ?_
  have h1 : (Sum.elim f (Fin.snoc default g ∘ Fin.castAdd 0) ∘
      Fin.lastCases (motive := fun _ ↦ Fin k ⊕ Fin 1) (Sum.inr 0) Sum.inl) = Fin.snoc f g := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ by simp) i
    simp only [Function.comp_apply, Fin.lastCases_last, Sum.elim_inr, Fin.castAdd_zero,
      Fin.cast_refl, id_eq, Fin.snoc_last]
    exact Fin.snoc_last (α := fun _ ↦ S) g (default : Fin 0 → S)
  have h2 : (Fin.snoc (default : Fin 0 → S) g ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) = default :=
    Subsingleton.elim _ _
  rw [h1, h2]

/-- Realization of `existsLastFormula` in a commutative ring. -/
@[simp]
theorem realize_existsLastFormula {R : Type*} [CommRing R] {k : ℕ}
    (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → R) :
    (existsLastFormula θ).Realize f ↔ ∃ g : R, θ.Realize (Fin.snoc f g) :=
  existsLastFormula_realize_general θ f

/-- Distributivity of meet over finite `Finset.sup` in a Boolean algebra. -/
private theorem inf_finset_sup {B : Type*} [BooleanAlgebra B] {ι : Type*}
    (s : Finset ι) (a : B) (f : ι → B) : a ⊓ s.sup f = s.sup (fun i ↦ a ⊓ f i) := by
  classical
  refine Finset.induction_on s (by simp) fun i s _ ih ↦ ?_
  rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- A finite tuple `y : Fin m → B` is a Boolean partition if its join is `⊤` and its entries are
pairwise disjoint. -/
@[expose] def IsBoolPartition {B : Type*} [BooleanAlgebra B] {m : ℕ} (y : Fin m → B) : Prop :=
  Finset.univ.sup y = ⊤ ∧ Pairwise fun i j ↦ Disjoint (y i) (y j)

/-- Unfolding characterization of `IsBoolPartition`. -/
theorem isBoolPartition_iff {B : Type*} [BooleanAlgebra B] {m : ℕ} (y : Fin m → B) :
    IsBoolPartition y ↔ Finset.univ.sup y = ⊤ ∧ Pairwise fun i j ↦ Disjoint (y i) (y j) :=
  Iff.rfl

/-- If two Boolean partitions satisfy `w j ≤ v j` pointwise, then they are equal. -/
theorem IsBoolPartition.eq_of_le {B : Type*} [BooleanAlgebra B] {m : ℕ} {v w : Fin m → B}
    (hv : IsBoolPartition v) (hw : IsBoolPartition w) (hle : ∀ j, w j ≤ v j) : w = v := by
  funext j
  refine le_antisymm (hle j) ?_
  have hsup : v j = Finset.univ.sup (fun i ↦ v j ⊓ w i) := by
    rw [← inf_finset_sup, hw.1, inf_top_eq]
  rw [hsup]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; exact inf_le_right
  · rw [disjoint_iff.mp ((hv.2 (Ne.symm hij)).mono_right (hle i))]; exact bot_le

/-- Every atom in a Boolean algebra lies below a unique component of any Boolean partition. -/
theorem IsBoolPartition.existsUnique_atom_le {B : Type*} [BooleanAlgebra B] {m : ℕ}
    {y : Fin m → B} (hy : IsBoolPartition y) {a : B} (ha : IsAtom a) : ∃! j : Fin m, a ≤ y j := by
  have hex : ∃ j : Fin m, a ≤ y j := by
    by_contra h
    push Not at h
    have hdisj : ∀ j : Fin m, a ⊓ y j = ⊥ := fun j ↦ by
      rcases ha.le_iff.mp (inf_le_left (b := y j)) with hbot | heq
      · exact hbot
      · exact False.elim (h j (heq ▸ inf_le_right))
    have ha_bot : a = ⊥ := by
      calc
        a = a ⊓ ⊤ := (inf_top_eq a).symm
        _ = a ⊓ Finset.univ.sup y := by rw [hy.1]
        _ = Finset.univ.sup (fun j ↦ a ⊓ y j) := inf_finset_sup Finset.univ a y
        _ = ⊥ := by simp [hdisj]
    exact ha.1 ha_bot
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, fun i hi ↦ ?_⟩
  by_contra hij
  have hle : a ≤ y i ⊓ y j := le_inf hi hj
  rw [disjoint_iff.mp (hy.2 hij)] at hle
  exact ha.1 (le_bot_iff.mp hle)

/-- Finite join of `m` terms in the first-order language of Boolean algebras. -/
private def finSupTerm {α : Type*} :
    (m : ℕ) → (Fin m → Language.booleanAlgebra.Term α) → Language.booleanAlgebra.Term α
  | 0, _ => FirstOrder.BooleanAlgebra.botTerm
  | m + 1, ts =>
      FirstOrder.BooleanAlgebra.supTerm (finSupTerm m (fun i ↦ ts i.castSucc)) (ts (Fin.last m))

private theorem realize_finSupTerm {B : Type*} [BooleanAlgebra B] {α : Type*} :
    ∀ (m : ℕ) (ts : Fin m → Language.booleanAlgebra.Term α) (v : α → B),
      (finSupTerm m ts).realize v = Finset.univ.sup (fun i ↦ (ts i).realize v)
  | 0, _, _ => by simp [finSupTerm]
  | m + 1, ts, v => by
      simp only [finSupTerm, FirstOrder.BooleanAlgebra.realize_supTerm, realize_finSupTerm m]
      refine le_antisymm (sup_le (Finset.sup_le fun i _ ↦ Finset.le_sup
          (f := fun j : Fin (m + 1) ↦ (ts j).realize v) (Finset.mem_univ _))
        (Finset.le_sup (f := fun j : Fin (m + 1) ↦ (ts j).realize v) (Finset.mem_univ _)))
        (Finset.sup_le fun i _ ↦ Fin.lastCases le_sup_right (fun j ↦ le_trans
          (Finset.le_sup (f := fun k : Fin m ↦ (ts k.castSucc).realize v) (Finset.mem_univ j))
          le_sup_left) i)

/-- Finite conjunction of `m` bounded formulas in any first-order language. -/
private def finConj {L : Language} {α : Type*} {n : ℕ} :
    (m : ℕ) → (Fin m → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊤
  | m + 1, φs => finConj m (fun i ↦ φs i.castSucc) ⊓ φs (Fin.last m)

private theorem realize_finConj {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ} :
    ∀ (m : ℕ) (φs : Fin m → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (finConj m φs).Realize v xs ↔ ∀ i : Fin m, (φs i).Realize v xs
  | 0, _, _, _ => by simp [finConj]
  | m + 1, φs, v, xs => by
      simp only [finConj, BoundedFormula.realize_inf, realize_finConj m]
      exact ⟨fun ⟨hcast, hlast⟩ i ↦ Fin.lastCases hlast hcast i,
        fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩⟩

/-- The first-order Boolean algebra formula expressing that an `m`-tuple is a Boolean partition. -/
def partFormula (m : ℕ) : Language.booleanAlgebra.Formula (Fin m) :=
  (finSupTerm m (fun i ↦ .var (.inl i))).bdEqual FirstOrder.BooleanAlgebra.topTerm ⊓
    finConj m fun i ↦ finConj m fun j ↦
      if i = j then ⊤
      else (FirstOrder.BooleanAlgebra.infTerm (.var (.inl i)) (.var (.inl j))).bdEqual
        FirstOrder.BooleanAlgebra.botTerm

/-- Realization of `partFormula m` in a Boolean algebra is `IsBoolPartition`. -/
@[simp]
theorem realize_partFormula {B : Type*} [BooleanAlgebra B] {m : ℕ} (y : Fin m → B) :
    (partFormula m).Realize y ↔ IsBoolPartition y := by
  simp only [partFormula, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_finSupTerm, FirstOrder.BooleanAlgebra.realize_topTerm,
    Term.realize_var, Sum.elim_inl, realize_finConj, IsBoolPartition, Pairwise]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · have h' := h i j
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hij heq))] at h'
    simpa [disjoint_iff] using h'
  · split_ifs with hij
    · simp
    · simpa [disjoint_iff] using h hij

/-- Existentially quantify all `m` bound variables of a bounded formula. -/
private def exMany {L : Language} {α : Type*} : ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, ψ => ψ
  | _ + 1, ψ => exMany (∃' ψ)

private theorem realize_exMany {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (ψ : L.BoundedFormula α m) (v : α → M),
      (exMany ψ).Realize v ↔ ∃ ws : Fin m → M, ψ.Realize v ws
  | 0, ψ, v => by
      simp only [exMany, Formula.Realize]
      exact ⟨fun h ↦ ⟨default, h⟩, fun ⟨ws, h⟩ ↦ by rwa [Subsingleton.elim default ws]⟩
  | m + 1, ψ, v => by
      simp only [exMany, realize_exMany (m := m), BoundedFormula.realize_ex]
      exact ⟨fun ⟨ws, w, h⟩ ↦ ⟨Fin.snoc ws w, h⟩,
        fun ⟨ws, h⟩ ↦ ⟨Fin.init ws, ws (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

/-- Given a Boolean algebra formula `φ(v₀, ..., v_{m-1})`, the associated formula `φ*(v₀, ...,
v_{m-1})` expressing that there exists a Boolean partition `w ≤ v` satisfying `φ(w)`. -/
def starFormula {m : ℕ} (φ : Language.booleanAlgebra.Formula (Fin m)) :
    Language.booleanAlgebra.Formula (Fin m) :=
  exMany
    (BoundedFormula.relabel (Sum.inr : Fin m → Fin m ⊕ Fin m) (partFormula m) ⊓
      finConj m (fun j ↦ FirstOrder.BooleanAlgebra.leFormula (.var (.inr j)) (.var (.inl j))) ⊓
      BoundedFormula.relabel (Sum.inr : Fin m → Fin m ⊕ Fin m) φ)

/-- Realization of `starFormula φ` in a Boolean algebra. -/
@[simp]
theorem realize_starFormula {B : Type*} [BooleanAlgebra B] {m : ℕ}
    (φ : Language.booleanAlgebra.Formula (Fin m)) (v : Fin m → B) :
    (starFormula φ).Realize v ↔
      ∃ w : Fin m → B, IsBoolPartition w ∧ (∀ j, w j ≤ v j) ∧ φ.Realize w := by
  simp only [starFormula, realize_exMany]
  refine exists_congr fun w ↦ ?_
  have hcast : (w ∘ Fin.castAdd 0) = w := by funext i; rfl
  have hnat : (w ∘ Fin.natAdd m) = default := Subsingleton.elim _ _
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_relabel, Sum.elim_comp_inr,
    hcast, hnat, realize_finConj, FirstOrder.BooleanAlgebra.realize_leFormula, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl]
  have hpart : (partFormula m).Realize w ↔ IsBoolPartition w := realize_partFormula w
  change ((partFormula m).Realize w ∧ ∀ i, w i ≤ v i) ∧ φ.Realize w ↔
    IsBoolPartition w ∧ (∀ j, w j ≤ v j) ∧ φ.Realize w
  rw [and_assoc]
  exact and_congr_left fun _ ↦ hpart

/-- On an input tuple that is already a Boolean partition, `starFormula φ` is equivalent to `φ`. -/
theorem realize_starFormula_of_isBoolPartition {B : Type*} [BooleanAlgebra B] {m : ℕ}
    {φ : Language.booleanAlgebra.Formula (Fin m)} {v : Fin m → B} (hv : IsBoolPartition v) :
    (starFormula φ).Realize v ↔ φ.Realize v := by
  rw [realize_starFormula]
  exact ⟨fun ⟨w, hw, hle, hφ⟩ ↦ by rwa [← hv.eq_of_le hw hle],
    fun hφ ↦ ⟨v, hv, fun _ ↦ le_rfl, hφ⟩⟩

/-- Axiom 1: the Boolean algebra of idempotents `IdemBool R` is atomic. -/
@[expose] def HasAxiom1 (R : Type*) [CommRing R] : Prop :=
  IsAtomic (IdemBool R)

/-- Unfolding characterization of `HasAxiom1`. -/
theorem hasAxiom1_iff (R : Type*) [CommRing R] : HasAxiom1 R ↔ IsAtomic (IdemBool R) := Iff.rfl

/-- `b` is the Boolean truth value of `θ(f)` in `R` when for every atom `e`, `R_e ⊨ θ(f_e)` if
and only if `e ≤ b`. -/
@[expose] def HasBooleanValue (R : Type*) [CommRing R] {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) (b : IdemBool R) : Prop :=
  ∀ e : AtomIdem R, θ.Realize (stalkTuple f e.1) ↔ e.1 ≤ b

/-- Unfolding characterization of `HasBooleanValue`. -/
theorem hasBooleanValue_iff (R : Type*) [CommRing R] {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) (b : IdemBool R) :
    HasBooleanValue R θ f b ↔ ∀ e : AtomIdem R, θ.Realize (stalkTuple f e.1) ↔ e.1 ≤ b :=
  Iff.rfl

/-- Axiom 2: every first-order ring formula `θ` and tuple `f` in `R` has a unique Boolean truth
value in `IdemBool R`. -/
@[expose] def HasAxiom2 (R : Type*) [CommRing R] : Prop :=
  ∀ (k : ℕ) (θ : Language.ring.Formula (Fin k)) (f : Fin k → R),
    ∃! b : IdemBool R, HasBooleanValue R θ f b

/-- Unfolding characterization of `HasAxiom2`. -/
theorem hasAxiom2_iff (R : Type*) [CommRing R] :
    HasAxiom2 R ↔ ∀ (k : ℕ) (θ : Language.ring.Formula (Fin k)) (f : Fin k → R),
      ∃! b : IdemBool R, HasBooleanValue R θ f b :=
  Iff.rfl

/-- The unique Boolean value `⟦θ(f)⟧` in `IdemBool R` granted by Axiom 2. -/
noncomputable def boolVal {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) : IdemBool R :=
  (h2 k θ f).choose

/-- Specification of `boolVal`: it satisfies `HasBooleanValue`. -/
theorem boolVal_spec {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) :
    HasBooleanValue R θ f (boolVal h2 θ f) :=
  (h2 k θ f).choose_spec.1

/-- An atom `e` lies below `boolVal h2 θ f` if and only if `θ` holds at the stalk `Stalk R e`. -/
theorem atom_le_boolVal_iff {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k : ℕ}
    (θ : Language.ring.Formula (Fin k)) (f : Fin k → R) (e : AtomIdem R) :
    e.1 ≤ boolVal h2 θ f ↔ θ.Realize (stalkTuple f e.1) :=
  (boolVal_spec h2 θ f e).symm

/-- Uniqueness of `boolVal`: any element satisfying `HasBooleanValue` equals `boolVal`. -/
theorem boolVal_eq_of_hasBooleanValue {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k : ℕ}
    {θ : Language.ring.Formula (Fin k)} {f : Fin k → R} {b : IdemBool R}
    (hb : HasBooleanValue R θ f b) : boolVal h2 θ f = b :=
  ((h2 k θ f).choose_spec.2 b hb).symm

/-- Axiom 3 (maximum principle): for every formula `θ(f, w)` there is `g ∈ R` such that
`⟦∃ w, θ(f, w)⟧ ≤ ⟦θ(f, g)⟧`. -/
@[expose] def HasAxiom3 {R : Type*} [CommRing R] (h2 : HasAxiom2 R) : Prop :=
  ∀ (k : ℕ) (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → R),
    ∃ g : R, boolVal h2 (existsLastFormula θ) f ≤ boolVal h2 θ (Fin.snoc f g)

/-- Unfolding characterization of `HasAxiom3`. -/
theorem hasAxiom3_iff {R : Type*} [CommRing R] (h2 : HasAxiom2 R) :
    HasAxiom3 h2 ↔ ∀ (k : ℕ) (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → R),
      ∃ g : R, boolVal h2 (existsLastFormula θ) f ≤ boolVal h2 θ (Fin.snoc f g) :=
  Iff.rfl

/-- Axiom 4: an atomic ring formula holds on `f` in `R` if and only if its Boolean value is `⊤`. -/
@[expose] def HasAxiom4 {R : Type*} [CommRing R] (h2 : HasAxiom2 R) : Prop :=
  ∀ (k : ℕ) (θ : Language.ring.Formula (Fin k)),
    θ.IsAtomic → ∀ f : Fin k → R, θ.Realize f ↔ boolVal h2 θ f = ⊤

/-- Unfolding characterization of `HasAxiom4`. -/
theorem hasAxiom4_iff {R : Type*} [CommRing R] (h2 : HasAxiom2 R) :
    HasAxiom4 h2 ↔ ∀ (k : ℕ) (θ : Language.ring.Formula (Fin k)),
      θ.IsAtomic → ∀ f : Fin k → R, θ.Realize f ↔ boolVal h2 θ f = ⊤ :=
  Iff.rfl

/-- A finite sequence of ring formulas forms a partition on `R` when their Boolean values form a
Boolean partition of `IdemBool R` for every tuple of parameters in `R`. -/
@[expose] def IsPartitionOnRing {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k m : ℕ}
    (θs : Fin m → Language.ring.Formula (Fin k)) : Prop :=
  ∀ f : Fin k → R, IsBoolPartition (fun j ↦ boolVal h2 (θs j) f)

/-- Unfolding characterization of `IsPartitionOnRing`. -/
theorem isPartitionOnRing_iff {R : Type*} [CommRing R] (h2 : HasAxiom2 R) {k m : ℕ}
    (θs : Fin m → Language.ring.Formula (Fin k)) :
    IsPartitionOnRing h2 θs ↔ ∀ f : Fin k → R, IsBoolPartition (fun j ↦ boolVal h2 (θs j) f) :=
  Iff.rfl

/-- Axiom 5 (patching axiom): for any Boolean algebra formula `φ` and any partition sequence `θs`
on `R`, `∃ g ∈ R, φ*(⟦θ₀(f, g)⟧, ..., ⟦θ_{m-1}(f, g)⟧)` holds if and only if
`φ*(⟦∃ w, θ₀(f, w)⟧, ..., ⟦∃ w, θ_{m-1}(f, w)⟧)` holds. -/
@[expose] def HasAxiom5 {R : Type*} [CommRing R] (h2 : HasAxiom2 R) : Prop :=
  ∀ (k m : ℕ) (φ : Language.booleanAlgebra.Formula (Fin m))
    (θs : Fin m → Language.ring.Formula (Fin (k + 1))),
    IsPartitionOnRing h2 θs →
      ∀ f : Fin k → R,
        (∃ g : R, (starFormula φ).Realize (fun j ↦ boolVal h2 (θs j) (Fin.snoc f g))) ↔
          (starFormula φ).Realize (fun j ↦ boolVal h2 (existsLastFormula (θs j)) f)

/-- Unfolding characterization of `HasAxiom5`. -/
theorem hasAxiom5_iff {R : Type*} [CommRing R] (h2 : HasAxiom2 R) :
    HasAxiom5 h2 ↔
      ∀ (k m : ℕ) (φ : Language.booleanAlgebra.Formula (Fin m))
        (θs : Fin m → Language.ring.Formula (Fin (k + 1))),
        IsPartitionOnRing h2 θs →
          ∀ f : Fin k → R,
            (∃ g : R, (starFormula φ).Realize (fun j ↦ boolVal h2 (θs j) (Fin.snoc f g))) ↔
              (starFormula φ).Realize (fun j ↦ boolVal h2 (existsLastFormula (θs j)) f) :=
  Iff.rfl

/-- Bundled predicate asserting that a commutative unital ring `R` satisfies all five
Feferman–Vaught axioms. -/
structure SatisfiesFefermanVaughtAxioms (R : Type*) [CommRing R] : Prop where
  /-- Axiom 1: `IdemBool R` is atomic. -/
  axiom1 : HasAxiom1 R
  /-- Axiom 2: existence and uniqueness of Boolean truth values. -/
  axiom2 : HasAxiom2 R
  /-- Axiom 3: maximum principle for existential formulas. -/
  axiom3 : HasAxiom3 axiom2
  /-- Axiom 4: atomic formulas hold globally iff their Boolean value is `⊤`. -/
  axiom4 : HasAxiom4 axiom2
  /-- Axiom 5: patching axiom for partition sequences. -/
  axiom5 : HasAxiom5 axiom2

end Papers.arxiv_2307_10465
