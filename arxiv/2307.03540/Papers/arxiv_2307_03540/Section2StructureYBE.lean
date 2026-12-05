module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Catino, Marzia Mazzotta, Paola
   Stefanelli, "Solutions of the Yang-Baxter equation and strong semilattices of skew braces",
   arXiv:2307.03540, https://arxiv.org/abs/2307.03540, DOI:
   https://doi.org/10.1007/s00009-024-02611-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.WeakBrace.DualExt
public import PaperLib.Algebra.YangBaxter.DerivedSolution
public import PaperLib.GroupTheory.Semigroup.CliffordNilpotent
public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import Mathlib.Data.ZMod.Basic

import Mathlib.Logic.Equiv.Fin.Rotate
public import PaperLib.Algebra.YangBaxter.StrongSemilatticeExt

/-!
# Section 2: Structure of Dual Weak Braces and Their Yang--Baxter Solutions

Formalization of Section 2 of Catino, Mazzotta, and Stefanelli (`arXiv:2307.03540`), under
standard Lean axioms (`DualFiber`, `theo_dual_skew_forward`/`converse`,
`strongSemilattice_equiv_iff`, `ex_C3_sym3`, `th_sol_sss`, `cor_period_index*`, `cor_cubic_*`).
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open Semigroup (IdempotentPoset)
open WeakLeftBrace (StrongSemilatticeBundle)

/-! ### 1. Structure Theorem for Dual Weak Braces (`theo_dual_skew`) -/

section StructureTheorem
open WeakLeftBrace (StrongSemilattice)

private lemma add_idem_mem_mul_idempotents {S : Type*} [WeakLeftBrace S] (a : S) :
    AddInverseSemigroup.idem a ∈ InverseSemigroup.idempotents S :=
  WeakLeftBrace.mem_add_idempotents_iff_mem_mul_idempotents.mp
    (AddInverseSemigroup.idem_mem_idempotents a)
private lemma mem_add_idempotents_of_poset {S : Type*} [WeakLeftBrace S]
    (e : IdempotentPoset S) : e.val ∈ AddInverseSemigroup.idempotents S :=
  WeakLeftBrace.mem_add_idempotents_iff_mem_mul_idempotents.mpr e.isIdempotent
private lemma poset_add_idem {S : Type*} [WeakLeftBrace S] (e : IdempotentPoset S) :
    e.val + e.val = e.val :=
  AddInverseSemigroup.mem_idempotents_iff.mp (mem_add_idempotents_of_poset e)
private lemma mem_idem_add_comm {S : Type*} [WeakLeftBrace S]
    {e : S} (he : e ∈ InverseSemigroup.idempotents S) (b : S) : e + b = b + e :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (WeakLeftBrace.isAddCliffordSemigroup S) _
    (AddInverseSemigroup.mem_idempotents_iff.mp
      (WeakLeftBrace.mem_add_idempotents_iff_mem_mul_idempotents.mpr he)) b

/-- Fiber $B_e = \{ a \in S \mid a - a = e \}$ of a weak left brace $S$ over an idempotent
$e \in E(S)$. -/
@[ext]
structure DualFiber (S : Type*) [WeakLeftBrace S] (e : IdempotentPoset S) where
  /-- Underlying element of $S$. -/
  val : S
  /-- Membership witness $a - a = e$. -/
  idem_eq : AddInverseSemigroup.idem val = e.val

namespace DualFiber
open AddInverseSemigroup (idem_add_self)
open WeakLeftBrace (add_idem_self idem_eq_neg_add idem_mul_self)

private lemma add_idem_poset_val' {S : Type*} [WeakLeftBrace S] (e : IdempotentPoset S) :
    AddInverseSemigroup.idem e.val = e.val := by
  have he := mem_add_idempotents_of_poset e
  rw [AddInverseSemigroup.idem_eq_add_neg, AddInverseSemigroup.neg_eq_self_of_mem_idempotents he,
    AddInverseSemigroup.mem_idempotents_iff.mp he]

variable {S : Type*} [WeakLeftBrace S] (e : IdempotentPoset S)

/-- Zero element $e$ of the fiber `DualFiber S e`. -/
scoped instance instZero : Zero (DualFiber S e) := ⟨⟨e.val, by exact add_idem_poset_val' e⟩⟩
/-- Fiberwise addition inherited from $(S, +)$. -/
scoped instance instAdd : Add (DualFiber S e) where
  add x y := ⟨x.val + y.val, by
    rw [WeakLeftBrace.idem_add, x.idem_eq, y.idem_eq]; exact poset_add_idem e⟩
/-- Fiberwise negation inherited from $(S, +)$. -/
scoped instance instNeg : Neg (DualFiber S e) where
  neg x := ⟨-x.val, by rw [WeakLeftBrace.idem_neg, x.idem_eq]⟩
/-- Fiberwise subtraction inherited from $(S, +)$. -/
scoped instance instSub : Sub (DualFiber S e) where
  sub x y := ⟨x.val - y.val, by
    rw [AddInverseSemigroup.sub_eq_add_neg, WeakLeftBrace.idem_add, WeakLeftBrace.idem_neg,
      x.idem_eq, y.idem_eq]; exact poset_add_idem e⟩

@[simp, grind =] theorem val_zero : (0 : DualFiber S e).val = e.val := by rfl
@[simp, grind =] theorem val_add (x y : DualFiber S e) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_neg (x : DualFiber S e) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem val_sub (x y : DualFiber S e) : (x - y).val = x.val - y.val := by rfl

/-- Additive group structure on the fiber `DualFiber S e` induced from $(S, +)$. -/
scoped instance instAddGroup : AddGroup (DualFiber S e) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := DualFiber.ext (add_assoc x.val y.val z.val)
  zero_add x := DualFiber.ext (by rw [val_add, val_zero, ← x.idem_eq, idem_add_self])
  add_zero x := DualFiber.ext (by rw [val_add, val_zero, ← x.idem_eq, add_idem_self])
  neg_add_cancel x := DualFiber.ext <|
    by rw [val_add, val_neg, val_zero, ← idem_eq_neg_add, x.idem_eq]
  sub_eq_add_neg x y := DualFiber.ext (AddInverseSemigroup.sub_eq_add_neg x.val y.val)

/-- Multiplicative identity $e$ of the fiber `DualFiber S e`. -/
scoped instance instOne : One (DualFiber S e) := ⟨⟨e.val, by exact add_idem_poset_val' e⟩⟩
@[simp, grind =] theorem val_one : (1 : DualFiber S e).val = e.val := by rfl

section SkewBraceInst
variable [hDual : Fact (WeakLeftBrace.IsDual S)]

/-- Fiberwise multiplication inherited from $(S, \cdot)$. -/
scoped instance instMul : Mul (DualFiber S e) where
  mul x y := ⟨x.val * y.val, by rw [hDual.out.idem_mul, x.idem_eq, y.idem_eq, e.isIdempotent.eq]⟩
/-- Fiberwise inverse inherited from $(S, \cdot)$ via `star`. -/
scoped instance instInv : Inv (DualFiber S e) where
  inv x := ⟨star x.val, by rw [hDual.out.idem_star, x.idem_eq]⟩

@[simp, grind =] theorem val_mul (x y : DualFiber S e) : (x * y).val = x.val * y.val := by rfl
@[simp, grind =] theorem val_inv (x : DualFiber S e) : x⁻¹.val = star x.val := by rfl

/-- Multiplicative group structure on the fiber `DualFiber S e` when $S$ is dual. -/
scoped instance instGroup : Group (DualFiber S e) where
  mul_assoc x y z := DualFiber.ext (mul_assoc x.val y.val z.val)
  one_mul x := DualFiber.ext (by rw [val_mul, val_one, ← x.idem_eq, idem_mul_self])
  mul_one x := DualFiber.ext (by rw [val_mul, val_one, ← x.idem_eq, hDual.out.mul_idem_self])
  inv_mul_cancel x := DualFiber.ext <|
    by rw [val_mul, val_inv, val_one, ← hDual.out.idem_eq_star_mul, x.idem_eq]

/-- Skew left brace structure on each fiber `DualFiber S e` of a dual weak left brace $S$. -/
scoped instance instSkewLeftBrace : SkewLeftBrace (DualFiber S e) where
  mul_add x y z := DualFiber.ext (WeakLeftBrace.mul_add x.val y.val z.val)

end SkewBraceInst
end DualFiber

open scoped DualFiber

private lemma poset_le_add_eq {S : Type*} [WeakLeftBrace S]
    {e f : IdempotentPoset S} (h : f ≤ e) : e.val + f.val = f.val := by
  have hmul : e.val * f.val = f.val :=
    (InverseSemigroup.comm_of_idempotent e.isIdempotent f.isIdempotent).trans
      (IdempotentPoset.le_iff_mul_eq_left.mp h)
  rw [WeakLeftBrace.add_eq_mul_of_mem_idempotents e.isIdempotent f.isIdempotent, hmul]
private lemma add_idem_eq_mul_idem {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) (a : S) (f : IdempotentPoset S) : a + f.val = a * f.val := by
  rw [← mem_idem_add_comm f.isIdempotent a, WeakLeftBrace.idem_add_eq_mul f.isIdempotent a,
    hD.toClifford f.val f.isIdempotent a]

/-- Connecting homomorphism $\phi_{e,f} : B_e \to B_f$ ($x \mapsto x + f = x f$) for $f \le e$
in the idempotent poset of a dual weak left brace $S$. -/
def dualConnectingMap {S : Type*} [WeakLeftBrace S] (hD : WeakLeftBrace.IsDual S)
    {e f : IdempotentPoset S} (h : f ≤ e) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    SkewLeftBraceHom (DualFiber S e) (DualFiber S f) :=
  let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
  { toFun := fun x ↦ ⟨x.val + f.val, by
      rw [WeakLeftBrace.idem_add, x.idem_eq, DualFiber.add_idem_poset_val' f]
      exact poset_le_add_eq h⟩
    map_zero' := DualFiber.ext (poset_le_add_eq h)
    map_add' := fun x y ↦ DualFiber.ext <| by
      calc (x.val + y.val) + f.val
          = x.val + (y.val + (f.val + f.val)) := by rw [add_assoc, poset_add_idem f]
        _ = (x.val + f.val) + (y.val + f.val) := by
            rw [← add_assoc y.val, ← mem_idem_add_comm f.isIdempotent (y.val + f.val),
              ← add_assoc]
    map_one' := DualFiber.ext (poset_le_add_eq h)
    map_mul' := fun x y ↦ DualFiber.ext <| by
      simp only [DualFiber.val_mul, add_idem_eq_mul_idem hD]
      exact hD.toClifford.mul_mul_idem f.isIdempotent x.val y.val }

@[simp] theorem dualConnectingMap_apply_val {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) {e f : IdempotentPoset S} (h : f ≤ e)
    (x : DualFiber S e) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    (dualConnectingMap hD h x).val = x.val + f.val := by rfl

theorem dualConnectingMap_apply_val_eq_mul {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) {e f : IdempotentPoset S} (h : f ≤ e)
    (x : DualFiber S e) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    (dualConnectingMap hD h x).val = x.val * f.val :=
  (dualConnectingMap_apply_val hD h x).trans (add_idem_eq_mul_idem hD x.val f)

/-- The canonical strong semilattice bundle $(E(S); B_e; \phi_{e,f})$ associated to any dual weak
left brace $S$. -/
def dualBundle (S : Type*) [WeakLeftBrace S] (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    StrongSemilatticeBundle (IdempotentPoset S) (DualFiber S) :=
  let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
  { map := fun {_ _} h ↦ dualConnectingMap hD h
    map_refl := fun _ x ↦ DualFiber.ext <| by
      rw [dualConnectingMap_apply_val, ← x.idem_eq, WeakLeftBrace.add_idem_self]
    map_comp := fun {_ f g} _ h₂ x ↦ DualFiber.ext <| by
      rw [dualConnectingMap_apply_val, dualConnectingMap_apply_val,
        dualConnectingMap_apply_val, add_assoc, poset_le_add_eq h₂] }

@[simp] theorem dualBundle_map_apply_val {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) {e f : IdempotentPoset S} (h : f ≤ e) (x : DualFiber S e) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    ((dualBundle S hD).map h x).val = x.val + f.val := by rfl

private lemma dual_add_meet_eq {S : Type*} [WeakLeftBrace S] (a b : S) :
    (a + (AddInverseSemigroup.idem a * AddInverseSemigroup.idem b)) +
        (b + (AddInverseSemigroup.idem a * AddInverseSemigroup.idem b)) = a + b := by
  set e₁ := AddInverseSemigroup.idem a; set e₂ := AddInverseSemigroup.idem b
  have ha := add_idem_mem_mul_idempotents a; have hb := add_idem_mem_mul_idempotents b
  have hmul : e₁ * e₂ = e₁ + e₂ := (WeakLeftBrace.add_eq_mul_of_mem_idempotents ha hb).symm
  have hc : e₁ + e₂ = e₂ + e₁ := by
    rw [← hmul, InverseSemigroup.comm_of_idempotent ha hb,
      ← WeakLeftBrace.add_eq_mul_of_mem_idempotents hb ha]
  have ha1 : a + (e₁ + e₂) = a + e₂ := by rw [← add_assoc, WeakLeftBrace.add_idem_self]
  have hb1 : b + (e₁ + e₂) = e₁ + b := by
    rw [hc, ← add_assoc, WeakLeftBrace.add_idem_self, ← mem_idem_add_comm ha b]
  rw [hmul, ha1, hb1, add_assoc a e₂, ← add_assoc e₂, ← hc, ← add_assoc a, ha1, add_assoc,
    AddInverseSemigroup.idem_add_self]
private lemma dual_mul_meet_eq {S : Type*} [WeakLeftBrace S] (hD : WeakLeftBrace.IsDual S)
    (a b : S) :
    (a * (AddInverseSemigroup.idem a * AddInverseSemigroup.idem b)) *
        (b * (AddInverseSemigroup.idem a * AddInverseSemigroup.idem b)) = a * b := by
  have hm := InverseSemigroup.mul_mem_idempotents
    (add_idem_mem_mul_idempotents a) (add_idem_mem_mul_idempotents b)
  rw [← hD.toClifford.mul_mul_idem hm a b, ← hD.idem_mul a b, hD.mul_idem_self (a * b)]
private def idemPoset {S : Type*} [WeakLeftBrace S] (a : S) : IdempotentPoset S :=
  ⟨AddInverseSemigroup.idem a, add_idem_mem_mul_idempotents a⟩
private def toDualFiber {S : Type*} [WeakLeftBrace S] (a : S) : DualFiber S (idemPoset a) :=
  ⟨a, rfl⟩
private lemma dualFiber_heq {S : Type*} [WeakLeftBrace S] {e₁ e₂ : IdempotentPoset S}
    (h : e₁ = e₂) {x : DualFiber S e₁} {y : DualFiber S e₂} (hval : x.val = y.val) : HEq x y := by
  subst h; exact heq_of_eq (DualFiber.ext hval)

/-- Canonical isomorphism $S \simeq \mathcal{S}(E(S); B_e; \phi_{e,f})$ (`arXiv.tex`, Theorem
`theo_dual_skew`, converse): every dual weak brace is a strong semilattice of skew braces. -/
def equivStrongSemilattice (S : Type*) [WeakLeftBrace S] (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    WeakLeftBraceEquiv S (StrongSemilattice (dualBundle S hD)) :=
  let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
  { toFun := fun a ↦ ⟨_, toDualFiber a⟩
    invFun := fun p ↦ p.val.val
    left_inv := fun _ ↦ rfl
    right_inv := fun ⟨e, ⟨x, hx⟩⟩ ↦ by cases (IdempotentPoset.ext hx : idemPoset x = e); rfl
    map_add' := fun a b ↦ by
      have hidx : idemPoset (a + b) = idemPoset a ⊓ idemPoset b :=
        IdempotentPoset.ext (WeakLeftBrace.IsDual.idem_add_eq_mul a b)
      refine StrongSemilattice.ext hidx (dualFiber_heq hidx ?_)
      change a + b = ((dualBundle S hD).map inf_le_left (toDualFiber a) +
        (dualBundle S hD).map inf_le_right (toDualFiber b)).val
      rw [DualFiber.val_add, dualBundle_map_apply_val, dualBundle_map_apply_val]
      exact (dual_add_meet_eq a b).symm
    map_mul' := fun a b ↦ by
      have hidx : idemPoset (a * b) = idemPoset a ⊓ idemPoset b :=
        IdempotentPoset.ext (hD.idem_mul a b)
      refine StrongSemilattice.ext hidx (dualFiber_heq hidx ?_)
      change a * b = ((dualBundle S hD).map inf_le_left (toDualFiber a) *
        (dualBundle S hD).map inf_le_right (toDualFiber b)).val
      rw [DualFiber.val_mul, dualBundle_map_apply_val, dualBundle_map_apply_val,
        add_idem_eq_mul_idem hD, add_idem_eq_mul_idem hD]
      exact (dual_mul_meet_eq hD a b).symm }

@[simp] theorem equivStrongSemilattice_apply_idx_val {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) (a : S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    (equivStrongSemilattice S hD a).idx.val = AddInverseSemigroup.idem a := by rfl
@[simp] theorem equivStrongSemilattice_apply_val_val {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) (a : S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    (equivStrongSemilattice S hD a).val.val = a := by rfl
@[simp] theorem equivStrongSemilattice_symm_apply {S : Type*} [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    ∀ p : StrongSemilattice (dualBundle S hD),
      (equivStrongSemilattice S hD).symm p = p.val.val := by
  intro _ p
  have hp : equivStrongSemilattice S hD p.val.val = p :=
    (equivStrongSemilattice S hD).right_inv p
  conv_lhs => rw [← hp]
  exact (equivStrongSemilattice S hD).symm_apply_apply p.val.val

/-- Forward direction of `theo_dual_skew` (`arXiv.tex:508-520`): a strong semilattice of skew
left braces is a dual weak brace whose idempotent poset is order-isomorphic to $Y$. -/
theorem theo_dual_skew_forward {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    WeakLeftBrace.IsDual (StrongSemilattice ℬ) ∧
      Nonempty (IdempotentPoset (StrongSemilattice ℬ) ≃o Y) :=
  ⟨StrongSemilattice.isDual ℬ, ⟨StrongSemilattice.idempotentOrderIso ℬ⟩⟩

/-- Converse direction of Theorem `theo_dual_skew` (`arXiv.tex:520-539`): every dual weak left
brace is isomorphic to a strong semilattice of skew left braces (`dualBundle S hD`). -/
theorem theo_dual_skew_converse (S : Type*) [WeakLeftBrace S] (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    Nonempty (WeakLeftBraceEquiv S (StrongSemilattice (dualBundle S hD))) :=
  ⟨equivStrongSemilattice S hD⟩

end StructureTheorem

open scoped DualFiber

/-! ### 2. Isomorphism of Strong Semilattices of Skew Braces and Sharp Repair -/

section IsomorphismTheorem
open WeakLeftBrace (StrongSemilattice)

private def skewCast {Y : Type*} {B : Y → Type*} {α β : Y} (h : α = β) (x : B α) : B β :=
  h ▸ x
private lemma skewCast_heq {Y : Type*} {B : Y → Type*} {α β : Y} (h : α = β) (x : B α) :
    HEq (skewCast (B := B) h x) x := by subst h; rfl
private lemma skewCast_cancel {Y : Type*} {B : Y → Type*} {α β : Y}
    (h₁ : α = β) (h₂ : β = α) (x : B α) :
    skewCast (B := B) h₂ (skewCast (B := B) h₁ x) = x := by subst h₁; rfl
private lemma skewCast_add {Y : Type*} {B : Y → Type*} [∀ α, Add (B α)] {α β : Y}
    (h : α = β) (x y : B α) : skewCast h (x + y) = skewCast h x + skewCast h y := by subst h; rfl
private lemma skewCast_mul {Y : Type*} {B : Y → Type*} [∀ α, Mul (B α)] {α β : Y}
    (h : α = β) (x y : B α) : skewCast h (x * y) = skewCast h x * skewCast h y := by subst h; rfl
private lemma one_heq {Y : Type*} {B : Y → Type*} [∀ α, One (B α)] {α β : Y} (h : α = β) :
    HEq (1 : B α) (1 : B β) := by subst h; rfl
private lemma skewCast_map {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    {α₀ α₁ β₀ β₁ : Y} (hα : α₀ = α₁) (hβ : β₀ = β₁) (h₁ : β₁ ≤ α₁) (h₀ : β₀ ≤ α₀)
    (x : B α₀) : ℬ.map h₁ (skewCast (B := B) hα x) = skewCast (B := B) hβ (ℬ.map h₀ x) := by
  subst hα hβ; rfl
private lemma op_ss_heq {Y : Type*} {B : Y → Type*} (op : ∀ γ, B γ → B γ → B γ)
    {α β : Y} (h : α = β) {u₀ v₀ : B α} {u₁ v₁ : B β} (hu : HEq u₀ u₁) (hv : HEq v₀ v₁) :
    HEq (op α u₀ v₀) (op β u₁ v₁) := by subst h; cases hu; cases hv; rfl
private lemma heq_of_ss_mk_eq {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] {ℬ : StrongSemilatticeBundle Y B} {α₁ α₂ : Y}
    {x₁ : B α₁} {x₂ : B α₂} (h : (⟨α₁, x₁⟩ : StrongSemilattice ℬ) = ⟨α₂, x₂⟩) :
    HEq x₁ x₂ := by
  have hi : α₁ = α₂ := congrArg StrongSemilattice.idx h
  subst hi; exact heq_of_eq (StrongSemilattice.mk_inj_iff.mp h)

/-- Bundled isomorphism between strong semilattice bundles $\mathcal{B}_1$ and $\mathcal{B}_2$:
an **order isomorphism** $\eta : Y_1 \simeq_o Y_2$ and compatible fiberwise skew left brace
isomorphisms $\Theta_\alpha : B_{1,\alpha} \simeq B_{2,\eta(\alpha)}$ (repairing the Proposition
at `arXiv.tex:547-552`). -/
@[ext]
structure StrongSemilatticeSkewBraceEquiv {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]
    {B₁ : Y₁ → Type*} {B₂ : Y₂ → Type*}
    [∀ α, SkewLeftBrace (B₁ α)] [∀ β, SkewLeftBrace (B₂ β)]
    (ℬ₁ : StrongSemilatticeBundle Y₁ B₁) (ℬ₂ : StrongSemilatticeBundle Y₂ B₂) where
  /-- Semilattice order isomorphism $Y_1 \simeq_o Y_2$. -/
  idxEquiv : Y₁ ≃o Y₂
  /-- Fiberwise skew left brace isomorphisms $B_{1,\alpha} \simeq B_{2,\eta(\alpha)}$. -/
  fiberEquiv : ∀ α : Y₁, SkewLeftBraceEquiv (B₁ α) (B₂ (idxEquiv α))
  /-- Compatibility $\Theta_\beta \circ \phi_{\alpha,\beta} =
  \psi_{\eta(\alpha),\eta(\beta)} \circ \Theta_\alpha$ for $\beta \le \alpha$. -/
  comm : ∀ ⦃α β : Y₁⦄ (h : β ≤ α) (x : B₁ α),
    fiberEquiv β (ℬ₁.map h x) = ℬ₂.map (idxEquiv.map_rel_iff.mpr h) (fiberEquiv α x)

namespace StrongSemilatticeSkewBraceEquiv
variable {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]
  {B₁ : Y₁ → Type*} {B₂ : Y₂ → Type*} [∀ α, SkewLeftBrace (B₁ α)] [∀ β, SkewLeftBrace (B₂ β)]
  {ℬ₁ : StrongSemilatticeBundle Y₁ B₁} {ℬ₂ : StrongSemilatticeBundle Y₂ B₂}

/-- Extensionality from pointwise agreement of `idxEquiv` and `fiberEquiv`. -/
theorem ext_of_apply {φ ψ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂}
    (hidx : ∀ α : Y₁, φ.idxEquiv α = ψ.idxEquiv α)
    (hfiber : ∀ (α : Y₁) (x : B₁ α), HEq (φ.fiberEquiv α x) (ψ.fiberEquiv α x)) : φ = ψ := by
  rcases φ with ⟨η₁, f₁, c₁⟩; rcases ψ with ⟨η₂, f₂, c₂⟩
  have hη : η₁ = η₂ := OrderIso.ext (funext hidx); subst hη
  have hf : f₁ = f₂ := funext fun α ↦ SkewLeftBraceEquiv.ext fun x ↦ eq_of_heq (hfiber α x)
  subst hf; rfl

/-- Inverse of a `StrongSemilatticeSkewBraceEquiv`. -/
def symm (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) :
    StrongSemilatticeSkewBraceEquiv ℬ₂ ℬ₁ where
  idxEquiv := φ.idxEquiv.symm
  fiberEquiv β :=
    { toFun := fun y ↦ (φ.fiberEquiv (φ.idxEquiv.symm β)).symm
        (skewCast (φ.idxEquiv.apply_symm_apply β).symm y)
      invFun := fun x ↦ skewCast (φ.idxEquiv.apply_symm_apply β)
        (φ.fiberEquiv (φ.idxEquiv.symm β) x)
      left_inv := fun _ ↦ by dsimp only; rw [SkewLeftBraceEquiv.apply_symm_apply, skewCast_cancel]
      right_inv := fun _ ↦ by
        dsimp only; rw [skewCast_cancel, SkewLeftBraceEquiv.symm_apply_apply]
      map_add' := fun _ _ ↦ by rw [skewCast_add, map_add]
      map_mul' := fun _ _ ↦ by rw [skewCast_mul, map_mul] }
  comm {α β} h y := by
    let α' := φ.idxEquiv.symm α; let β' := φ.idxEquiv.symm β
    have hα := φ.idxEquiv.apply_symm_apply α; have hβ := φ.idxEquiv.apply_symm_apply β
    have h' := φ.idxEquiv.symm.map_rel_iff.mpr h
    apply (φ.fiberEquiv β').injective
    change φ.fiberEquiv β' ((φ.fiberEquiv β').symm (skewCast hβ.symm (ℬ₂.map h y))) =
      φ.fiberEquiv β' (ℬ₁.map h' ((φ.fiberEquiv α').symm (skewCast hα.symm y)))
    rw [SkewLeftBraceEquiv.apply_symm_apply, φ.comm h', SkewLeftBraceEquiv.apply_symm_apply,
      skewCast_map ℬ₂ hα.symm hβ.symm (φ.idxEquiv.map_rel_iff.mpr h') h y]

@[simp, grind =] theorem symm_idxEquiv (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) :
    φ.symm.idxEquiv = φ.idxEquiv.symm := by rfl

private lemma map_heq_of_eq (ℬ : StrongSemilatticeBundle Y₂ B₂) {α β γ : Y₂}
    (h : β = γ) (h₁ : β ≤ α) (h₂ : γ ≤ α) (x : B₂ α) :
    HEq (ℬ.map h₁ x) (ℬ.map h₂ x) := by subst h; rfl
private lemma ss_map_op_heq (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂)
    (op₁ : ∀ α, B₁ α → B₁ α → B₁ α) (op₂ : ∀ β, B₂ β → B₂ β → B₂ β)
    (hop : ∀ α x y, φ.fiberEquiv α (op₁ α x y) = op₂ (φ.idxEquiv α) (φ.fiberEquiv α x)
      (φ.fiberEquiv α y)) (p q : StrongSemilattice ℬ₁) :
    HEq (φ.fiberEquiv (p.idx ⊓ q.idx)
        (op₁ (p.idx ⊓ q.idx) (ℬ₁.map inf_le_left p.val) (ℬ₁.map inf_le_right q.val)))
      (op₂ (φ.idxEquiv p.idx ⊓ φ.idxEquiv q.idx)
        (ℬ₂.map inf_le_left (φ.fiberEquiv p.idx p.val))
        (ℬ₂.map inf_le_right (φ.fiberEquiv q.idx q.val))) := by
  have hidx : φ.idxEquiv (p.idx ⊓ q.idx) = φ.idxEquiv p.idx ⊓ φ.idxEquiv q.idx :=
    map_inf φ.idxEquiv p.idx q.idx
  rw [hop, φ.comm (inf_le_left : p.idx ⊓ q.idx ≤ p.idx),
    φ.comm (inf_le_right : p.idx ⊓ q.idx ≤ q.idx)]
  exact op_ss_heq op₂ hidx (map_heq_of_eq ℬ₂ hidx _ _ _) (map_heq_of_eq ℬ₂ hidx _ _ _)
private lemma symm_skewCast_heq {η : Y₁ ≃o Y₂} (f : ∀ α, SkewLeftBraceEquiv (B₁ α) (B₂ (η α)))
    {α α' : Y₁} (h : α' = α) (h' : η α' = η α) (x : B₁ α) :
    HEq ((f α').symm (skewCast h'.symm (f α x))) x := by
  subst h; exact heq_of_eq (SkewLeftBraceEquiv.symm_apply_apply _ x)

/-- Forward construction: a `StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂` induces a weak left brace
isomorphism `StrongSemilattice ℬ₁ ≃ StrongSemilattice ℬ₂`. -/
def toWeakLeftBraceEquiv (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) :
    WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂) where
  toFun p := ⟨φ.idxEquiv p.idx, φ.fiberEquiv p.idx p.val⟩
  invFun q := ⟨φ.symm.idxEquiv q.idx, φ.symm.fiberEquiv q.idx q.val⟩
  left_inv := fun ⟨α, x⟩ ↦ StrongSemilattice.ext (φ.idxEquiv.left_inv α) <| by
    change (φ.fiberEquiv (φ.idxEquiv.symm (φ.idxEquiv α))).symm
      (skewCast (φ.idxEquiv.apply_symm_apply (φ.idxEquiv α)).symm (φ.fiberEquiv α x)) ≍ x
    exact symm_skewCast_heq φ.fiberEquiv (φ.idxEquiv.left_inv α)
      (φ.idxEquiv.apply_symm_apply (φ.idxEquiv α)) x
  right_inv := fun ⟨β, y⟩ ↦ StrongSemilattice.ext (φ.idxEquiv.right_inv β) <| by
    change (φ.fiberEquiv (φ.idxEquiv.symm β)) ((φ.fiberEquiv (φ.idxEquiv.symm β)).symm
      (skewCast (φ.idxEquiv.apply_symm_apply β).symm y)) ≍ y
    rw [SkewLeftBraceEquiv.apply_symm_apply]; exact skewCast_heq _ y
  map_add' p q := StrongSemilattice.ext (map_inf φ.idxEquiv p.idx q.idx)
    (ss_map_op_heq φ (fun _ ↦ (· + ·)) (fun _ ↦ (· + ·)) (fun _ x y ↦ map_add _ x y) p q)
  map_mul' p q := StrongSemilattice.ext (map_inf φ.idxEquiv p.idx q.idx)
    (ss_map_op_heq φ (fun _ ↦ (· * ·)) (fun _ ↦ (· * ·)) (fun _ x y ↦ map_mul _ x y) p q)

@[simp, grind =] theorem toWeakLeftBraceEquiv_apply (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂)
    (α : Y₁) (x : B₁ α) :
    φ.toWeakLeftBraceEquiv ⟨α, x⟩ = ⟨φ.idxEquiv α, φ.fiberEquiv α x⟩ := by rfl
@[simp, grind =] theorem toWeakLeftBraceEquiv_symm_apply
    (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) (β : Y₂) (y : B₂ β) :
    φ.toWeakLeftBraceEquiv.symm ⟨β, y⟩ = ⟨φ.symm.idxEquiv β, φ.symm.fiberEquiv β y⟩ := by
  have h := φ.toWeakLeftBraceEquiv.right_inv ⟨β, y⟩
  have h' : φ.toWeakLeftBraceEquiv ⟨φ.symm.idxEquiv β, φ.symm.fiberEquiv β y⟩ = ⟨β, y⟩ := h
  conv_lhs => rw [← h']
  exact φ.toWeakLeftBraceEquiv.symm_apply_apply _

private lemma equiv_apply_idx_eq
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) (α : Y₁) (x : B₁ α) :
    (e ⟨α, x⟩).idx = (e ⟨α, 1⟩).idx := by
  have hidem := congrArg StrongSemilattice.idx (e.toWeakLeftBraceHom.map_add_idem ⟨α, x⟩)
  simpa only [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, StrongSemilattice.idem_eq]
    using hidem.symm
private lemma equiv_apply_one_val
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) (α : Y₁) :
    (e ⟨α, 1⟩).val = 1 := by
  rw [← StrongSemilattice.mem_idempotents_iff, InverseSemigroup.mem_idempotents_iff, ← e.map_mul,
    StrongSemilattice.mk_mul_mk, mul_one]
private lemma mk_heq_of_val_heq {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] {ℬ : StrongSemilatticeBundle Y B}
    {α₁ α₂ : Y} (hidx : α₁ = α₂) {x₁ : B α₁} {x₂ : B α₂} (hx : HEq x₁ x₂) :
    (⟨α₁, x₁⟩ : StrongSemilattice ℬ) = ⟨α₂, x₂⟩ := by subst hidx; cases hx; rfl
private def equivIdxIso (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) :
    Y₁ ≃o Y₂ :=
  (StrongSemilattice.idempotentOrderIso ℬ₁).symm.trans
    ((IdempotentPoset.congr e.toMulEquiv).trans (StrongSemilattice.idempotentOrderIso ℬ₂))
private lemma equivIdxIso_apply
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) (α : Y₁) :
    equivIdxIso e α = (e ⟨α, 1⟩).idx := by
  simp only [equivIdxIso, OrderIso.trans_apply, StrongSemilattice.idempotentOrderIso_apply]
  rw [IdempotentPoset.congr_apply_val, StrongSemilattice.idempotentOrderIso_symm_apply,
    WeakLeftBraceEquiv.toMulEquiv_apply]

/-- Inverse map from `WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)` to
`StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂` via `IdempotentPoset.congr`. -/
def ofWeakLeftBraceEquiv
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) :
    StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂ :=
  let η := equivIdxIso e
  have hη : ∀ α : Y₁, η α = (e ⟨α, 1⟩).idx := equivIdxIso_apply e
  have hidx : ∀ (α : Y₁) (x : B₁ α), (e ⟨α, x⟩).idx = η α := fun α x ↦
    (equiv_apply_idx_eq e α x).trans (hη α).symm
  have he_one : ∀ α : Y₁, e ⟨α, 1⟩ = ⟨η α, 1⟩ := fun α ↦ StrongSemilattice.ext (hη α).symm
    ((heq_of_eq (equiv_apply_one_val e α)).trans (one_heq (hη α).symm))
  have hidx_symm : ∀ (α : Y₁) (y : B₂ (η α)), (e.symm ⟨η α, y⟩).idx = α := fun α y ↦ by
    have h2 : e.symm ⟨η α, 1⟩ = ⟨α, 1⟩ := by rw [← he_one α, WeakLeftBraceEquiv.symm_apply_apply]
    rw [equiv_apply_idx_eq e.symm (η α) y, h2]
  have hmk : ∀ (α : Y₁) (x : B₁ α), e ⟨α, x⟩ = ⟨η α, skewCast (hidx α x) (e ⟨α, x⟩).val⟩ :=
    fun α x ↦ mk_heq_of_val_heq (hidx α x) (skewCast_heq _ _).symm
  { idxEquiv := η
    fiberEquiv := fun α ↦
      { toFun := fun x ↦ skewCast (hidx α x) (e ⟨α, x⟩).val
        invFun := fun y ↦ skewCast (hidx_symm α y) (e.symm ⟨η α, y⟩).val
        left_inv := fun x ↦ eq_of_heq <| (skewCast_heq _ _).trans <|
          heq_of_ss_mk_eq (ℬ := ℬ₁) (by rw [← hmk α x, e.symm_apply_apply])
        right_inv := fun y ↦ eq_of_heq <| (skewCast_heq _ _).trans <| heq_of_ss_mk_eq (ℬ := ℬ₂)
          (by rw [← mk_heq_of_val_heq (hidx_symm α y) (skewCast_heq _ _).symm,
            e.apply_symm_apply])
        map_add' := fun x₁ x₂ ↦ eq_of_heq <| (skewCast_heq _ _).trans <| heq_of_ss_mk_eq (by
          rw [← StrongSemilattice.mk_add_mk x₁ x₂, e.map_add, ← StrongSemilattice.mk_add_mk,
            ← hmk α x₁, ← hmk α x₂])
        map_mul' := fun x₁ x₂ ↦ eq_of_heq <| (skewCast_heq _ _).trans <| heq_of_ss_mk_eq (by
          rw [← StrongSemilattice.mk_mul_mk x₁ x₂, e.map_mul, ← StrongSemilattice.mk_mul_mk,
            ← hmk α x₁, ← hmk α x₂]) }
    comm := fun {α β} h x ↦ by
      have hη_le : η β ≤ η α := η.map_rel_iff.mpr h
      have heq : e ⟨β, ℬ₁.map h x⟩ =
          ⟨η β, ℬ₂.map hη_le (skewCast (hidx α x) (e ⟨α, x⟩).val)⟩ := by
        rw [← show (⟨α, x⟩ : StrongSemilattice ℬ₁) + ⟨β, 1⟩ = ⟨β, ℬ₁.map h x⟩ by
              rw [StrongSemilattice.add_of_le h, SkewLeftBrace.one_eq_zero, add_zero],
            e.map_add, he_one β]
        conv_lhs => rw [hmk α x]
        rw [StrongSemilattice.add_of_le hη_le, SkewLeftBrace.one_eq_zero, add_zero]
      exact eq_of_heq ((skewCast_heq _ _).trans (heq_of_ss_mk_eq (ℬ := ℬ₂) heq)) }

@[simp, grind =] theorem ofWeakLeftBraceEquiv_idxEquiv_apply
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) (α : Y₁) :
    (ofWeakLeftBraceEquiv e).idxEquiv α = (e ⟨α, 1⟩).idx := equivIdxIso_apply e α
@[simp] theorem toWeakLeftBraceEquiv_ofWeakLeftBraceEquiv
    (e : WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) :
    (ofWeakLeftBraceEquiv e).toWeakLeftBraceEquiv = e := by
  refine WeakLeftBraceEquiv.ext fun ⟨α, x⟩ ↦ ?_; rw [toWeakLeftBraceEquiv_apply]
  refine StrongSemilattice.ext
    ((ofWeakLeftBraceEquiv_idxEquiv_apply e α).trans (equiv_apply_idx_eq e α x).symm) ?_
  change HEq ((ofWeakLeftBraceEquiv e).fiberEquiv α x) (e ⟨α, x⟩).val; exact skewCast_heq _ _
@[simp] theorem ofWeakLeftBraceEquiv_toWeakLeftBraceEquiv
    (φ : StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) :
    ofWeakLeftBraceEquiv φ.toWeakLeftBraceEquiv = φ :=
  ext_of_apply (fun α ↦ by rw [ofWeakLeftBraceEquiv_idxEquiv_apply]; rfl) fun α x ↦ by
    change HEq (skewCast _ (φ.toWeakLeftBraceEquiv ⟨α, x⟩).val) (φ.fiberEquiv α x)
    exact skewCast_heq _ _

end StrongSemilatticeSkewBraceEquiv

/-- Canonical bijection between `StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂` and
`WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)`. -/
def strongSemilatticeEquivEquivWeakLeftBraceEquiv {Y₁ Y₂ : Type*} [SemilatticeInf Y₁]
    [SemilatticeInf Y₂] {B₁ : Y₁ → Type*} {B₂ : Y₂ → Type*}
    [∀ α, SkewLeftBrace (B₁ α)] [∀ β, SkewLeftBrace (B₂ β)]
    (ℬ₁ : StrongSemilatticeBundle Y₁ B₁) (ℬ₂ : StrongSemilatticeBundle Y₂ B₂) :
    StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂ ≃
      WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂) where
  toFun := StrongSemilatticeSkewBraceEquiv.toWeakLeftBraceEquiv
  invFun := StrongSemilatticeSkewBraceEquiv.ofWeakLeftBraceEquiv
  left_inv := StrongSemilatticeSkewBraceEquiv.ofWeakLeftBraceEquiv_toWeakLeftBraceEquiv
  right_inv := StrongSemilatticeSkewBraceEquiv.toWeakLeftBraceEquiv_ofWeakLeftBraceEquiv

/-- Sharp repair of `arXiv.tex:547-552`: strong semilattices of skew braces are isomorphic iff
there is an **order isomorphism** $\eta : Y_1 \simeq_o Y_2$ and compatible fiber isos. -/
theorem strongSemilattice_equiv_iff {Y₁ Y₂ : Type*} [SemilatticeInf Y₁] [SemilatticeInf Y₂]
    {B₁ : Y₁ → Type*} {B₂ : Y₂ → Type*} [∀ α, SkewLeftBrace (B₁ α)] [∀ β, SkewLeftBrace (B₂ β)]
    (ℬ₁ : StrongSemilatticeBundle Y₁ B₁) (ℬ₂ : StrongSemilatticeBundle Y₂ B₂) :
    Nonempty (WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) ↔
      Nonempty (StrongSemilatticeSkewBraceEquiv ℬ₁ ℬ₂) :=
  (strongSemilatticeEquivEquivWeakLeftBraceEquiv ℬ₁ ℬ₂).symm.nonempty_congr

/-- Counterexample to `arXiv.tex:547-552` when $\eta$ is only an `InfHom`: taking
$Y_1 = \mathrm{PUnit}$, $Y_2 = \mathrm{Bool}$, fiber `TrivialSkewLeftBrace (ZMod 2)`, and
$\eta(*) = \mathrm{false}$ satisfies compatibility, yet the total braces are not isomorphic. -/
theorem iso_prop_homomorphism_counterexample :
    let ℬ₁ := StrongSemilatticeBundle.const PUnit (TrivialSkewLeftBrace (ZMod 2))
    let ℬ₂ := StrongSemilatticeBundle.const Bool (TrivialSkewLeftBrace (ZMod 2))
    ∃ (η : InfHom PUnit Bool)
      (Θ : ∀ _ : PUnit, SkewLeftBraceEquiv (TrivialSkewLeftBrace (ZMod 2))
        (TrivialSkewLeftBrace (ZMod 2))),
      (∀ ⦃α β : PUnit⦄ (h : β ≤ α) (x : TrivialSkewLeftBrace (ZMod 2)),
        Θ β (ℬ₁.map h x) = ℬ₂.map (OrderHomClass.mono η h) (Θ α x)) ∧
      IsEmpty (WeakLeftBraceEquiv (StrongSemilattice ℬ₁) (StrongSemilattice ℬ₂)) := by
  intro ℬ₁ ℬ₂
  refine ⟨⟨fun _ ↦ false, fun _ _ ↦ rfl⟩, fun _ ↦ SkewLeftBraceEquiv.refl _, fun _ _ h x ↦ by
    simp only [ℬ₁, ℬ₂, StrongSemilatticeBundle.const_map_apply, SkewLeftBraceEquiv.refl_apply],
    ⟨fun e ↦ ?_⟩⟩
  let η : PUnit ≃o Bool := (StrongSemilatticeSkewBraceEquiv.ofWeakLeftBraceEquiv e).idxEquiv
  exact Bool.noConfusion (η.symm.injective (Subsingleton.elim (η.symm true) (η.symm false)))

end IsomorphismTheorem

/-! ### 3. Example (`ex_C3_sym3`, `arXiv.tex:558-560`) -/

section ExampleC3Sym3
open WeakLeftBrace (StrongSemilattice)

/-- Fiber family for `ex_C3_sym3` (`arXiv.tex:558-560`): $C_3$ at `true` and $\mathrm{Sym}_3$ at
`false`. -/
@[expose] def ExC3Sym3Fiber : Bool → Type
  | true => TrivialSkewLeftBrace (ZMod 3)
  | false => TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))

/-- `SkewLeftBrace` instances on the fibers of `ExC3Sym3Fiber`. -/
scoped instance instSkewLeftBraceExC3Sym3Fiber : ∀ α : Bool, SkewLeftBrace (ExC3Sym3Fiber α)
  | true => inferInstanceAs (SkewLeftBrace (TrivialSkewLeftBrace (ZMod 3)))
  | false =>
    inferInstanceAs (SkewLeftBrace (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))))

private lemma finRotate_three_pow_add (a b : ZMod 3) :
    (finRotate 3) ^ (a + b).val = (finRotate 3) ^ a.val * (finRotate 3) ^ b.val := by
  decide +revert
private lemma exC3Sym3Hom_add_aux (a b : ZMod 3) :
    Additive.ofMul ((finRotate 3) ^ (a + b).val) =
      Additive.ofMul ((finRotate 3) ^ a.val) + Additive.ofMul ((finRotate 3) ^ b.val) := by
  rw [← ofMul_mul, finRotate_three_pow_add]
private lemma exC3Sym3Hom_zero_aux : Additive.ofMul ((finRotate 3) ^ (0 : ZMod 3).val) = 0 := by
  rw [ZMod.val_zero, pow_zero]; rfl

/-- Connecting skew left brace homomorphism $C_3 \to \mathrm{Sym}_3$ sending
$k \mapsto (0\,1\,2)^k$ (`ex_C3_sym3`, `arXiv.tex:558-560`). -/
def exC3Sym3Hom : SkewLeftBraceHom (ExC3Sym3Fiber true) (ExC3Sym3Fiber false) where
  toFun k := TrivialSkewLeftBrace.ofAdd (Additive.ofMul ((finRotate 3) ^ k.toAdd.val))
  map_zero' := TrivialSkewLeftBrace.ext exC3Sym3Hom_zero_aux
  map_add' a b := TrivialSkewLeftBrace.ext (exC3Sym3Hom_add_aux a.toAdd b.toAdd)
  map_one' := TrivialSkewLeftBrace.ext exC3Sym3Hom_zero_aux
  map_mul' a b := TrivialSkewLeftBrace.ext (exC3Sym3Hom_add_aux a.toAdd b.toAdd)

@[simp, grind =] theorem exC3Sym3Hom_apply_toAdd (k : ExC3Sym3Fiber true) :
    (exC3Sym3Hom k).toAdd = Additive.ofMul ((finRotate 3) ^ k.toAdd.val) := by rfl

/-- Strong semilattice bundle $[Y; B_\alpha; \phi_{\alpha,\beta}]$ for `ex_C3_sym3`
(`arXiv.tex:558-560`). -/
def exC3Sym3Bundle : StrongSemilatticeBundle Bool ExC3Sym3Fiber where
  map
    | true, true, _ => SkewLeftBraceHom.id _
    | false, false, _ => SkewLeftBraceHom.id _
    | true, false, _ => exC3Sym3Hom
    | false, true, h => False.elim ((by decide : ¬ (true : Bool) ≤ false) h)
  map_refl α x := by cases α <;> rfl
  map_comp α β γ h₁ h₂ x := by
    cases α <;> cases β <;> cases γ <;>
      first | exact absurd h₁ (by decide) | exact absurd h₂ (by decide) | rfl

@[simp, grind =] theorem exC3Sym3Bundle_map_true_false (h : false ≤ true)
    (x : ExC3Sym3Fiber true) : exC3Sym3Bundle.map h x = exC3Sym3Hom x := by rfl

/-- Total dual weak left brace $S = [\{\mathrm{true} > \mathrm{false}\}; C_3, \mathrm{Sym}_3;
\phi]$ from Example `ex_C3_sym3` (`arXiv.tex:558-560`). -/
abbrev ExC3Sym3 := StrongSemilattice exC3Sym3Bundle

/-- Verification of `ex_C3_sym3` (`arXiv.tex:558-560`): `ExC3Sym3` is a nontrivial dual weak
brace with 2 idempotents, non-commutative `+`/`*`, and an upper-fiber socle element leaving
`WeakLeftBrace.socle` (`arXiv.tex:253`). -/
theorem ex_C3_sym3 :
    Nontrivial ExC3Sym3 ∧ WeakLeftBrace.IsDual ExC3Sym3 ∧
      (∃ e₁ e₂ : ExC3Sym3, e₁ ≠ e₂ ∧
        e₁ ∈ InverseSemigroup.idempotents ExC3Sym3 ∧
        e₂ ∈ InverseSemigroup.idempotents ExC3Sym3) ∧
      (∃ a b : ExC3Sym3, a + b ≠ b + a ∧ a * b ≠ b * a) ∧
      (∃ x ∈ SkewLeftBrace.socle (ExC3Sym3Fiber true),
        (⟨true, x⟩ : ExC3Sym3) ∉ WeakLeftBrace.socle ExC3Sym3
          (StrongSemilattice.isDual exC3Sym3Bundle)) := by
  have htf : (⟨true, 1⟩ : ExC3Sym3) ≠ ⟨false, 1⟩ := fun h ↦
    Bool.noConfusion (congrArg StrongSemilattice.idx h)
  refine ⟨⟨⟨⟨true, 1⟩, ⟨false, 1⟩, htf⟩⟩, StrongSemilattice.isDual exC3Sym3Bundle,
    ⟨⟨true, 1⟩, ⟨false, 1⟩, htf, StrongSemilattice.mem_idempotents_iff.mpr rfl,
      StrongSemilattice.mem_idempotents_iff.mpr rfl⟩, ?_, ?_⟩
  · let p₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let s₁ : ExC3Sym3Fiber false := TrivialSkewLeftBrace.ofAdd (Additive.ofMul p₁)
    let s₂ : ExC3Sym3Fiber false := TrivialSkewLeftBrace.ofAdd (Additive.ofMul p₂)
    have hne : s₁ + s₂ ≠ s₂ + s₁ := fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h))) (by decide)
    refine ⟨⟨false, s₁⟩, ⟨false, s₂⟩, fun h ↦ hne (StrongSemilattice.mk_inj_iff.mp
      (by simpa only [StrongSemilattice.mk_add_mk] using h)), fun h ↦ hne ?_⟩
    have hv : s₁ * s₂ = s₂ * s₁ := StrongSemilattice.mk_inj_iff.mp
      (by simpa only [StrongSemilattice.mk_mul_mk] using h)
    exact TrivialSkewLeftBrace.ext (congrArg TrivialSkewLeftBrace.toAdd hv :
      (s₁ * s₂).toAdd = (s₂ * s₁).toAdd)
  · let x : ExC3Sym3Fiber true := TrivialSkewLeftBrace.ofAdd (1 : ZMod 3)
    let sw : ExC3Sym3Fiber false := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1))
    refine ⟨x, SkewLeftBrace.mem_socle_iff_mul_eq_add.mpr fun b ↦
        ⟨TrivialSkewLeftBrace.ext rfl, TrivialSkewLeftBrace.ext (add_comm _ b.toAdd)⟩,
      fun hmem ↦ ?_⟩
    have hfalse := ((StrongSemilattice.mem_socle_iff exC3Sym3Bundle).mp hmem)
      (by decide : false ≤ true)
    have h1 : (exC3Sym3Hom x).toAdd + sw.toAdd = sw.toAdd + (exC3Sym3Hom x).toAdd :=
      congrArg TrivialSkewLeftBrace.toAdd (SkewLeftBrace.mem_socle_iff_mul_eq_add.mp hfalse sw).2
    rw [exC3Sym3Hom_apply_toAdd, ← ofMul_mul, ← ofMul_mul] at h1
    have h2 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective h1)
    change (finRotate 3 ^ (1 : ZMod 3).val * Equiv.swap (0 : Fin 3) 1) 0 =
      (Equiv.swap (0 : Fin 3) 1 * finRotate 3 ^ (1 : ZMod 3).val) 0 at h2
    rw [ZMod.val_one, pow_one] at h2; revert h2; decide

end ExampleC3Sym3

/-! ### 4. Strong Semilattices of Solutions (`th:sol-sss` & Proposition, `arXiv.tex:583-610`) -/

/-- Theorem `th:sol-sss` (`arXiv.tex:583-603`, Catino--Colazzo--Stefanelli): a strong semilattice
of set-theoretic Yang--Baxter solutions is again a set-theoretic Yang--Baxter solution. -/
theorem th_sol_sss {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}
    {r : ∀ α : Y, X α × X α → X α × X α} (B : YangBaxter.SolutionBundle Y X r)
    (hr : ∀ α : Y, YangBaxter.IsYBESolution (r α)) :
    YangBaxter.IsYBESolution (YangBaxter.StrongSemilatticeSolution B) :=
  YangBaxter.StrongSemilatticeSolution.isYBESolution B hr

namespace StrongSemilattice
variable {Y : Type*} [SemilatticeInf Y] {B : Y → Type*} [∀ α, SkewLeftBrace (B α)]

/-- Bundle of Guarnieri--Vendramin braid solutions `(SkewLeftBrace.toBraidSolution (B α))`
associated to a strong semilattice bundle of skew left braces `ℬ`. -/
def solutionBundle (ℬ : StrongSemilatticeBundle Y B) :
    YangBaxter.SolutionBundle Y B (fun α ↦ SkewLeftBrace.toBraidSolution (B α)) where
  map _ _ h x := ℬ.map h x
  map_refl := ℬ.map_refl
  map_comp := ℬ.map_comp
  isSolHom {_ _} h x y := by
    simp only [SkewLeftBrace.toBraidSolution_apply, (ℬ.map h).map_lambdaFun,
      SkewLeftBrace.rhoFun_apply, (ℬ.map h).map_mul, (ℬ.map h).map_inv,
      (ℬ.map h).map_add, (ℬ.map h).map_neg]

@[simp, grind =] theorem solutionBundle_map_apply (ℬ : StrongSemilatticeBundle Y B)
    {α β : Y} (h : β ≤ α) (x : B α) : (solutionBundle ℬ).map h x = ℬ.map h x := by rfl

private lemma mul_of_le_left (ℬ : StrongSemilatticeBundle Y B)
    {α β : Y} (h : α ≤ β) (a : B α) (b : B β) :
    (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) * ⟨β, b⟩ = ⟨α, a * ℬ.map h b⟩ := by
  have hi : α ⊓ β = α := inf_eq_left.mpr h
  refine WeakLeftBrace.StrongSemilattice.ext hi (op_ss_heq (fun _ ↦ (· * ·)) hi ?_ ?_)
  · exact (by rintro _ rfl hle; exact heq_of_eq (ℬ.map_refl _ _) :
      ∀ {γ : Y}, γ = α → ∀ hle : γ ≤ α, HEq (ℬ.map hle a) a) hi inf_le_left
  · exact (by rintro _ rfl hle; rfl :
      ∀ {γ : Y}, γ = α → ∀ hle : γ ≤ β, HEq (ℬ.map hle b) (ℬ.map h b)) hi inf_le_right

/-- Explicit formula for `WeakLeftBrace.rhoFun` on a strong semilattice of skew left braces. -/
@[grind =] theorem rhoFun_apply (ℬ : StrongSemilatticeBundle Y B)
    (y x : WeakLeftBrace.StrongSemilattice ℬ) :
    WeakLeftBrace.rhoFun y x = ⟨x.idx ⊓ y.idx,
      SkewLeftBrace.rhoFun (ℬ.map inf_le_right y.val) (ℬ.map inf_le_left x.val)⟩ := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩
  rw [WeakLeftBrace.rhoFun_apply, WeakLeftBrace.StrongSemilattice.lambdaFun_apply,
    WeakLeftBrace.StrongSemilattice.star_mk, mul_of_le_left ℬ (inf_le_left : α ⊓ β ≤ α),
    mul_of_le_left ℬ (inf_le_right : α ⊓ β ≤ β), SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul,
    mul_assoc]

@[simp, grind =] theorem mk_rhoFun_mk (ℬ : StrongSemilatticeBundle Y B) {α : Y} (a b : B α) :
    WeakLeftBrace.rhoFun (⟨α, b⟩ : WeakLeftBrace.StrongSemilattice ℬ) ⟨α, a⟩ =
      ⟨α, SkewLeftBrace.rhoFun b a⟩ := by
  rw [rhoFun_apply]; refine WeakLeftBrace.StrongSemilattice.ext (inf_idem α) ?_
  exact (by rintro _ rfl h₁ h₂; rw [ℬ.map_refl, ℬ.map_refl] : ∀ {β : Y} (h : β = α)
    (h₁ h₂ : β ≤ α), HEq (SkewLeftBrace.rhoFun (ℬ.map h₁ b) (ℬ.map h₂ a))
      (SkewLeftBrace.rhoFun b a)) (inf_idem α) inf_le_right inf_le_left

/-- Pointwise evaluation of `WeakLeftBrace.toBraidSolution (StrongSemilattice ℬ)` on fiber pairs
`⟨α, a⟩, ⟨β, b⟩`. -/
theorem toBraidSolution_mk_mk (ℬ : StrongSemilatticeBundle Y B) (α β : Y) (a : B α) (b : B β) :
    WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) (⟨α, a⟩, ⟨β, b⟩) =
      (⟨α ⊓ β, (SkewLeftBrace.toBraidSolution (B (α ⊓ β))
          (ℬ.map inf_le_left a, ℬ.map inf_le_right b)).1⟩,
       ⟨α ⊓ β, (SkewLeftBrace.toBraidSolution (B (α ⊓ β))
          (ℬ.map inf_le_left a, ℬ.map inf_le_right b)).2⟩) := by
  rw [WeakLeftBrace.toBraidSolution_apply, WeakLeftBrace.StrongSemilattice.lambdaFun_apply,
    rhoFun_apply, SkewLeftBrace.toBraidSolution_apply]

/-- Proposition (`arXiv.tex:608-610`): `WeakLeftBrace.toBraidSolution (StrongSemilattice ℬ)` is
`YangBaxter.SolEquiv` to the strong semilattice of fiber solutions on `B α`. -/
def toBraidSolution_solEquiv (ℬ : StrongSemilatticeBundle Y B) :
    YangBaxter.SolEquiv (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))
      (YangBaxter.StrongSemilatticeSolution (solutionBundle ℬ)) where
  toFun p := ⟨p.idx, p.val⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_sol := fun ⟨α, a⟩ ⟨β, b⟩ ↦ by
    rw [YangBaxter.strongSemilatticeSolution_apply, toBraidSolution_mk_mk,
      solutionBundle_map_apply, solutionBundle_map_apply]

@[simp, grind =] theorem toBraidSolution_solEquiv_apply (ℬ : StrongSemilatticeBundle Y B)
    (p : WeakLeftBrace.StrongSemilattice ℬ) : toBraidSolution_solEquiv ℬ p = ⟨p.idx, p.val⟩ := by
  rfl
@[simp, grind =] theorem toBraidSolution_solEquiv_symm_apply (ℬ : StrongSemilatticeBundle Y B)
    (q : Σ α : Y, B α) : (toBraidSolution_solEquiv ℬ).symm q = ⟨q.1, q.2⟩ := by rfl

/-- The Yang--Baxter equation for `WeakLeftBrace.toBraidSolution (StrongSemilattice ℬ)`
derived via `th_sol_sss` and `toBraidSolution_solEquiv`. -/
theorem toBraidSolution_isYBESolution (ℬ : StrongSemilatticeBundle Y B) :
    YangBaxter.IsYBESolution
      (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ)) :=
  (toBraidSolution_solEquiv ℬ).isYBESolution_iff.mpr
    (th_sol_sss (solutionBundle ℬ) fun _ ↦ SkewLeftBrace.isYBESolution_toBraidSolution)

end StrongSemilattice

/-- General form of `arXiv.tex:608-610` for any dual weak brace $S$: its braid solution is
`SolEquiv` to the strong semilattice of fiber solutions on `DualFiber S e`. -/
noncomputable def dualWeakBrace_toBraidSolution_solEquiv (S : Type*) [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    YangBaxter.SolEquiv (WeakLeftBrace.toBraidSolution S)
      (YangBaxter.StrongSemilatticeSolution
        (StrongSemilattice.solutionBundle (dualBundle S hD))) :=
  let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
  (equivStrongSemilattice S hD).solEquiv.trans
    (StrongSemilattice.toBraidSolution_solEquiv (dualBundle S hD))

/-- Every fiber solution in `solutionBundle` is bijective and non-degenerate, and `S`'s solution
is isomorphic to the strong semilattice of its fiber solutions. -/
theorem dualWeakBrace_toBraidSolution_nonempty (S : Type*) [WeakLeftBrace S]
    (hD : WeakLeftBrace.IsDual S) :
    let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
    Nonempty (YangBaxter.SolEquiv (WeakLeftBrace.toBraidSolution S)
      (YangBaxter.StrongSemilatticeSolution
        (StrongSemilattice.solutionBundle (dualBundle S hD)))) ∧
      ∀ e : IdempotentPoset S,
        YangBaxter.IsNondegenerateYBESolution (SkewLeftBrace.toBraidSolution (DualFiber S e)) ∧
          Function.Bijective (SkewLeftBrace.toBraidSolution (DualFiber S e)) :=
  let _ : Fact (WeakLeftBrace.IsDual S) := ⟨hD⟩
  ⟨⟨dualWeakBrace_toBraidSolution_solEquiv S hD⟩, fun _ ↦
    ⟨SkewLeftBrace.isNondegenerateYBESolution_toBraidSolution,
      SkewLeftBrace.bijective_toBraidSolution⟩⟩

/-! ### 5. Finite Period Corollary and Sharp Repair (`cor_period_index`, `arXiv.tex:618-619`) -/

private lemma solEquiv_iterate_apply {X₁ X₂ : Type*} {r₁ : X₁ × X₁ → X₁ × X₁}
    {r₂ : X₂ × X₂ → X₂ × X₂} (e : YangBaxter.SolEquiv r₁ r₂) (n : ℕ) (p : X₁ × X₁) :
    r₂^[n] (Prod.map e e p) = Prod.map e e (r₁^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e.map_prod]
private lemma solEquiv_iterate_eq_self_iff {X₁ X₂ : Type*} {r₁ : X₁ × X₁ → X₁ × X₁}
    {r₂ : X₂ × X₂ → X₂ × X₂} (e : YangBaxter.SolEquiv r₁ r₂) (n : ℕ) :
    r₁^[n] = r₁ ↔ r₂^[n] = r₂ := by
  have hinj : Function.Injective (Prod.map e e) := e.bijective.prodMap e.bijective |>.injective
  refine ⟨fun h ↦ funext fun ⟨x', y'⟩ ↦ ?_, fun h ↦ funext fun p ↦ hinj ?_⟩
  · have hinv : Prod.map e e (e.symm x', e.symm y') = (x', y') := by
      simp only [Prod.map_apply, YangBaxter.SolEquiv.apply_symm_apply]
    rw [← hinv, solEquiv_iterate_apply, h, e.map_prod]
  · rw [← solEquiv_iterate_apply, h, e.map_prod]

/-- Unconditional `cor_period_index` (`arXiv.tex:618-619`): for finite `ℬ` and
$m = \mathrm{lcm}_\alpha\, p(r_\alpha)$, we have $1 \le m$ and $r^{m+1} = r$. -/
theorem cor_period_index_unconditional {Y : Type*} [SemilatticeInf Y] [Fintype Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] [∀ α, Finite (B α)]
    (ℬ : StrongSemilatticeBundle Y B) :
    let m : ℕ := Finset.univ.lcm fun α ↦
      orderOf (Equiv.ofBijective (SkewLeftBrace.toBraidSolution (B α))
        SkewLeftBrace.bijective_toBraidSolution)
    1 ≤ m ∧ (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))^[m + 1] =
      WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) := by
  have h := YangBaxter.StrongSemilatticeSolution.iterate_lcm_orderOf
    (StrongSemilattice.solutionBundle ℬ) fun _ ↦ SkewLeftBrace.bijective_toBraidSolution
  exact ⟨h.1, (solEquiv_iterate_eq_self_iff (StrongSemilattice.toBraidSolution_solEquiv ℬ) _).mpr
    h.2.1⟩

/-- Sharp repair of `cor_period_index` (`arXiv.tex:618-619`): when `∃ α : Y, Nontrivial (B α)`,
the LCM period $m$ is even ($m = 2k$) and satisfies $r^{2k + 1} = r$. -/
theorem cor_period_index {Y : Type*} [SemilatticeInf Y] [Fintype Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] [∀ α, Finite (B α)]
    (ℬ : StrongSemilatticeBundle Y B) (hnt : ∃ α : Y, Nontrivial (B α)) :
    let m : ℕ := Finset.univ.lcm fun α ↦
      orderOf (Equiv.ofBijective (SkewLeftBrace.toBraidSolution (B α))
        SkewLeftBrace.bijective_toBraidSolution)
    ∃ k : ℕ, 2 * k = m ∧
      (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))^[2 * k + 1] =
        WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) := by
  intro m; obtain ⟨α, hα⟩ := hnt
  obtain ⟨k, hk⟩ := YangBaxter.StrongSemilatticeSolution.two_dvd_lcm_orderOf_of_skewLeftBrace
    (StrongSemilattice.solutionBundle ℬ) (fun _ ↦ SkewLeftBrace.bijective_toBraidSolution)
    ⟨α, B α, inferInstance, hα, ⟨YangBaxter.SolEquiv.refl _⟩⟩
  exact ⟨k, hk.symm, by rw [← hk]; exact (cor_period_index_unconditional ℬ).2⟩

/-- Counterexample to literal evenness $2k = \mathrm{lcm}_\alpha\, p(r_\alpha)$ in
`cor_period_index` (`arXiv.tex:618-619`): for $Y = \mathrm{PUnit}$ and trivial subsingleton
fiber, the LCM period is $m = 1$ (odd). -/
theorem cor_period_index_subsingleton_counterexample :
    let ℬ := StrongSemilatticeBundle.const PUnit.{1} (TrivialSkewLeftBrace PUnit.{1})
    let m : ℕ := Finset.univ.lcm fun _ : PUnit.{1} ↦
      orderOf (Equiv.ofBijective (SkewLeftBrace.toBraidSolution (TrivialSkewLeftBrace PUnit.{1}))
        SkewLeftBrace.bijective_toBraidSolution)
    m = 1 ∧ (¬ ∃ k : ℕ, 2 * k = m) ∧
      (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))^[m + 1] =
        WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) := by
  intro ℬ m
  have hm : m = 1 := by
    have h1 : Equiv.ofBijective (SkewLeftBrace.toBraidSolution (TrivialSkewLeftBrace PUnit.{1}))
        SkewLeftBrace.bijective_toBraidSolution = 1 :=
      Equiv.ext fun _ ↦ Prod.ext (TrivialSkewLeftBrace.ext (Subsingleton.elim _ _))
        (TrivialSkewLeftBrace.ext (Subsingleton.elim _ _))
    dsimp only [m]
    rw [show (Finset.univ : Finset PUnit.{1}) = {PUnit.unit} from rfl, Finset.lcm_singleton, h1,
      orderOf_one]; rfl
  exact ⟨hm, fun ⟨k, hk⟩ ↦ by omega, (cor_period_index_unconditional ℬ).2⟩

/-! ### 6. Cubic Solution Corollary for Strong Semilattices of Braces (`arXiv.tex:623-625`) -/

/-- Corollary (`arXiv.tex:623-625`): if every fiber is a left brace (`LeftBrace (B α)`), then
$r^3 = r$ (without requiring `Finite Y`). -/
theorem cor_cubic_of_leftBrace {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, LeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))^[3] =
      WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) :=
  (solEquiv_iterate_eq_self_iff (StrongSemilattice.toBraidSolution_solEquiv ℬ) 3).mpr
    (YangBaxter.StrongSemilatticeSolution.iterate_cubic_of_involutive
      (StrongSemilattice.solutionBundle ℬ) fun α ↦
        LeftBrace.isInvolutiveYBESolution_toBraidSolution (B α))

/-- Equivalent form of the cubic solution corollary (`arXiv.tex:623-625`) for a bundle of
additively commutative skew left braces (`∀ α (x y : B α), x + y = y + x`). -/
theorem cor_cubic_of_add_comm {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hcomm : ∀ α : Y, ∀ x y : B α, x + y = y + x) :
    (WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ))^[3] =
      WeakLeftBrace.toBraidSolution (WeakLeftBrace.StrongSemilattice ℬ) := by
  have hinv : ∀ α : Y, YangBaxter.IsInvolutiveYBESolution (SkewLeftBrace.toBraidSolution (B α)) :=
    fun α ↦ @LeftBrace.isInvolutiveYBESolution_toBraidSolution (B α)
      { add_comm := hcomm α
        mul_add_add_self := fun a b c ↦ by
          rw [SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc (a * b) (-a) (a * c),
            hcomm α (-a) (a * c), ← add_assoc (a * b) (a * c) (-a),
            add_assoc (a * b + a * c) (-a) a, neg_add_cancel, add_zero] }
  exact (solEquiv_iterate_eq_self_iff (StrongSemilattice.toBraidSolution_solEquiv ℬ) 3).mpr
    (YangBaxter.StrongSemilatticeSolution.iterate_cubic_of_involutive
      (StrongSemilattice.solutionBundle ℬ) hinv)

end Papers.arxiv_2307_03540
