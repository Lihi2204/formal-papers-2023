module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Antisymmetrization
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Partially Ordered Time (POT)

This module formalizes the foundational definitions of Section 2 (Preliminaries) and Section 3.1
(Partially Ordered Time: Definitions) of Eriksson and Lagerkvist,
*A Fast Algorithm for Consistency Checking Partially Ordered Time* (`arXiv:2305.15917`).

## Main definitions

- `PotRel`: the four basic relations `{<, >, ∥, =}` of the point algebra for partially ordered time.
- `PotConstraint`, `PotProblem`, `PotProblem.IsSatisfiable`: binary constraint networks and
  satisfiability over partial orders (`main.tex:304-306`).
- `RelNet`, `MultiRelNet`, `IsConsistentRelNet`, `IsConsistentMultiRelNet`: relational and
  multi-relational networks and their consistency (`main.tex:328-340`).
- `IsStub`, `leMrn`, `ltMrn`, `IsMaxGeneral`, `IsLocallyConsistent`, `composePO`:
  partial-order stubs, the refinement order `⪯`, local consistency, and the composition `P ∘ f`
  (`main.tex:320-379`).
- `IsTOP`, `IsPTOP`, `orientPair`: total orderings of pairs (TOPs), proper TOPs (PTOPs), and pair
  orientation `P^{x < y}` (`main.tex:394-397`, `645`, `749-751`).
- `IsLink`, `LinksOverlap`, `IsChain`, `IsBrokenChain`: links and chains in `P ∘ f`
  (`main.tex:405-436`).
- `IsParLarger`, `IsParMaximal`: the `∥`-larger comparability relation and `∥`-maximality
  (`main.tex:506-517`).
- `IsPathChainPair`: polynomial-time alternating path-chain membership used in the repaired
  reduction.
- `RawConstraint`, `RawPotInstance`, `encRawPotInstance`: concrete finite POT instances and their
  binary/unary Turing-machine encoding.
-/

public section

namespace Papers.arxiv_2305_15917

open Turing.MultiTapeTM

universe u

/-- The four basic binary relations `{<, >, ∥, =}` of the point algebra for partially ordered
time (`main.tex:241, 302`). -/
public inductive PotRel : Type
  | lt : PotRel
  | gt : PotRel
  | par : PotRel
  | eq : PotRel
  deriving DecidableEq, Repr

namespace PotRel

/-- Inversion of a basic point-algebra relation: swaps `<` and `>`, fixes `∥` and `=`. -/
@[expose]
public def inv : PotRel → PotRel
  | .lt => .gt
  | .gt => .lt
  | .par => .par
  | .eq => .eq

@[simp]
public theorem inv_lt : inv .lt = .gt := rfl

@[simp]
public theorem inv_gt : inv .gt = .lt := rfl

@[simp]
public theorem inv_par : inv .par = .par := rfl

@[simp]
public theorem inv_eq : inv .eq = .eq := rfl

@[simp]
public theorem inv_inv (r : PotRel) : r.inv.inv = r := by
  cases r <;> rfl

public theorem inv_injective : Function.Injective inv :=
  Function.Involutive.injective inv_inv

/-- Numeric index in `Fin 4` of a basic relation (`< ↦ 0`, `> ↦ 1`, `∥ ↦ 2`, `= ↦ 3`). -/
@[expose]
public def toFin : PotRel → Fin 4
  | .lt => 0
  | .gt => 1
  | .par => 2
  | .eq => 3

/-- Inverse of `PotRel.toFin`. -/
@[expose]
public def ofFin : Fin 4 → PotRel
  | ⟨0, _⟩ => .lt
  | ⟨1, _⟩ => .gt
  | ⟨2, _⟩ => .par
  | ⟨3, _⟩ => .eq

/-- Equivalence `PotRel ≃ Fin 4`. -/
@[expose]
public def equivFin : PotRel ≃ Fin 4 where
  toFun := toFin
  invFun := ofFin
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

public instance : Fintype PotRel :=
  Fintype.ofEquiv (Fin 4) equivFin.symm

@[simp]
public theorem card_potRel : Fintype.card PotRel = 4 := by
  simpa using Fintype.card_congr equivFin

/-- All four basic relations as a list. -/
@[expose]
public def allList : List PotRel := [.lt, .gt, .par, .eq]

public theorem mem_allList (r : PotRel) : r ∈ allList := by
  cases r <;> simp [allList]

/-- Invert a finset of basic relations elementwise. -/
public def invSet (s : Finset PotRel) : Finset PotRel :=
  s.image inv

@[simp]
public theorem mem_invSet {s : Finset PotRel} {r : PotRel} :
    r ∈ invSet s ↔ r.inv ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨t, ht, rfl⟩
    simpa using ht
  · intro h
    exact Finset.mem_image.mpr ⟨r.inv, h, inv_inv r⟩

@[simp]
public theorem invSet_invSet (s : Finset PotRel) : invSet (invSet s) = s := by
  ext r
  simp

@[simp]
public theorem invSet_empty : invSet ∅ = ∅ := by
  ext r
  simp

public theorem invSet_eq_empty_iff {s : Finset PotRel} : invSet s = ∅ ↔ s = ∅ := by
  constructor
  · intro h
    ext r
    simp only [Finset.notMem_empty, iff_false]
    intro hr
    have hmem : r.inv ∈ invSet s := mem_invSet.mpr (by simpa using hr)
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro rfl
    exact invSet_empty

public theorem invSet_mono {s t : Finset PotRel} (h : s ⊆ t) : invSet s ⊆ invSet t := by
  intro r hr
  exact mem_invSet.mpr (h (mem_invSet.mp hr))

end PotRel

/-- Relation `⊙_P ∈ {<, >, ∥, =}` induced by a partial order `P` on `S` (`main.tex:302`). -/
public noncomputable def inducedRel {S : Type*} (P : PartialOrder S) (a b : S) : PotRel := by
  classical
  exact if P.le a b then (if P.le b a then .eq else .lt)
    else (if P.le b a then .gt else .par)

public theorem inducedRel_eq_lt_iff {S : Type*} (P : PartialOrder S) (a b : S) :
    inducedRel P a b = .lt ↔ P.lt a b := by
  classical
  unfold inducedRel
  rw [P.lt_iff_le_not_ge]
  by_cases h1 : P.le a b <;> by_cases h2 : P.le b a <;> simp [h1, h2]

public theorem inducedRel_eq_gt_iff {S : Type*} (P : PartialOrder S) (a b : S) :
    inducedRel P a b = .gt ↔ P.lt b a := by
  classical
  unfold inducedRel
  rw [P.lt_iff_le_not_ge]
  by_cases h1 : P.le a b <;> by_cases h2 : P.le b a <;> simp [h1, h2]

public theorem inducedRel_eq_eq_iff {S : Type*} (P : PartialOrder S) (a b : S) :
    inducedRel P a b = .eq ↔ a = b := by
  classical
  unfold inducedRel
  by_cases h1 : P.le a b <;> by_cases h2 : P.le b a
  · simp [P.le_antisymm a b h1 h2]
  · have hne : a ≠ b := fun he => h2 (he ▸ P.le_refl a)
    simp [h1, h2, hne]
  · have hne : a ≠ b := fun he => h1 (he ▸ P.le_refl a)
    simp [h1, h2, hne]
  · have hne : a ≠ b := fun he => h1 (he ▸ P.le_refl a)
    simp [h1, h2, hne]

public theorem inducedRel_eq_par_iff {S : Type*} (P : PartialOrder S) (a b : S) :
    inducedRel P a b = .par ↔ ¬ P.le a b ∧ ¬ P.le b a := by
  classical
  unfold inducedRel
  by_cases h1 : P.le a b <;> by_cases h2 : P.le b a <;> simp [h1, h2]

@[simp]
public theorem inducedRel_self {S : Type*} (P : PartialOrder S) (a : S) :
    inducedRel P a a = .eq :=
  (inducedRel_eq_eq_iff P a a).mpr rfl

public theorem inducedRel_swap {S : Type*} (P : PartialOrder S) (a b : S) :
    inducedRel P b a = (inducedRel P a b).inv := by
  classical
  unfold inducedRel
  by_cases h1 : P.le a b <;> by_cases h2 : P.le b a <;> simp [h1, h2]

public theorem inducedRel_le_iff {S : Type*} (P : PartialOrder S) (a b : S) :
    (inducedRel P a b = .lt ∨ inducedRel P a b = .eq) ↔ P.le a b := by
  let _ : PartialOrder S := P
  rw [inducedRel_eq_lt_iff, inducedRel_eq_eq_iff]
  exact le_iff_lt_or_eq.symm

/-- A binary constraint `c(x, y)` in a POT instance (`main.tex:305`). -/
@[ext]
public structure PotConstraint (V : Type*) where
  /-- First variable of the binary constraint. -/
  lhs : V
  /-- Second variable of the binary constraint. -/
  rhs : V
  /-- Set of allowed basic relations `c ⊆ {<, >, ∥, =}`. -/
  allowed : Finset PotRel

/-- An instance `I = (V, C)` of Partially Ordered Time (`main.tex:304-306`). -/
@[ext]
public structure PotProblem (V : Type*) where
  /-- Set of binary constraints `C`. -/
  constraints : Set (PotConstraint V)

/-- Satisfiability of a POT instance `I = (V, C)`: existence of a partial order `P = (S, ≤)` and
an assignment `h : V → S` satisfying all constraints (`main.tex:306`). -/
@[expose]
public def PotProblem.IsSatisfiable {V : Type u} (I : PotProblem V) : Prop :=
  ∃ (S : Type u) (P : PartialOrder S) (h : V → S),
    ∀ c ∈ I.constraints, inducedRel P (h c.lhs) (h c.rhs) ∈ c.allowed

/-- Satisfiability with the explicit cardinality bound `|S| ≤ |V|` from `main.tex:306`. -/
@[expose]
public def PotProblem.IsSatisfiableBounded {V : Type u} [Fintype V] (I : PotProblem V) : Prop :=
  ∃ (S : Type u) (P : PartialOrder S) (_ : Fintype S) (h : V → S),
    Fintype.card S ≤ Fintype.card V ∧
    ∀ c ∈ I.constraints, inducedRel P (h c.lhs) (h c.rhs) ∈ c.allowed

/-- On finite variable sets, `IsSatisfiable` is equivalent to `IsSatisfiableBounded` (`|S| ≤ |V|`)
by restricting `S` to `Set.range h`. -/
public theorem PotProblem.isSatisfiable_iff_bounded {V : Type u} [Fintype V]
    (I : PotProblem V) : I.IsSatisfiable ↔ I.IsSatisfiableBounded := by
  classical
  constructor
  · rintro ⟨S, P, h, hsat⟩
    let _ : PartialOrder S := P
    let S' := Set.range h
    let P' : PartialOrder S' := Subtype.partialOrder (· ∈ S')
    let h' : V → S' := fun v => ⟨h v, v, rfl⟩
    let _ : Fintype S' := Fintype.ofFinite S'
    refine ⟨S', P', inferInstance, h', Fintype.card_range_le h, ?_⟩
    intro c hc
    have hrel : inducedRel P' (h' c.lhs) (h' c.rhs) = inducedRel P (h c.lhs) (h c.rhs) := by
      unfold inducedRel
      rfl
    rw [hrel]
    exact hsat c hc
  · rintro ⟨S, P, _, h, _, hsat⟩
    exact ⟨S, P, h, hsat⟩

/-- A relational network `g : V × V → {<, >, ∥, =}` over `V` (`main.tex:332`). -/
public abbrev RelNet (V : Type*) := V → V → PotRel

/-- A multi-relational network `f : V × V → P({<, >, ∥, =})` over `V` (`main.tex:335`). -/
public abbrev MultiRelNet (V : Type*) := V → V → Finset PotRel

/-- `g` is a relational network for POT instance `I` (`main.tex:332-333`). -/
@[expose]
public def IsRelNetFor {V : Type*} (I : PotProblem V) (g : RelNet V) : Prop :=
  ∀ c ∈ I.constraints, g c.lhs c.rhs ∈ c.allowed

/-- `f` is a multi-relational network for POT instance `I` (`main.tex:335-336`). -/
@[expose]
public def IsMultiRelNetFor {V : Type*} (I : PotProblem V) (f : MultiRelNet V) : Prop :=
  ∀ c ∈ I.constraints, f c.lhs c.rhs ⊆ c.allowed

/-- A relational network `g` is consistent if it is induced by some partial order `(S, ≤)` and
map `h : V → S` (`main.tex:339`). -/
@[expose]
public def IsConsistentRelNet {V : Type u} (g : RelNet V) : Prop :=
  ∃ (S : Type u) (P : PartialOrder S) (h : V → S), ∀ x y, inducedRel P (h x) (h y) = g x y

/-- Exact algebraic characterization of consistent relational networks: reflexivity,
antisymmetric inversion, and transitivity of `≤` and `<`. -/
public theorem isConsistentRelNet_iff {V : Type u} (g : RelNet V) :
    IsConsistentRelNet g ↔
      (∀ x, g x x = .eq) ∧
      (∀ x y, g y x = (g x y).inv) ∧
      (∀ x y z, (g x y = .lt ∨ g x y = .eq) → (g y z = .lt ∨ g y z = .eq) →
        (g x z = .lt ∨ g x z = .eq) ∧ ((g x y = .lt ∨ g y z = .lt) → g x z = .lt)) := by
  constructor
  · rintro ⟨S, P, h, hg⟩
    let _ : PartialOrder S := P
    refine ⟨fun x => by rw [← hg, inducedRel_self],
      fun x y => by rw [← hg y x, ← hg x y, inducedRel_swap], ?_⟩
    intro x y z hxy hyz
    rw [← hg, inducedRel_le_iff] at hxy hyz
    have hxz : P.le (h x) (h z) := P.le_trans _ _ _ hxy hyz
    refine ⟨by simpa [hg] using (inducedRel_le_iff P (h x) (h z)).mpr hxz, ?_⟩
    intro hlt
    rw [← hg, inducedRel_eq_lt_iff]
    rcases hlt with h1 | h2
    · rw [← hg, inducedRel_eq_lt_iff] at h1
      exact lt_of_lt_of_le h1 hyz
    · rw [← hg, inducedRel_eq_lt_iff] at h2
      exact lt_of_le_of_lt hxy h2
  · rintro ⟨hrefl, hsymm, htrans⟩
    let r : V → V → Prop := fun x y => g x y = .lt ∨ g x y = .eq
    let pre : Preorder V :=
      { le := r
        le_refl := fun x => Or.inr (hrefl x)
        le_trans := fun x y z hxy hyz => (htrans x y z hxy hyz).1 }
    let _ : Preorder V := pre
    let S := Antisymmetrization V (· ≤ ·)
    let P : PartialOrder S := inferInstance
    let h : V → S := toAntisymmetrization (· ≤ ·)
    have hle_iff : ∀ a b : V, P.le (h a) (h b) ↔ r a b := fun _ _ => Iff.rfl
    have hlt_iff : ∀ a b : V, P.lt (h a) (h b) ↔ g a b = .lt := fun a b => by
      rw [P.lt_iff_le_not_ge, hle_iff a b, hle_iff b a]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with hlt | heq
        · exact hlt
        · exfalso; apply h2; right
          have := hsymm a b; rw [heq] at this; exact this
      · intro hlt
        refine ⟨Or.inl hlt, ?_⟩
        intro hba
        rcases hba with h1 | h2
        · have := hsymm a b; rw [hlt] at this; simp [this] at h1
        · have := hsymm a b; rw [hlt] at this; simp [this] at h2
    have heq_iff : ∀ a b : V, h a = h b ↔ g a b = .eq := fun a b => by
      rw [toAntisymmetrization_eq, AntisymmRel]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with hlt | heq
        · exfalso
          exact not_lt_of_ge (show P.le (h b) (h a) from h2) ((hlt_iff a b).mpr hlt)
        · exact heq
      · intro heq
        refine ⟨Or.inr heq, Or.inr ?_⟩
        have := hsymm a b; rw [heq] at this; exact this
    refine ⟨S, P, h, fun x y => ?_⟩
    cases hxy : g x y
    · exact (inducedRel_eq_lt_iff P (h x) (h y)).mpr ((hlt_iff x y).mpr hxy)
    · have hyx : g y x = .lt := by have := hsymm x y; rw [hxy] at this; exact this
      exact (inducedRel_eq_gt_iff P (h x) (h y)).mpr ((hlt_iff y x).mpr hyx)
    · refine (inducedRel_eq_par_iff P (h x) (h y)).mpr ⟨?_, ?_⟩
      · rw [hle_iff x y]; simp [r, hxy]
      · rw [hle_iff y x]
        have hyx : g y x = .par := by have := hsymm x y; rw [hxy] at this; exact this
        simp [r, hyx]
    · exact (inducedRel_eq_eq_iff P (h x) (h y)).mpr ((heq_iff x y).mpr hxy)

/-- The multi-relational network refinement order `f ⪯ f'` (`main.tex:348`). -/
@[expose]
public def leMrn {V : Type*} (f f' : MultiRelNet V) : Prop :=
  ∀ x y, f x y ⊆ f' x y

/-- The strict multi-relational network order `f ≺ f'` (`main.tex:350`). -/
@[expose]
public def ltMrn {V : Type*} (f f' : MultiRelNet V) : Prop :=
  leMrn f f' ∧ f ≠ f'

public theorem leMrn_refl {V : Type*} (f : MultiRelNet V) : leMrn f f :=
  fun _ _ => Finset.Subset.refl _

public theorem leMrn_trans {V : Type*} {f g h : MultiRelNet V}
    (h1 : leMrn f g) (h2 : leMrn g h) : leMrn f h :=
  fun x y => (h1 x y).trans (h2 x y)

public theorem leMrn_antisymm {V : Type*} {f g : MultiRelNet V}
    (h1 : leMrn f g) (h2 : leMrn g f) : f = g := by
  funext x y
  exact Finset.Subset.antisymm (h1 x y) (h2 x y)

/-- A multi-relational network `f` is consistent if some consistent relational network `g`
satisfies `g(x, y) ∈ f(x, y)` for all `x, y` (`main.tex:339, 357`). -/
@[expose]
public def IsConsistentMultiRelNet {V : Type u} (f : MultiRelNet V) : Prop :=
  ∃ g : RelNet V, IsConsistentRelNet g ∧ ∀ x y, g x y ∈ f x y

/-- The POT instance corresponding to a multi-relational network `f` (`main.tex:342-343`). -/
public def MultiRelNet.toPotProblem {V : Type*} (f : MultiRelNet V) : PotProblem V where
  constraints := { c | ∃ x y, c = ⟨x, y, f x y⟩ }

/-- Consistency of a multi-relational network `f` is equivalent to satisfiability of its
corresponding POT instance. -/
public theorem isConsistentMultiRelNet_iff_satisfiable {V : Type u} (f : MultiRelNet V) :
    IsConsistentMultiRelNet f ↔ f.toPotProblem.IsSatisfiable := by
  constructor
  · rintro ⟨g, ⟨S, P, h, hg⟩, hmem⟩
    refine ⟨S, P, h, ?_⟩
    rintro c ⟨x, y, rfl⟩
    rw [hg x y]
    exact hmem x y
  · rintro ⟨S, P, h, hsat⟩
    refine ⟨fun x y => inducedRel P (h x) (h y), ⟨S, P, h, fun _ _ => rfl⟩, ?_⟩
    intro x y
    exact hsat ⟨x, y, f x y⟩ ⟨x, y, rfl⟩

/-- Monotonicity of consistency under `leMrn`. -/
public theorem IsConsistentMultiRelNet.mono {V : Type u} {f f' : MultiRelNet V}
    (h : IsConsistentMultiRelNet f) (hle : leMrn f f') : IsConsistentMultiRelNet f' := by
  rcases h with ⟨g, hg, hmem⟩
  exact ⟨g, hg, fun x y => hle x y (hmem x y)⟩

/-- A multi-relational network `f` is maximally general within a predicate `Q` if no `f'`
satisfying `Q` has `f ≺ f'` (`main.tex:352`). -/
@[expose]
public def IsMaxGeneral {V : Type*} (Q : MultiRelNet V → Prop) (f : MultiRelNet V) : Prop :=
  Q f ∧ ∀ f', Q f' → ¬ ltMrn f f'

/-- Partial order `P` on `S` is a stub of `P'` on `S'` inside an ambient type `α`
(`main.tex:320-322`). -/
@[expose]
public def IsStub {α : Type*} {S S' : Set α} (P : PartialOrder S) (P' : PartialOrder S') :
    Prop :=
  ∃ hsub : S ⊆ S', ∀ (x y : S), P.le x y → P'.le ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩

/-- Same-carrier stub relation `P ⊆ P'` on `V`. -/
@[expose]
public def IsStubOn {V : Type*} (P P' : PartialOrder V) : Prop :=
  ∀ x y : V, P.le x y → P'.le x y

/-- Local consistency of `f` over a subset `s ⊆ V` (`main.tex:362-364`):
`f(x, y) = ⋃ g_i(x, y)` over all consistent relational networks `g_i ⪯ f` over `s`. -/
@[expose]
public def IsLocallyConsistent {V : Type u} (f : MultiRelNet V) (s : Set V) : Prop :=
  ∀ x (hx : x ∈ s) y (hy : y ∈ s) r,
    r ∈ f x y ↔
      ∃ g : RelNet s, IsConsistentRelNet g ∧ (∀ u v : s, g u v ∈ f u.1 v.1) ∧
        g ⟨x, hx⟩ ⟨y, hy⟩ = r

/-- Composition `P ∘ f` of a partial order `P = (V, ≤_P)` with a multi-relational network `f`
(`main.tex:368-379`, `def:FunderP`). -/
public noncomputable def composePO {V : Type*} (P : PartialOrder V) (f : MultiRelNet V) :
    MultiRelNet V := fun x y =>
  match inducedRel P x y with
  | .lt => (f x y).erase .gt
  | .gt => (f x y).erase .lt
  | .eq => f x y ∩ {.eq}
  | .par => f x y

public theorem composePO_le {V : Type*} (P : PartialOrder V) (f : MultiRelNet V) :
    leMrn (composePO P f) f := by
  intro x y
  unfold composePO
  cases inducedRel P x y
  · exact Finset.erase_subset _ _
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _
  · exact Finset.inter_subset_left

public theorem mem_composePO_iff {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    (x y : V) (r : PotRel) :
    r ∈ composePO P f x y ↔
      r ∈ f x y ∧
      (inducedRel P x y = .lt → r ≠ .gt) ∧
      (inducedRel P x y = .gt → r ≠ .lt) ∧
      (inducedRel P x y = .eq → r = .eq) := by
  unfold composePO
  cases h : inducedRel P x y <;> simp [Finset.mem_erase, and_comm]

public theorem composePO_lt_eq {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    {x y : V} (h : P.lt x y) :
    composePO P f x y = (f x y).erase .gt := by
  unfold composePO
  rw [(inducedRel_eq_lt_iff P x y).mpr h]

public theorem composePO_gt_eq {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    {x y : V} (h : P.lt y x) :
    composePO P f x y = (f x y).erase .lt := by
  unfold composePO
  rw [(inducedRel_eq_gt_iff P x y).mpr h]

public theorem composePO_self_eq {V : Type*} (P : PartialOrder V) (f : MultiRelNet V) (x : V) :
    composePO P f x x = f x x ∩ {.eq} := by
  unfold composePO
  rw [inducedRel_self]

public theorem composePO_par_eq {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    {x y : V} (h : inducedRel P x y = .par) :
    composePO P f x y = f x y := by
  unfold composePO
  rw [h]

public theorem composePO_idem {V : Type*} (P : PartialOrder V) (f : MultiRelNet V) :
    composePO P (composePO P f) = composePO P f := by
  funext x y
  ext r
  simp only [mem_composePO_iff]
  tauto

public theorem composePO_mono {V : Type*} (P : PartialOrder V) {f f' : MultiRelNet V}
    (hle : leMrn f f') : leMrn (composePO P f) (composePO P f') := by
  intro x y r hr
  rw [mem_composePO_iff] at hr ⊢
  exact ⟨hle x y hr.1, hr.2⟩

/-- A partial order `P = (V, ≤_P)` is a *total ordering of pairs* (TOP) if every `x ∈ V` is
incomparable to at most one `y ∈ V \ {x}` (`main.tex:394-397`). -/
@[expose]
public def IsTOP {V : Type*} (P : PartialOrder V) : Prop :=
  ∀ x y z : V, y ≠ x → z ≠ x →
    inducedRel P x y = .par → inducedRel P x z = .par → y = z

/-- A *proper total ordering of pairs* (PTOP) is a TOP in which every `x ∈ V` is either
incomparable to a unique `y ≠ x` or strictly greater than all `y ≠ x` (`main.tex:749-751`). -/
@[expose]
public def IsPTOP {V : Type*} (P : PartialOrder V) : Prop :=
  IsTOP P ∧
    ∀ x : V, (∃! y : V, y ≠ x ∧ inducedRel P x y = .par) ∨
      (∀ y : V, y ≠ x → inducedRel P y x = .lt)

/-- Adding `(x, y)` to a partial order `P` (`P^{x < y}` in `main.tex:645`). -/
@[expose]
public def orientPairRel {V : Type*} (P : PartialOrder V) (x y : V) : V → V → Prop :=
  fun u v => P.le u v ∨ (u = x ∧ v = y)

/-- In a TOP `P`, every element `z ∉ {x, y}` outside an incomparable pair `(x, y)` lies either
strictly below both `x, y` or strictly above both `x, y`. -/
public theorem IsTOP.lt_or_gt_of_par {V : Type*} {P : PartialOrder V} (hTOP : IsTOP P)
    {x y z : V} (hxy : inducedRel P x y = .par) (hzx : z ≠ x) (hzy : z ≠ y) :
    (P.lt z x ∧ P.lt z y) ∨ (P.lt x z ∧ P.lt y z) := by
  let _ : PartialOrder V := P
  have hxy_nle : ¬ P.le x y ∧ ¬ P.le y x := (inducedRel_eq_par_iff P x y).mp hxy
  have hxz_npar : inducedRel P x z ≠ .par := by
    intro hpar
    exact hzy (hTOP x y z (fun h => hxy_nle.1 (h ▸ P.le_refl x)) hzx hxy hpar).symm
  have hyz_npar : inducedRel P y z ≠ .par := by
    intro hpar
    have hyx : inducedRel P y x = .par := by rw [inducedRel_swap, hxy]; rfl
    exact hzx (hTOP y x z (fun h => hxy_nle.2 (h ▸ P.le_refl y)) hzy hyx hpar).symm
  have hxz_comp : P.lt x z ∨ P.lt z x := by
    cases h : inducedRel P x z with
    | lt => exact Or.inl ((inducedRel_eq_lt_iff P x z).mp h)
    | gt => exact Or.inr ((inducedRel_eq_gt_iff P x z).mp h)
    | eq => exact absurd ((inducedRel_eq_eq_iff P x z).mp h) hzx.symm
    | par => exact absurd h hxz_npar
  have hyz_comp : P.lt y z ∨ P.lt z y := by
    cases h : inducedRel P y z with
    | lt => exact Or.inl ((inducedRel_eq_lt_iff P y z).mp h)
    | gt => exact Or.inr ((inducedRel_eq_gt_iff P y z).mp h)
    | eq => exact absurd ((inducedRel_eq_eq_iff P y z).mp h) hzy.symm
    | par => exact absurd h hyz_npar
  rcases hxz_comp with hxz | hzx_lt <;> rcases hyz_comp with hyz | hzy_lt
  · exact Or.inr ⟨hxz, hyz⟩
  · exact absurd (lt_trans hxz hzy_lt).le hxy_nle.1
  · exact absurd (lt_trans hyz hzx_lt).le hxy_nle.2
  · exact Or.inl ⟨hzx_lt, hzy_lt⟩

/-- Orienting an incomparable pair `(x, y)` of a TOP `P` yields a partial order `P^{x < y}`
(`main.tex:645-646`). -/
@[expose, instance_reducible]
public def orientPair {V : Type*} (P : PartialOrder V) (hTOP : IsTOP P) {x y : V}
    (hxy : inducedRel P x y = .par) : PartialOrder V where
  le := orientPairRel P x y
  lt a b := orientPairRel P x y a b ∧ ¬ orientPairRel P x y b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl u := Or.inl (P.le_refl u)
  le_trans u v w huv hvw := by
    have hpar := (inducedRel_eq_par_iff P x y).mp hxy
    rcases huv with huv | ⟨hux, hvy⟩ <;> rcases hvw with hvw | ⟨hvx, hwy⟩
    · exact Or.inl (P.le_trans u v w huv hvw)
    · subst v; subst w
      by_cases hu : u = x
      · subst u; exact Or.inr ⟨rfl, rfl⟩
      · have huy : u ≠ y := fun h => hpar.2 (h ▸ huv)
        rcases hTOP.lt_or_gt_of_par hxy hu huy with ⟨_, huy_lt⟩ | ⟨hxu, _⟩
        · exact Or.inl huy_lt.le
        · exact absurd (P.le_antisymm u x huv hxu.le) hu
    · subst u; subst v
      by_cases hw : w = y
      · subst w; exact Or.inr ⟨rfl, rfl⟩
      · have hwx : w ≠ x := fun h => hpar.2 (h ▸ hvw)
        rcases hTOP.lt_or_gt_of_par hxy hwx hw with ⟨_, hyw⟩ | ⟨hxw, _⟩
        · exact absurd (P.le_antisymm y w hvw hyw.le) (Ne.symm hw)
        · exact Or.inl hxw.le
    · subst v
      exact absurd (hvx ▸ P.le_refl y) hpar.2
  le_antisymm u v huv hvu := by
    have hpar := (inducedRel_eq_par_iff P x y).mp hxy
    rcases huv with huv | ⟨hux, hvy⟩ <;> rcases hvu with hvu | ⟨hvx, huy⟩
    · exact P.le_antisymm u v huv hvu
    · subst v; subst u; exact absurd huv hpar.2
    · subst u; subst v; exact absurd hvu hpar.2
    · subst u; subst v; exact absurd (hvx ▸ P.le_refl y) hpar.2

/-- Orienting an incomparable pair of a TOP yields a TOP. -/
public theorem isTOP_orientPair {V : Type*} {P : PartialOrder V} (hTOP : IsTOP P)
    {x y : V} (hxy : inducedRel P x y = .par) : IsTOP (orientPair P hTOP hxy) := by
  intro a b c hba hca hab hac
  have hle : ∀ u v, P.le u v → (orientPair P hTOP hxy).le u v := fun u v h => Or.inl h
  have hpar_ab : inducedRel P a b = .par := by
    rw [inducedRel_eq_par_iff] at hab ⊢
    exact ⟨fun h => hab.1 (hle _ _ h), fun h => hab.2 (hle _ _ h)⟩
  have hpar_ac : inducedRel P a c = .par := by
    rw [inducedRel_eq_par_iff] at hac ⊢
    exact ⟨fun h => hac.1 (hle _ _ h), fun h => hac.2 (hle _ _ h)⟩
  exact hTOP a b c hba hca hpar_ab hpar_ac

/-- A *link* in `P ∘ f` (`main.tex:405-414`): a non-empty sequence of pairs
`(a_1, b_1) <_P ... <_P (a_n, b_n)` satisfying conditions (1)–(4). -/
@[expose]
public def IsLink {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    (pairs : List (V × V)) : Prop :=
  pairs ≠ [] ∧
  (∀ p ∈ pairs, inducedRel P p.1 p.2 = .par) ∧
  (∀ i (hi : i < pairs.length) j (hj : j < pairs.length), i < j →
    P.lt (pairs[i].1) (pairs[j].1) ∧ P.lt (pairs[i].2) (pairs[j].2)) ∧
  (∀ p ∈ pairs, (composePO P f p.1 p.2).erase .eq = {.lt, .gt}) ∧
  (∀ i (hi : i < pairs.length) j (hj : j < pairs.length), i < j →
    (composePO P f pairs[i].1 pairs[j].1).erase .eq = {.lt} ∧
    (composePO P f pairs[i].2 pairs[j].2).erase .eq = {.lt}) ∧
  (∀ i (hi : i < pairs.length) j (hj : j < pairs.length), i ≠ j →
    .par ∈ composePO P f pairs[i].1 pairs[j].2)

/-- Two links overlap if they share any pair (up to orientation, `main.tex:413`). -/
@[expose]
public def LinksOverlap {V : Type*} (L₁ L₂ : List (V × V)) : Prop :=
  ∃ p ∈ L₁, p ∈ L₂ ∨ (p.2, p.1) ∈ L₂

/-- Two links overlap in opposite directions (`main.tex:499, 657`). -/
@[expose]
public def LinksOverlapOpposite {V : Type*} (L₁ L₂ : List (V × V)) : Prop :=
  ∃ p ∈ L₁, (p.2, p.1) ∈ L₂

/-- A *chain* in `P ∘ f` (`main.tex:419-436`): head `x <_P y` tail with `(P ∘ f)(x, y) \ {=} = {∥}`
and a non-empty sequence of links satisfying conditions (1)–(5). -/
@[expose]
public def IsChain {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    (x y : V) (links : List (List (V × V))) : Prop :=
  P.lt x y ∧
  (composePO P f x y).erase .eq = {.par} ∧
  links ≠ [] ∧
  (∀ L ∈ links, IsLink P f L) ∧
  (∀ i (hi : i + 1 < links.length),
    ∀ p ∈ links[i], ∀ q ∈ links[i + 1], P.lt p.1 q.1) ∧
  (∀ L₁, links.head? = some L₁ → ∀ first, L₁.head? = some first →
    x = first.2 ∨ composePO P f x first.2 ⊆ {.lt, .eq}) ∧
  (∀ L_last, links.getLast? = some L_last → ∀ last, L_last.getLast? = some last →
    y = last.1 ∨ composePO P f last.1 y ⊆ {.lt, .eq}) ∧
  (∀ i (hi : i + 1 < links.length),
    ∀ p, links[i].getLast? = some p → ∀ q, links[i + 1].head? = some q →
      (composePO P f p.1 q.2).erase .eq = {.lt}) ∧
  (∀ i (hi : i < links.length) j (hj : j < links.length), i < j →
    ∀ p ∈ links[i], ∀ q ∈ links[j],
      (composePO P f p.1 q.1).erase .eq = {.lt, .par} ∧
      (composePO P f p.2 q.2).erase .eq = {.lt, .par})

/-- A chain is *broken* if some link has `(P ∘ f)(a_{i, i'}, b_{i, i'}) = {<}` for all `i'`
(`main.tex:433`). -/
@[expose]
public def IsBrokenChain {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    (links : List (List (V × V))) : Prop :=
  ∃ L ∈ links, ∀ p ∈ L, composePO P f p.1 p.2 = {.lt}

/-- Relation `f` is `∥`-larger than `g` (`main.tex:506-515`, `def:||larger`). -/
@[expose]
public def IsParLarger {V : Type*} (f g : RelNet V) : Prop :=
  (∀ x y,
    (g x y = .par → f x y = .par) ∧
    (g x y = .lt → f x y = .lt ∨ f x y = .par) ∧
    (g x y = .gt → f x y = .gt ∨ f x y = .par)) ∧
  f ≠ g

/-- Reflexive closure `f ⪰_∥ g` of the `∥`-larger relation. -/
@[expose]
public def IsParLargerEq {V : Type*} (f g : RelNet V) : Prop :=
  ∀ x y,
    (g x y = .par → f x y = .par) ∧
    (g x y = .lt → f x y = .lt ∨ f x y = .par) ∧
    (g x y = .gt → f x y = .gt ∨ f x y = .par)

/-- `g` is `∥`-maximal within a predicate `Q` (`main.tex:516`). -/
@[expose]
public def IsParMaximal {V : Type*} (Q : RelNet V → Prop) (g : RelNet V) : Prop :=
  Q g ∧ ∀ f, Q f → ¬ IsParLarger f g

/-- A directed pair `(a, b)` participates in an alternating *path-chain* in `P ∘ f`:
an alternating sequence `u ≤_F b_1 →_P a_1 ≤_F ... ≤_F b_m →_P a_m ≤_F v` with
`(P ∘ f)(u, v) \ {=} = {∥}` and `(P ∘ f)(a_i, b_i) \ {=} = {<, >}` passing through `(a, b)`.
Unlike `IsChain`, non-adjacent clique conditions (4)–(5) are omitted, making membership decidable
in polynomial time via DAG reachability while over-approximating `IsChain`. -/
@[expose]
public def IsPathChainPair {V : Type*} (P : PartialOrder V) (f : MultiRelNet V)
    (a b : V) : Prop :=
  ∃ (u v : V) (pairs : List (V × V)),
    P.lt u v ∧
    (composePO P f u v).erase .eq = {.par} ∧
    (a, b) ∈ pairs ∧
    (∀ p ∈ pairs, inducedRel P p.1 p.2 = .par ∧
      (composePO P f p.1 p.2).erase .eq = {.lt, .gt}) ∧
    (∀ i (hi : i + 1 < pairs.length),
      P.lt pairs[i].1 pairs[i + 1].1 ∧
      composePO P f pairs[i].1 pairs[i + 1].2 ⊆ {.lt, .eq}) ∧
    (∀ first, pairs.head? = some first →
      u = first.2 ∨ (P.lt u first.2 ∧ composePO P f u first.2 ⊆ {.lt, .eq})) ∧
    (∀ last, pairs.getLast? = some last →
      v = last.1 ∨ (P.lt last.1 v ∧ composePO P f last.1 v ⊆ {.lt, .eq}))

/-! ### Concrete Finite POT Instances and Turing-Machine Encodings -/

/-- A concrete binary constraint on `ℕ`-indexed variables with a 4-bit relation mask. -/
@[ext]
public structure RawConstraint where
  /-- First variable index. -/
  lhs : ℕ
  /-- Second variable index. -/
  rhs : ℕ
  /-- Whether `<` is allowed. -/
  hasLt : Bool
  /-- Whether `>` is allowed. -/
  hasGt : Bool
  /-- Whether `∥` is allowed. -/
  hasPar : Bool
  /-- Whether `=` is allowed. -/
  hasEq : Bool
  deriving DecidableEq, Repr

/-- Convert a `RawConstraint` relation mask to a `Finset PotRel`. -/
@[expose]
public def RawConstraint.allowedSet (c : RawConstraint) : Finset PotRel :=
  (if c.hasLt then {.lt} else ∅) ∪
  (if c.hasGt then {.gt} else ∅) ∪
  (if c.hasPar then {.par} else ∅) ∪
  (if c.hasEq then {.eq} else ∅)

@[simp]
public theorem RawConstraint.mem_allowedSet_lt (c : RawConstraint) :
    PotRel.lt ∈ c.allowedSet ↔ c.hasLt = true := by
  cases c with
  | mk _ _ b1 b2 b3 b4 => cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [allowedSet]

@[simp]
public theorem RawConstraint.mem_allowedSet_gt (c : RawConstraint) :
    PotRel.gt ∈ c.allowedSet ↔ c.hasGt = true := by
  cases c with
  | mk _ _ b1 b2 b3 b4 => cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [allowedSet]

@[simp]
public theorem RawConstraint.mem_allowedSet_par (c : RawConstraint) :
    PotRel.par ∈ c.allowedSet ↔ c.hasPar = true := by
  cases c with
  | mk _ _ b1 b2 b3 b4 => cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [allowedSet]

@[simp]
public theorem RawConstraint.mem_allowedSet_eq (c : RawConstraint) :
    PotRel.eq ∈ c.allowedSet ↔ c.hasEq = true := by
  cases c with
  | mk _ _ b1 b2 b3 b4 => cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [allowedSet]

/-- A concrete finite POT instance over `numVars` variables `Fin numVars`. -/
@[ext]
public structure RawPotInstance where
  /-- Number of variables `|V| = n`. -/
  numVars : ℕ
  /-- List of binary constraints `C`. -/
  constraints : List RawConstraint
  deriving DecidableEq, Repr

/-- Convert a `RawPotInstance` to a `PotProblem (Fin I.numVars)`. -/
public def RawPotInstance.toPotProblem (I : RawPotInstance) : PotProblem (Fin I.numVars) where
  constraints :=
    { c | ∃ rc ∈ I.constraints, ∃ (hl : rc.lhs < I.numVars) (hr : rc.rhs < I.numVars),
      c = ⟨⟨rc.lhs, hl⟩, ⟨rc.rhs, hr⟩, rc.allowedSet⟩ }

/-- Canonical multi-relational network of a concrete `RawPotInstance`: intersects all listed
constraints on `(x, y)` (and their inverses on `(y, x)`), starting from all 4 basic relations. -/
public def RawPotInstance.toMultiRelNet (I : RawPotInstance) : MultiRelNet (Fin I.numVars) :=
  fun x y =>
    I.constraints.foldl
      (fun acc rc =>
        let acc₁ := if rc.lhs = x.val ∧ rc.rhs = y.val then acc ∩ rc.allowedSet else acc
        if rc.lhs = y.val ∧ rc.rhs = x.val then acc₁ ∩ PotRel.invSet rc.allowedSet else acc₁)
      Finset.univ

/-- Membership characterization of `RawPotInstance.toMultiRelNet`. -/
public theorem RawPotInstance.mem_toMultiRelNet_iff (I : RawPotInstance)
    (x y : Fin I.numVars) (r : PotRel) :
    r ∈ I.toMultiRelNet x y ↔
      (∀ rc ∈ I.constraints, (rc.lhs = x.val ∧ rc.rhs = y.val → r ∈ rc.allowedSet) ∧
        (rc.lhs = y.val ∧ rc.rhs = x.val → r.inv ∈ rc.allowedSet)) := by
  unfold toMultiRelNet
  have hgen : ∀ (cs : List RawConstraint) (init : Finset PotRel),
      r ∈ cs.foldl
        (fun acc rc =>
          let acc₁ := if rc.lhs = x.val ∧ rc.rhs = y.val then acc ∩ rc.allowedSet else acc
          if rc.lhs = y.val ∧ rc.rhs = x.val then acc₁ ∩ PotRel.invSet rc.allowedSet else acc₁)
        init ↔
      r ∈ init ∧ ∀ rc ∈ cs, (rc.lhs = x.val ∧ rc.rhs = y.val → r ∈ rc.allowedSet) ∧
        (rc.lhs = y.val ∧ rc.rhs = x.val → r.inv ∈ rc.allowedSet) := by
    intro cs
    induction cs with
    | nil => intro init; simp
    | cons rc rest ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
      have hstep :
          r ∈ (let acc₁ := if rc.lhs = x.val ∧ rc.rhs = y.val then init ∩ rc.allowedSet else init
            if rc.lhs = y.val ∧ rc.rhs = x.val then acc₁ ∩ PotRel.invSet rc.allowedSet else acc₁) ↔
            r ∈ init ∧ (rc.lhs = x.val ∧ rc.rhs = y.val → r ∈ rc.allowedSet) ∧
              (rc.lhs = y.val ∧ rc.rhs = x.val → r.inv ∈ rc.allowedSet) := by
        dsimp only
        split_ifs with h1 h2 <;>
          (try simp only [Finset.mem_inter, PotRel.mem_invSet]) <;>
          tauto
      rw [hstep]
      tauto
  simpa using hgen I.constraints Finset.univ

/-- `I.toMultiRelNet` is a multi-relational network for `I.toPotProblem`. -/
public theorem RawPotInstance.isMultiRelNetFor_toMultiRelNet (I : RawPotInstance) :
    IsMultiRelNetFor I.toPotProblem I.toMultiRelNet := by
  rintro c ⟨rc, hrc, hl, hr, rfl⟩ r hr_mem
  exact ((I.mem_toMultiRelNet_iff ⟨rc.lhs, hl⟩ ⟨rc.rhs, hr⟩ r).mp hr_mem rc hrc).1 ⟨rfl, rfl⟩

/-- The decision problem `POT` over concrete finite instances (`main.tex:304-306`). -/
@[expose]
public def PotLang : Set RawPotInstance :=
  { I | I.toPotProblem.IsSatisfiable }

/-- Consistency of `I.toMultiRelNet` is equivalent to `I ∈ PotLang`. -/
public theorem RawPotInstance.isConsistentMultiRelNet_iff_mem_potLang (I : RawPotInstance) :
    IsConsistentMultiRelNet I.toMultiRelNet ↔ I ∈ PotLang := by
  constructor
  · rintro ⟨g, ⟨S, P, h, hg⟩, hmem⟩
    refine ⟨S, P, h, ?_⟩
    rintro c ⟨rc, hrc, hl, hr, rfl⟩
    rw [hg]
    exact I.isMultiRelNetFor_toMultiRelNet _ ⟨rc, hrc, hl, hr, rfl⟩ (hmem _ _)
  · rintro ⟨S, P, h, hsat⟩
    refine ⟨fun x y => inducedRel P (h x) (h y), ⟨S, P, h, fun _ _ => rfl⟩, ?_⟩
    intro x y
    rw [I.mem_toMultiRelNet_iff]
    intro rc hrc
    constructor
    · rintro ⟨hx, hy⟩
      have h1 : x = ⟨rc.lhs, hx ▸ x.isLt⟩ := Fin.ext hx.symm
      have h2 : y = ⟨rc.rhs, hy ▸ y.isLt⟩ := Fin.ext hy.symm
      rw [h1, h2]
      exact hsat _ ⟨rc, hrc, hx ▸ x.isLt, hy ▸ y.isLt, rfl⟩
    · rintro ⟨hy, hx⟩
      dsimp only
      have h1 : y = ⟨rc.lhs, hy ▸ y.isLt⟩ := Fin.ext hy.symm
      have h2 : x = ⟨rc.rhs, hx ▸ x.isLt⟩ := Fin.ext hx.symm
      rw [← inducedRel_swap P (h x) (h y), h1, h2]
      exact hsat _ ⟨rc, hrc, hy ▸ y.isLt, hx ▸ x.isLt, rfl⟩

/-- Encoding of `RawConstraint`: variable indices in binary (`encNat`) and the 4-bit mask in
`encBool`. -/
@[expose]
public def encRawConstraint : RawConstraint ↪ List Bool :=
  ⟨fun c =>
      encPair (encPair encNat encNat)
        (encPair (encPair encBool encBool) (encPair encBool encBool))
        ((c.lhs, c.rhs), ((c.hasLt, c.hasGt), (c.hasPar, c.hasEq))),
    fun c₁ c₂ h => by
      have h' := (encPair (encPair encNat encNat)
        (encPair (encPair encBool encBool) (encPair encBool encBool))).injective h
      cases c₁; cases c₂
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      rfl⟩

/-- Encoding of `RawPotInstance`: `numVars` in unary (`encUnary`, so `‖I‖ ≥ |V|`) paired with
`constraints` via `encList encRawConstraint`. -/
@[expose]
public def encRawPotInstance : RawPotInstance ↪ List Bool :=
  ⟨fun I => encPair encUnary (encList encRawConstraint) (I.numVars, I.constraints),
    fun I₁ I₂ h => by
      have h' := (encPair encUnary (encList encRawConstraint)).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

/-- The encoding length of `I` is at least `I.numVars`. -/
public theorem numVars_le_length_encRawPotInstance (I : RawPotInstance) :
    I.numVars ≤ (encRawPotInstance I).length := by
  change I.numVars ≤ (encPair encUnary (encList encRawConstraint) (I.numVars, I.constraints)).length
  rw [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Concrete non-degenerate example from Figure 1 (`main.tex:222-239`): three tasks `T_1, T_2, T_3`
with `T_1 < T_3`, `T_1 ∥ T_2`, and `T_2 ∈ {<, >} T_3`. -/
public def figure1Instance : RawPotInstance where
  numVars := 3
  constraints :=
    [ ⟨0, 2, true, false, false, false⟩,
      ⟨0, 1, false, false, true, false⟩,
      ⟨1, 2, true, true, false, false⟩ ]

/-- Figure 1 of the paper is satisfiable (non-vacuity witness for `PotLang`). -/
public theorem figure1Instance_mem_potLang : figure1Instance ∈ PotLang := by
  change figure1Instance.toPotProblem.IsSatisfiable
  let S := Fin 3
  let le : S → S → Prop := fun a b => a = b ∨ b = 2
  let P : PartialOrder S :=
    { le := le
      lt := fun a b => le a b ∧ ¬ le b a
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => Or.inl rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with rfl | rfl
        · exact hbc
        · rcases hbc with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
      le_antisymm := fun a b hab hba => by
        rcases hab with rfl | rfl
        · rfl
        · rcases hba with rfl | h2
          · rfl
          · exact h2 }
  refine ⟨S, P, id, ?_⟩
  rintro c ⟨rc, hrc, hl, hr, rfl⟩
  simp only [figure1Instance, List.mem_cons, List.not_mem_nil, or_false] at hrc
  rcases hrc with rfl | rfl | rfl
  · have hlt : P.lt 0 2 :=
      ⟨Or.inr rfl, by rintro (h | h) <;> exact absurd h (by decide)⟩
    have hrel := (inducedRel_eq_lt_iff P 0 2).mpr hlt
    change inducedRel P 0 2 ∈ RawConstraint.allowedSet ⟨0, 2, true, false, false, false⟩
    rw [hrel]
    decide
  · have hpar : inducedRel P 0 1 = .par := by
      rw [inducedRel_eq_par_iff]
      refine ⟨?_, ?_⟩ <;> (rintro (h | h) <;> exact absurd h (by decide))
    change inducedRel P 0 1 ∈ RawConstraint.allowedSet ⟨0, 1, false, false, true, false⟩
    rw [hpar]
    decide
  · have hlt : P.lt 1 2 :=
      ⟨Or.inr rfl, by rintro (h | h) <;> exact absurd h (by decide)⟩
    have hrel := (inducedRel_eq_lt_iff P 1 2).mpr hlt
    change inducedRel P 1 2 ∈ RawConstraint.allowedSet ⟨1, 2, true, true, false, false⟩
    rw [hrel]
    decide

end Papers.arxiv_2305_15917
