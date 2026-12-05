module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.FunLike.Basic
public import Papers.arxiv_2303_00322.Semiring

import Mathlib.Data.List.Basic

/-!
# Partial Semigroups with Identity and Theorem 1 (`S^P`)

This module formalizes Section 5 (Definitions 8–9, Example 6, Theorem 1) and the Appendix
(Lemma 3 and the proof of Theorem 1) of *Kleene Algebra With Tests for Weighted Programs*
(`arXiv:2303.00322` by Igor Sedlár, `main.tex:434-496, 711-828`).

## Main definitions

- `Papers.arxiv_2303_00322.PartialSemigroupWithId`: partial semigroups with identity
  `P = (G, D, ⋄, I)` (Definition 8, `main.tex:434-444`).
- `Papers.arxiv_2303_00322.cartPartialSemigroup`, `GuardedString`, `guardedPartialSemigroup`,
  `strPartialSemigroup`: the three motivating partial semigroups `Cart_X`, `Gu_{A,T}`, and
  `Str_Δ` from Example 6 (`exam:partial`, `main.tex:447-453`).
- `Papers.arxiv_2303_00322.PartialSemigroupFun`: the weighted function algebra `S^P`
  (Definition 9, `main.tex:459-492`).

## Main results

- `PartialSemigroupWithId.id_D_self`, `id_mul_self_eq`, `id_mul_id`: Lemma 3 (`lem:psi`,
  `main.tex:711-722`).
- `PartialSemigroupFun.instStarContinuousKAWT` and `PartialSemigroupFun.weightsEquiv`:
  Theorem 1 (`thm:Partial_to_KAWT`, `main.tex:494-496, 740-828`) — for any partial semigroup
  with identity `P` and complete idempotent semiring `S`, `S^P` is a `*`-continuous KAWT whose
  weight subsemiring `W` is isomorphic to `S`.
- `PartialSemigroupFun.compl_unrestricted_not_mem_tests`: shows that dropping the `x ∈ I` guard
  in the complementation formula (`main.tex:485`) leaves the test subalgebra `B` whenever
  `I ≠ Set.univ` and `S` is nontrivial.
-/

public section

namespace Papers.arxiv_2303_00322

universe u v

open scoped Computability

/-! ### Partial semigroups with identity (Definition 8, `main.tex:434-444`) -/

/-- A partial semigroup with identity `P = (G, D, ⋄, I)` (Definition 8, `main.tex:434-444`). -/
structure PartialSemigroupWithId : Type (u + 1) where
  /-- Underlying nonempty carrier set `G`. -/
  Carrier : Type u
  /-- Nonemptiness of `G`. -/
  nonempty : Nonempty Carrier
  /-- Domain binary relation `D ⊆ G × G` of the partial multiplication. -/
  dom : Set (Carrier × Carrier)
  /-- Partial binary multiplication `⋄ : D → G`. -/
  mul : ∀ x y : Carrier, (x, y) ∈ dom → Carrier
  /-- Set `I ⊆ G` of local identities. -/
  I : Set Carrier
  /-- Domain associativity: `D(x, y) ∧ D(x ⋄ y, z) ↔ D(y, z) ∧ D(x, y ⋄ z)`. -/
  assoc_dom_iff : ∀ x y z : Carrier,
    (∃ hxy : (x, y) ∈ dom, (mul x y hxy, z) ∈ dom) ↔
      (∃ hyz : (y, z) ∈ dom, (x, mul y z hyz) ∈ dom)
  /-- Value associativity: `(x ⋄ y) ⋄ z = x ⋄ (y ⋄ z)` whenever defined. -/
  assoc : ∀ (x y z : Carrier) (hxy : (x, y) ∈ dom) (hxyz : (mul x y hxy, z) ∈ dom)
    (hyz : (y, z) ∈ dom) (hxyz' : (x, mul y z hyz) ∈ dom),
    mul (mul x y hxy) z hxyz = mul x (mul y z hyz) hxyz'
  /-- Existence of a composable right identity in `I` for every element. -/
  exists_right_id : ∀ x : Carrier, ∃ y ∈ I, (x, y) ∈ dom
  /-- Existence of a composable left identity in `I` for every element. -/
  exists_left_id : ∀ x : Carrier, ∃ y ∈ I, (y, x) ∈ dom
  /-- Right identity law: `D(x, y) ∧ y ∈ I → x ⋄ y = x`. -/
  mul_right_id : ∀ {x y : Carrier} (h : (x, y) ∈ dom), y ∈ I → mul x y h = x
  /-- Left identity law: `D(y, x) ∧ y ∈ I → y ⋄ x = x`. -/
  mul_left_id : ∀ {x y : Carrier} (h : (y, x) ∈ dom), y ∈ I → mul y x h = x

namespace PartialSemigroupWithId

variable (P : PartialSemigroupWithId.{u})

/-- Domain predicate `D(x, y)` denoting `(x, y) ∈ P.dom` (`main.tex:435`). -/
abbrev D (x y : P.Carrier) : Prop :=
  (x, y) ∈ P.dom

/-- Relational form of the partial product: `P.MulEq x y z` holds iff `D(x, y)` and `x ⋄ y = z`. -/
@[expose] def MulEq (x y z : P.Carrier) : Prop :=
  ∃ h : P.D x y, P.mul x y h = z

theorem mulEq_assoc_iff (x y z w : P.Carrier) :
    (∃ u, P.MulEq x y u ∧ P.MulEq u z w) ↔ (∃ v, P.MulEq y z v ∧ P.MulEq x v w) := by
  constructor
  · rintro ⟨u, ⟨hxy, rfl⟩, ⟨hxyz, rfl⟩⟩
    obtain ⟨hyz, hxyz'⟩ := (P.assoc_dom_iff x y z).mp ⟨hxy, hxyz⟩
    exact ⟨P.mul y z hyz, ⟨hyz, rfl⟩, ⟨hxyz', (P.assoc x y z hxy hxyz hyz hxyz').symm⟩⟩
  · rintro ⟨v, ⟨hyz, rfl⟩, ⟨hxyz', rfl⟩⟩
    obtain ⟨hxy, hxyz⟩ := (P.assoc_dom_iff x y z).mpr ⟨hyz, hxyz'⟩
    exact ⟨P.mul x y hxy, ⟨hxy, rfl⟩, ⟨hxyz, P.assoc x y z hxy hxyz hyz hxyz'⟩⟩

/-- In every partial semigroup with identity, `I` is nonempty (`main.tex:823`). -/
theorem I_nonempty : P.I.Nonempty := by
  obtain ⟨x⟩ := P.nonempty
  obtain ⟨y, hyI, _⟩ := P.exists_right_id x
  exact ⟨y, hyI⟩

/-- Two composable elements of `I` must be equal (used in Lemma 3 and Theorem 1). -/
theorem eq_of_id_D {x y : P.Carrier} (hx : x ∈ P.I) (hy : y ∈ P.I) (h : P.D x y) : x = y := by
  have h1 : P.mul x y h = x := P.mul_right_id h hy
  have h2 : P.mul x y h = y := P.mul_left_id h hx
  exact h1.symm.trans h2

/-- Lemma 3, part 1a (`lem:psi`, `main.tex:714`): if `x ∈ I`, then `D(x, x)`. -/
theorem id_D_self {x : P.Carrier} (hx : x ∈ P.I) : P.D x x := by
  obtain ⟨y, hy, hxy⟩ := P.exists_right_id x
  have heq : x = y := P.eq_of_id_D hx hy hxy
  rwa [← heq] at hxy

/-- Lemma 3, part 1b (`lem:psi`, `main.tex:714`): if `x ∈ I`, then `x ⋄ x = x`. -/
theorem id_mul_self_eq {x : P.Carrier} (hx : x ∈ P.I) :
    P.mul x x (P.id_D_self hx) = x :=
  P.mul_right_id (P.id_D_self hx) hx

/-- Lemma 3, part 1 combined (`lem:psi`, `main.tex:714`): if `x ∈ I`, then `D(x, x)` and
`x = x ⋄ x`. -/
theorem id_mul_self {x : P.Carrier} (hx : x ∈ P.I) : P.MulEq x x x :=
  ⟨P.id_D_self hx, P.id_mul_self_eq hx⟩

/-- Lemma 3, part 2 (`lem:psi`, `main.tex:715`): if `x, y ∈ I` and `D(x, y)`, then `x ⋄ y ∈ I`. -/
theorem id_mul_id {x y : P.Carrier} (hx : x ∈ P.I) (hy : y ∈ P.I) (h : P.D x y) :
    P.mul x y h ∈ P.I := by
  rwa [P.mul_right_id h hy]

end PartialSemigroupWithId

/-! ### Example 6: `Cart_X`, `Gu_{A,T}`, and `Str_Δ` (`exam:partial`, `main.tex:447-453`) -/

/-- Example 6(1) (`main.tex:448`): the Cartesian partial semigroup with identity
`Cart_X = (X × X, D, ⋄, id_X)` on a nonempty set `X`. -/
@[expose] def cartPartialSemigroup (X : Type u) [hX : Nonempty X] :
    PartialSemigroupWithId.{u} where
  Carrier := X × X
  nonempty := ⟨(Classical.arbitrary X, Classical.arbitrary X)⟩
  dom := {pq : (X × X) × (X × X) | pq.1.2 = pq.2.1}
  mul p q _ := (p.1, q.2)
  I := {p : X × X | p.1 = p.2}
  assoc_dom_iff x y z := by
    constructor
    · rintro ⟨hxy, hxyz⟩; exact ⟨hxyz, hxy⟩
    · rintro ⟨hyz, hxyz'⟩; exact ⟨hxyz', hyz⟩
  assoc _ _ _ _ _ _ _ := rfl
  exists_right_id x := ⟨(x.2, x.2), rfl, rfl⟩
  exists_left_id x := ⟨(x.1, x.1), rfl, rfl⟩
  mul_right_id {x y} h hy := by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    simp only [Set.mem_ofPred_eq] at h hy
    simp [h, hy]
  mul_left_id {x y} h hy := by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    simp only [Set.mem_ofPred_eq] at h hy
    simp [h, hy]

/-- An atom over Boolean variables `A` is a truth assignment `A → Bool`
(Example 4(3), `main.tex:324`). -/
abbrev Atom (A : Type u) : Type u := A → Bool

/-- A guarded string `A₀ p₁ A₁ ... p_k A_k` over Boolean variables `A` and program variables `T`
(Example 4(3), `main.tex:324-328`). -/
@[ext]
structure GuardedString (A : Type u) (T : Type v) : Type (max u v) where
  /-- Initial atom `A₀`. -/
  head : Atom A
  /-- Remaining `(pᵢ, Aᵢ)` steps (`[]` for a bare atom `A₀ ∈ 1_A`). -/
  tail : List (T × Atom A)

namespace GuardedString

variable {A : Type u} {T : Type v}

/-- The final atom `A_k` of a guarded string `A₀ p₁ A₁ ... p_k A_k`. -/
def last (s : GuardedString A T) : Atom A :=
  match s.tail.getLast? with
  | some (_, a) => a
  | none => s.head

/-- Embed an atom `a : Atom A` as a length-0 guarded string in `1_A`. -/
def ofAtom (a : Atom A) : GuardedString A T := ⟨a, []⟩

/-- Predicate characterizing atoms (`1_A`), i.e., guarded strings with empty tail. -/
def IsAtom (s : GuardedString A T) : Prop := s.tail = []

/-- Single-step guarded string `a p b` (`main.tex:543`). -/
def singleStep (a : Atom A) (p : T) (b : Atom A) : GuardedString A T :=
  ⟨a, [(p, b)]⟩

@[simp] theorem ofAtom_head (a : Atom A) : (ofAtom (T := T) a).head = a := by rfl
@[simp] theorem ofAtom_tail (a : Atom A) : (ofAtom (T := T) a).tail = [] := by rfl
@[simp] theorem ofAtom_last (a : Atom A) : (ofAtom (T := T) a).last = a := by rfl
@[simp] theorem singleStep_head (a : Atom A) (p : T) (b : Atom A) :
    (singleStep a p b).head = a := by rfl
@[simp] theorem singleStep_tail (a : Atom A) (p : T) (b : Atom A) :
    (singleStep a p b).tail = [(p, b)] := by rfl
@[simp] theorem singleStep_last (a : Atom A) (p : T) (b : Atom A) :
    (singleStep a p b).last = b := by rfl

theorem ofAtom_injective : Function.Injective (ofAtom (A := A) (T := T)) := by
  intro a b h
  exact congrArg GuardedString.head h

theorem isAtom_iff (s : GuardedString A T) : s.IsAtom ↔ ∃ a : Atom A, s = ofAtom a := by
  constructor
  · intro h
    exact ⟨s.head, GuardedString.ext rfl h⟩
  · rintro ⟨a, rfl⟩
    rfl

theorem last_of_isAtom {s : GuardedString A T} (hs : s.IsAtom) : s.last = s.head := by
  rw [isAtom_iff] at hs
  rcases hs with ⟨a, rfl⟩
  rfl

/-- Coalesced product `s ⋄ t = ⟨s.head, s.tail ++ t.tail⟩` when `s.last = t.head`
(`main.tex:329-335`). -/
def coalescedMul (s t : GuardedString A T) : GuardedString A T :=
  ⟨s.head, s.tail ++ t.tail⟩

@[simp]
theorem coalescedMul_head (s t : GuardedString A T) :
    (coalescedMul s t).head = s.head := by rfl

@[simp]
theorem coalescedMul_tail (s t : GuardedString A T) :
    (coalescedMul s t).tail = s.tail ++ t.tail := by rfl

theorem coalescedMul_last {s t : GuardedString A T} (h : s.last = t.head) :
    (coalescedMul s t).last = t.last := by
  unfold last coalescedMul
  cases ht : t.tail with
  | nil =>
    simp only [List.append_nil, List.getLast?_nil]
    simpa only [last] using h
  | cons hd tl =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil hd tl)]
    cases hlast : (hd :: tl).getLast? with
    | none => simp at hlast
    | some p => rfl

theorem coalescedMul_assoc (s t u : GuardedString A T) :
    coalescedMul (coalescedMul s t) u = coalescedMul s (coalescedMul t u) :=
  GuardedString.ext rfl (List.append_assoc _ _ _)

end GuardedString

/-- Example 6(2) (`main.tex:450`): the guarded string partial semigroup with identity
`Gu_{A,T} = (GS_{A,T}, D, ⋄, 1_A)`. -/
@[expose] def guardedPartialSemigroup (A : Type u) (T : Type v) :
    PartialSemigroupWithId.{max u v} where
  Carrier := GuardedString A T
  nonempty := ⟨GuardedString.ofAtom (fun _ ↦ false)⟩
  dom := {st : GuardedString A T × GuardedString A T | st.1.last = st.2.head}
  mul s t _ := GuardedString.coalescedMul s t
  I := {s : GuardedString A T | s.IsAtom}
  assoc_dom_iff x y z := by
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxy, hxyz⟩
      rw [GuardedString.coalescedMul_last hxy] at hxyz
      exact ⟨hxyz, hxy⟩
    · rintro ⟨hyz, hxyz'⟩
      have hxy : x.last = y.head := hxyz'
      refine ⟨hxy, ?_⟩
      rw [GuardedString.coalescedMul_last hxy]
      exact hyz
  assoc x y z _ _ _ _ := GuardedString.coalescedMul_assoc x y z
  exists_right_id s :=
    ⟨GuardedString.ofAtom s.last, by exact (GuardedString.isAtom_iff _).mpr ⟨_, rfl⟩,
      (GuardedString.ofAtom_head _).symm⟩
  exists_left_id s :=
    ⟨GuardedString.ofAtom s.head, by exact (GuardedString.isAtom_iff _).mpr ⟨_, rfl⟩,
      GuardedString.ofAtom_last _⟩
  mul_right_id {x y} _ hy := by
    obtain ⟨a, rfl⟩ := (GuardedString.isAtom_iff y).mp hy
    exact GuardedString.ext rfl (List.append_nil _)
  mul_left_id {x y} h hy := by
    obtain ⟨a, rfl⟩ := (GuardedString.isAtom_iff y).mp hy
    exact GuardedString.ext h (List.nil_append _)

/-- Example 6(3) (`main.tex:452`): the string monoid `Str_Δ = (Δ*, univ, ++, {ε})`
as a partial semigroup with identity. -/
@[expose] def strPartialSemigroup (Δ : Type u) : PartialSemigroupWithId.{u} where
  Carrier := List Δ
  nonempty := ⟨[]⟩
  dom := Set.univ
  mul s t _ := s ++ t
  I := {[]}
  assoc_dom_iff _ _ _ := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  assoc x y z _ _ _ _ := List.append_assoc x y z
  exists_right_id _ := ⟨[], rfl, trivial⟩
  exists_left_id _ := ⟨[], rfl, trivial⟩
  mul_right_id {x y} _ hy := by
    have hnil : y = [] := hy
    subst hnil
    exact List.append_nil x
  mul_left_id {x y} _ hy := by
    have hnil : y = [] := hy
    subst hnil
    rfl

/-! ### Definition 9 and Theorem 1: `S^P` is a `*`-continuous KAWT (`main.tex:459-496, 740-828`) -/

/-- The algebra `S^P` of functions `P.Carrier → S` from a partial semigroup with identity `P`
to a complete idempotent semiring `S` (Definition 9, `main.tex:459-492`). -/
structure PartialSemigroupFun (P : PartialSemigroupWithId.{u}) (S : Type v) : Type (max u v) where
  /-- Underlying function `G → S`. -/
  toFun : P.Carrier → S

namespace PartialSemigroupFun

variable {P : PartialSemigroupWithId.{u}} {S : Type v}

instance : FunLike (PartialSemigroupFun P S) P.Carrier S where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : PartialSemigroupFun P S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem mk_apply (f : P.Carrier → S) (x : P.Carrier) :
    (⟨f⟩ : PartialSemigroupFun P S) x = f x := by rfl

section CompleteIdem

variable [CompleteIdemSemiring S]

noncomputable instance : CompleteLattice (PartialSemigroupFun P S) where
  le f g := ∀ x, f x ≤ g x
  lt f g := (∀ x, f x ≤ g x) ∧ ¬ (∀ x, g x ≤ f x)
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := le_trans (hfg x) (hgh x)
  le_antisymm _ _ hfg hgf := by ext x; exact le_antisymm (hfg x) (hgf x)
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup f g := ⟨fun x ↦ f x ⊔ g x⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hfh hgh x := sup_le (hfh x) (hgh x)
  inf f g := ⟨fun x ↦ f x ⊓ g x⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hfg hfh x := le_inf (hfg x) (hfh x)
  sSup s := ⟨fun x ↦ ⨆ f ∈ s, f x⟩
  sInf s := ⟨fun x ↦ ⨅ f ∈ s, f x⟩
  isLUB_sSup s :=
    ⟨fun f hf x ↦ le_iSup₂_of_le f hf le_rfl,
     fun g hg x ↦ iSup₂_le fun f hf ↦ hg hf x⟩
  isGLB_sInf s :=
    ⟨fun f hf x ↦ iInf₂_le_of_le f hf le_rfl,
     fun g hg x ↦ le_iInf₂ fun f hf ↦ hg hf x⟩
  bot := ⟨fun _ ↦ ⊥⟩
  top := ⟨fun _ ↦ ⊤⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Zero (PartialSemigroupFun P S) := ⟨⟨fun _ ↦ 0⟩⟩

noncomputable instance : One (PartialSemigroupFun P S) :=
  ⟨⟨fun x ↦ @ite _ (x ∈ P.I) (Classical.propDecidable _) 1 0⟩⟩

instance : Add (PartialSemigroupFun P S) := ⟨fun f g ↦ ⟨fun x ↦ f x + g x⟩⟩

noncomputable instance : Mul (PartialSemigroupFun P S) :=
  ⟨fun f g ↦ ⟨fun x ↦ ⨆ (y : P.Carrier) (z : P.Carrier) (_ : P.MulEq y z x), f y * g z⟩⟩

private theorem mul_assoc_aux (f g h : PartialSemigroupFun P S) :
    f * g * h = f * (g * h) := by
  ext x
  apply le_antisymm
  · refine iSup_le fun u ↦ iSup_le fun w ↦ iSup_le fun huw ↦ ?_
    change (⨆ y, ⨆ z, ⨆ (_ : P.MulEq y z u), f y * g z) * h w ≤ _
    rw [CompleteIdemSemiring.iSup_mul]
    refine iSup_le fun y ↦ ?_
    rw [CompleteIdemSemiring.iSup_mul]
    refine iSup_le fun z ↦ ?_
    rw [CompleteIdemSemiring.iSup_mul]
    refine iSup_le fun hyz ↦ ?_
    obtain ⟨v, hzw, hyv⟩ := (P.mulEq_assoc_iff y z w x).mp ⟨u, hyz, huw⟩
    rw [mul_assoc]
    change f y * (g z * h w) ≤ ⨆ y', ⨆ v', ⨆ (_ : P.MulEq y' v' x), f y' * (g * h) v'
    refine le_iSup_of_le y (le_iSup_of_le v (le_iSup_of_le hyv ?_))
    change f y * (g z * h w) ≤ f y * (⨆ z', ⨆ w', ⨆ (_ : P.MulEq z' w' v), g z' * h w')
    rw [CompleteIdemSemiring.mul_iSup]
    refine le_iSup_of_le z ?_
    rw [CompleteIdemSemiring.mul_iSup]
    refine le_iSup_of_le w ?_
    rw [CompleteIdemSemiring.mul_iSup]
    exact le_iSup_of_le hzw le_rfl
  · refine iSup_le fun y ↦ iSup_le fun v ↦ iSup_le fun hyv ↦ ?_
    change f y * (⨆ z, ⨆ w, ⨆ (_ : P.MulEq z w v), g z * h w) ≤ _
    rw [CompleteIdemSemiring.mul_iSup]
    refine iSup_le fun z ↦ ?_
    rw [CompleteIdemSemiring.mul_iSup]
    refine iSup_le fun w ↦ ?_
    rw [CompleteIdemSemiring.mul_iSup]
    refine iSup_le fun hzw ↦ ?_
    obtain ⟨u, hyz, huw⟩ := (P.mulEq_assoc_iff y z w x).mpr ⟨v, hzw, hyv⟩
    rw [← mul_assoc]
    change f y * g z * h w ≤ ⨆ u', ⨆ w', ⨆ (_ : P.MulEq u' w' x), (f * g) u' * h w'
    refine le_iSup_of_le u (le_iSup_of_le w (le_iSup_of_le huw ?_))
    change f y * g z * h w ≤ (⨆ y', ⨆ z', ⨆ (_ : P.MulEq y' z' u), f y' * g z') * h w
    rw [CompleteIdemSemiring.iSup_mul]
    refine le_iSup_of_le y ?_
    rw [CompleteIdemSemiring.iSup_mul]
    refine le_iSup_of_le z ?_
    rw [CompleteIdemSemiring.iSup_mul]
    exact le_iSup_of_le hyz le_rfl

private theorem one_mul_aux (f : PartialSemigroupFun P S) : 1 * f = f := by
  classical
  ext x
  apply le_antisymm
  · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun ⟨hyz, hmul⟩ ↦ ?_
    change (if y ∈ P.I then (1 : S) else 0) * f z ≤ f x
    by_cases hy : y ∈ P.I
    · simp only [hy, ↓reduceIte, one_mul]
      have hzx : z = x := (P.mul_left_id hyz hy).symm.trans hmul
      rw [hzx]
    · simp only [hy, ↓reduceIte, zero_mul]
      rw [← idemSemiring_bot_eq_zero]
      exact bot_le
  · obtain ⟨y, hyI, hyx⟩ := P.exists_left_id x
    change f x ≤ ⨆ y', ⨆ z', ⨆ (_ : P.MulEq y' z' x), (1 : PartialSemigroupFun P S) y' * f z'
    refine le_iSup_of_le y (le_iSup_of_le x (le_iSup_of_le ⟨hyx, P.mul_left_id hyx hyI⟩ ?_))
    change f x ≤ (if y ∈ P.I then (1 : S) else 0) * f x
    simp [hyI]

private theorem mul_one_aux (f : PartialSemigroupFun P S) : f * 1 = f := by
  classical
  ext x
  apply le_antisymm
  · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun ⟨hyz, hmul⟩ ↦ ?_
    change f y * (if z ∈ P.I then (1 : S) else 0) ≤ f x
    by_cases hz : z ∈ P.I
    · simp only [hz, ↓reduceIte, mul_one]
      have hyx : y = x := (P.mul_right_id hyz hz).symm.trans hmul
      rw [hyx]
    · simp only [hz, ↓reduceIte, mul_zero]
      rw [← idemSemiring_bot_eq_zero]
      exact bot_le
  · obtain ⟨z, hzI, hxz⟩ := P.exists_right_id x
    change f x ≤ ⨆ y', ⨆ z', ⨆ (_ : P.MulEq y' z' x), f y' * (1 : PartialSemigroupFun P S) z'
    refine le_iSup_of_le x (le_iSup_of_le z (le_iSup_of_le ⟨hxz, P.mul_right_id hxz hzI⟩ ?_))
    change f x ≤ f x * (if z ∈ P.I then (1 : S) else 0)
    simp [hzI]

noncomputable instance : Semiring (PartialSemigroupFun P S) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  add_comm a b := by ext x; exact add_comm _ _
  nsmul := nsmulRec
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact mul_one_aux a
  left_distrib a b c := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
      change a y * (b z + c z) ≤ _
      rw [left_distrib]
      exact add_le_add
        (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl)))
        (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl)))
    · refine add_le ?_ ?_
      · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_right le_self_add (a y)
      · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_right le_add_self (a y)
  right_distrib a b c := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
      change (a y + b y) * c z ≤ _
      rw [right_distrib]
      exact add_le_add
        (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl)))
        (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl)))
    · refine add_le ?_ ?_
      · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_left le_self_add (c z)
      · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_left le_add_self (c z)
  zero_mul a := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun _ ↦ ?_
      change (0 : S) * a z ≤ 0
      rw [zero_mul]
    · change (0 : S) ≤ _; rw [← idemSemiring_bot_eq_zero]; exact bot_le
  mul_zero a := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun _ ↦ ?_
      change a y * (0 : S) ≤ 0
      rw [mul_zero]
    · change (0 : S) ≤ _; rw [← idemSemiring_bot_eq_zero]; exact bot_le

noncomputable instance : CompleteIdemSemiring (PartialSemigroupFun P S) where
  add_eq_sup a b := by ext x; exact add_eq_sup (a x) (b x)
  mul_sSup_distrib f s := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
      change f y * (⨆ g ∈ s, g z) ≤ (⨆ g ∈ s, f * g) x
      rw [CompleteIdemSemiring.mul_iSup]
      refine iSup_le fun g ↦ ?_
      rw [CompleteIdemSemiring.mul_iSup]
      refine iSup_le fun hg ↦ ?_
      have hle' : f * g ≤ ⨆ g' ∈ s, f * g' := le_iSup₂_of_le g hg le_rfl
      have hterm : f y * g z ≤ (f * g) x :=
        le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl))
      exact hterm.trans (hle' x)
    · have hle : (⨆ g ∈ s, f * g) ≤ f * sSup s := by
        refine iSup₂_le fun g hg x' ↦ ?_
        refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_right (le_sSup hg z) (f y)
      exact hle x
  sSup_mul_distrib s g := by
    ext x
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
      change (⨆ f ∈ s, f y) * g z ≤ (⨆ f ∈ s, f * g) x
      rw [CompleteIdemSemiring.iSup_mul]
      refine iSup_le fun f ↦ ?_
      rw [CompleteIdemSemiring.iSup_mul]
      refine iSup_le fun hf ↦ ?_
      have hle' : f * g ≤ ⨆ f' ∈ s, f' * g := le_iSup₂_of_le f hf le_rfl
      have hterm : f y * g z ≤ (f * g) x :=
        le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl))
      exact hterm.trans (hle' x)
    · have hle : (⨆ f ∈ s, f * g) ≤ sSup s * g := by
        refine iSup₂_le fun f hf x' ↦ ?_
        refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
        refine le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz ?_))
        exact mul_le_mul_left (le_sSup hf y) (g z)
      exact hle x

noncomputable instance : KStar (PartialSemigroupFun P S) :=
  ⟨CompleteIdemSemiring.kstar⟩

noncomputable instance : StarContinuousKleeneAlgebra (PartialSemigroupFun P S) :=
  starContinuousKleeneAlgebraOfComplete (PartialSemigroupFun P S) (fun _ ↦ rfl)

@[simp] theorem zero_apply (x : P.Carrier) : (0 : PartialSemigroupFun P S) x = 0 := by rfl

theorem one_apply (x : P.Carrier) :
    (1 : PartialSemigroupFun P S) x = @ite _ (x ∈ P.I) (Classical.propDecidable _) 1 0 := by rfl

theorem one_apply_of_mem {x : P.Carrier} (hx : x ∈ P.I) :
    (1 : PartialSemigroupFun P S) x = 1 := by
  classical
  rw [one_apply]
  simp [hx]

theorem one_apply_of_notMem {x : P.Carrier} (hx : x ∉ P.I) :
    (1 : PartialSemigroupFun P S) x = 0 := by
  classical
  rw [one_apply]
  simp [hx]

@[simp] theorem add_apply (f g : PartialSemigroupFun P S) (x : P.Carrier) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem sup_apply (f g : PartialSemigroupFun P S) (x : P.Carrier) :
    (f ⊔ g) x = f x ⊔ g x := by rfl

theorem bot_apply (x : P.Carrier) : (⊥ : PartialSemigroupFun P S) x = ⊥ := by rfl

theorem mul_apply (f g : PartialSemigroupFun P S) (x : P.Carrier) :
    (f * g) x = ⨆ (y : P.Carrier) (z : P.Carrier) (_ : P.MulEq y z x), f y * g z := by rfl

@[simp]
theorem sSup_apply (s : Set (PartialSemigroupFun P S)) (x : P.Carrier) :
    (sSup s) x = ⨆ f ∈ s, f x := by rfl

@[simp]
theorem iSup_apply {ι : Sort*} (f : ι → PartialSemigroupFun P S) (x : P.Carrier) :
    (⨆ i, f i) x = ⨆ i, f i x := by
  change (sSup (Set.range f)) x = ⨆ i, f i x
  rw [sSup_apply, iSup_range]

theorem kstar_apply (f : PartialSemigroupFun P S) (x : P.Carrier) :
    f∗ x = ⨆ n : ℕ, (f ^ n) x := by
  change (⨆ n : ℕ, f ^ n) x = ⨆ n : ℕ, (f ^ n) x
  exact iSup_apply (fun n : ℕ ↦ f ^ n) x

theorem le_iff {f g : PartialSemigroupFun P S} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- Pointwise multiplication on functions supported on `P.I`:
for functions vanishing outside `P.I`, `(f * g) x = f x * g x` on `P.I` and `0` outside `P.I`
(matching `eq:constant`, `main.tex:801-822`). -/
theorem mul_apply_of_support_I {f g : PartialSemigroupFun P S}
    (hf : ∀ x, x ∉ P.I → f x = 0) (hg : ∀ x, x ∉ P.I → g x = 0) (x : P.Carrier) :
    (f * g) x = @ite _ (x ∈ P.I) (Classical.propDecidable _) (f x * g x) 0 := by
  classical
  split_ifs with hx
  · apply le_antisymm
    · rw [mul_apply]
      refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun ⟨hyz, hmul⟩ ↦ ?_
      by_cases hy : y ∈ P.I
      · by_cases hz : z ∈ P.I
        · have hyx : y = x := (P.mul_right_id hyz hz).symm.trans hmul
          have hzx : z = x := (P.mul_left_id hyz hy).symm.trans hmul
          rw [hyx, hzx]
        · rw [hg z hz, mul_zero, ← idemSemiring_bot_eq_zero]; exact bot_le
      · rw [hf y hy, zero_mul, ← idemSemiring_bot_eq_zero]; exact bot_le
    · rw [mul_apply]
      exact le_iSup_of_le x (le_iSup_of_le x (le_iSup_of_le (P.id_mul_self hx) le_rfl))
  · apply le_antisymm
    · rw [mul_apply]
      refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun ⟨hyz, hmul⟩ ↦ ?_
      by_cases hy : y ∈ P.I
      · by_cases hz : z ∈ P.I
        · exfalso
          exact hx (hmul ▸ P.id_mul_id hy hz hyz)
        · rw [hg z hz, mul_zero]
      · rw [hf y hy, zero_mul]
    · rw [← idemSemiring_bot_eq_zero]; exact bot_le

end CompleteIdem

/-- The test subalgebra `B` of `S^P` (Definition 9, `main.tex:474, 485, 798`):
functions taking values in `{0, 1}` that vanish outside `P.I`, equipped with complementation on
`P.I`. -/
noncomputable def testsSubalgebra (P : PartialSemigroupWithId.{u}) (S : Type v)
    [CompleteIdemSemiring S] : TestSubalgebra (PartialSemigroupFun P S) where
  carrier := {f | (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, x ∉ P.I → f x = 0)}
  zero_mem' := ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩
  one_mem' := by
    classical
    refine ⟨fun x ↦ ?_, fun x hx ↦ one_apply_of_notMem hx⟩
    by_cases hx : x ∈ P.I
    · exact Or.inr (one_apply_of_mem hx)
    · exact Or.inl (one_apply_of_notMem hx)
  add_mem' {f g} hf hg := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hf.1 x with hfx | hfx <;> rcases hg.1 x with hgx | hgx
      · exact Or.inl (by simp [hfx, hgx])
      · exact Or.inr (by simp [hfx, hgx])
      · exact Or.inr (by simp [hfx, hgx])
      · exact Or.inr (by simp [hfx, hgx])
    · simp [hf.2 x hx, hg.2 x hx]
  mul_mem' {f g} hf hg := by
    classical
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mul_apply_of_support_I hf.2 hg.2 x]
      split_ifs
      · rcases hf.1 x with hfx | hfx <;> rcases hg.1 x with hgx | hgx
        · exact Or.inl (by simp [hfx, hgx])
        · exact Or.inl (by simp [hfx, hgx])
        · exact Or.inl (by simp [hfx, hgx])
        · exact Or.inr (by simp [hfx, hgx])
      · exact Or.inl rfl
    · rw [mul_apply_of_support_I hf.2 hg.2 x]
      simp [hx]
  compl f :=
    ⟨⟨fun x ↦ @ite _ (x ∈ P.I ∧ f.1 x ≠ 1) (Classical.propDecidable _) 1 0⟩, by
      classical
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases h : x ∈ P.I ∧ f.1 x ≠ 1
        · exact Or.inr (by simp [h])
        · exact Or.inl (by simp [h])
      · simp [hx]⟩
  le_one' {f} hf x := by
    classical
    by_cases hx : x ∈ P.I
    · rw [one_apply_of_mem hx]
      rcases hf.1 x with hfx | hfx
      · rw [hfx, ← idemSemiring_bot_eq_zero]; exact bot_le
      · rw [hfx]
    · rw [hf.2 x hx, one_apply_of_notMem hx]
  mul_comm' {f g} hf hg := by
    classical
    ext x
    rw [mul_apply_of_support_I hf.2 hg.2 x, mul_apply_of_support_I hg.2 hf.2 x]
    split_ifs
    · rcases hf.1 x with hfx | hfx <;> rcases hg.1 x with hgx | hgx <;> simp [hfx, hgx]
    · rfl
  mul_compl' f := by
    classical
    ext x
    have hc : ∀ y, y ∉ P.I →
        (⟨fun x ↦ @ite _ (x ∈ P.I ∧ f.1 x ≠ 1) (Classical.propDecidable _) 1 0⟩ :
          PartialSemigroupFun P S) y = 0 := fun y hy ↦ by simp [hy]
    rw [mul_apply_of_support_I f.2.2 hc x, zero_apply]
    split_ifs with hx
    · rcases f.2.1 x with hfx | hfx
      · rw [hfx, zero_mul]
      · rw [hfx, one_mul, mk_apply]
        simp [hfx]
    · rfl
  add_compl' f := by
    classical
    ext x
    rw [add_apply]
    by_cases hx : x ∈ P.I
    · rw [one_apply_of_mem hx]
      rcases f.2.1 x with hfx | hfx
      · rw [hfx, zero_add]
        dsimp only
        rw [mk_apply]
        by_cases h01 : (0 : S) = 1
        · simp [hfx, h01]
        · simp [hfx, hx, h01]
      · rw [hfx]
        dsimp only
        rw [mk_apply]
        simp [hfx]
    · rw [one_apply_of_notMem hx, f.2.2 x hx]
      dsimp only
      rw [mk_apply]
      simp [hx]

/-- The weight subsemiring `W` of `S^P` (Definition 9, `main.tex:477`):
functions vanishing outside `P.I` and constant on `P.I`. -/
noncomputable def weightsSubsemiring (P : PartialSemigroupWithId.{u}) (S : Type v)
    [CompleteIdemSemiring S] : Subsemiring (PartialSemigroupFun P S) where
  carrier := {f | (∀ x, x ∉ P.I → f x = 0) ∧ (∀ y ∈ P.I, ∀ z ∈ P.I, f y = f z)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  one_mem' := ⟨fun _ hx ↦ one_apply_of_notMem hx,
    fun y hy z hz ↦ by rw [one_apply_of_mem hy, one_apply_of_mem hz]⟩
  add_mem' {f g} hf hg :=
    ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx],
     fun y hy z hz ↦ by simp [hf.2 y hy z hz, hg.2 y hy z hz]⟩
  mul_mem' {f g} hf hg := by
    classical
    refine ⟨fun x hx ↦ ?_, fun y hy z hz ↦ ?_⟩
    · rw [mul_apply_of_support_I hf.1 hg.1 x]; simp [hx]
    · rw [mul_apply_of_support_I hf.1 hg.1 y, mul_apply_of_support_I hf.1 hg.1 z]
      simp [hy, hz, hf.2 y hy z hz, hg.2 y hy z hz]

section CompleteIdemKAWT

variable [CompleteIdemSemiring S]

noncomputable instance : StarContinuousKAT (PartialSemigroupFun P S) where
  tests := testsSubalgebra P S

/-- **Theorem 1, part 1** (`thm:Partial_to_KAWT`, `main.tex:494-496, 740-828`):
for every partial semigroup with identity `P` and complete idempotent semiring `S`,
`S^P` is a `*`-continuous Kleene algebra with weights and tests. -/
noncomputable instance instStarContinuousKAWT : StarContinuousKAWT (PartialSemigroupFun P S) where
  weights := weightsSubsemiring P S

/-- Characterization of membership in the test subalgebra `B` of `S^P`. -/
theorem mem_tests_iff (f : PartialSemigroupFun P S) :
    f ∈ KleeneAlgebraWithTests.tests ↔
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, x ∉ P.I → f x = 0) :=
  by rfl

/-- Characterization of complementation in the test subalgebra `B` of `S^P`. -/
theorem compl_apply (f : KleeneAlgebraWithTests.tests (K := PartialSemigroupFun P S))
    (x : P.Carrier) :
    (KleeneAlgebraWithTests.tests.compl f : PartialSemigroupFun P S) x =
      @ite _ (x ∈ P.I ∧ f.1 x ≠ 1) (Classical.propDecidable _) 1 0 :=
  by rfl

/-- Equivalent characterization of `tests` matching Definition 9 (`main.tex:474`) verbatim
whenever `S` is nontrivial. -/
theorem mem_tests_iff_literal [Nontrivial S] (f : PartialSemigroupFun P S) :
    f ∈ KleeneAlgebraWithTests.tests ↔
      (∀ x, f x = 0 ∨ f x = 1) ∧ (∀ x, f x = 1 → x ∈ P.I) := by
  rw [mem_tests_iff]
  constructor
  · intro hf
    refine ⟨hf.1, fun x hx1 ↦ ?_⟩
    by_contra hxI
    exact one_ne_zero (hx1.symm.trans (hf.2 x hxI))
  · rintro ⟨h01, h1I⟩
    refine ⟨h01, fun x hxI ↦ ?_⟩
    rcases h01 x with h0 | h1
    · exact h0
    · exact absurd (h1I x h1) hxI

/-- Characterization of membership in the weight subsemiring `W` of `S^P`. -/
theorem mem_weights_iff (f : PartialSemigroupFun P S) :
    f ∈ KAWT.weights ↔
      (∀ x, x ∉ P.I → f x = 0) ∧ (∀ y ∈ P.I, ∀ z ∈ P.I, f y = f z) :=
  by rfl

/-- Embed a scalar `s : S` as the constant-on-`I` weight function in `S^P`. -/
noncomputable def ofWeight (s : S) : PartialSemigroupFun P S :=
  ⟨fun x ↦ @ite _ (x ∈ P.I) (Classical.propDecidable _) s 0⟩

theorem ofWeight_apply_of_mem (s : S) {x : P.Carrier} (hx : x ∈ P.I) :
    ofWeight (P := P) s x = s := by
  classical
  change (if x ∈ P.I then s else 0) = s
  simp [hx]

theorem ofWeight_apply_of_notMem (s : S) {x : P.Carrier} (hx : x ∉ P.I) :
    ofWeight (P := P) s x = 0 := by
  classical
  change (if x ∈ P.I then s else 0) = 0
  simp [hx]

theorem ofWeight_mem_weights (s : S) :
    ofWeight (P := P) s ∈ KAWT.weights (K := PartialSemigroupFun P S) :=
  (mem_weights_iff _).mpr
    ⟨fun _ hx ↦ ofWeight_apply_of_notMem s hx,
     fun _ hy _ hz ↦ by rw [ofWeight_apply_of_mem s hy, ofWeight_apply_of_mem s hz]⟩

end CompleteIdemKAWT

/-- **Theorem 1, part 2** (`thm:Partial_to_KAWT`, `main.tex:495, 823-828`):
the weight subsemiring `(W, ·, +, 1, 0)` of `S^P` is isomorphic to `S`. -/
noncomputable def weightsEquiv (P : PartialSemigroupWithId.{u}) (S : Type v)
    [CompleteIdemSemiring S] :
    KAWT.weights (K := PartialSemigroupFun P S) ≃+* S :=
  let i₀ : P.Carrier := P.I_nonempty.choose
  have hi₀ : i₀ ∈ P.I := P.I_nonempty.choose_spec
  { toFun := fun f ↦ f.1 i₀
    invFun := fun s ↦ ⟨ofWeight s, ofWeight_mem_weights s⟩
    left_inv := fun f ↦ by
      apply Subtype.ext
      ext x
      change ofWeight (f.1 i₀) x = f.1 x
      have hf := (mem_weights_iff f.1).mp f.2
      by_cases hx : x ∈ P.I
      · rw [ofWeight_apply_of_mem _ hx]
        exact hf.2 i₀ hi₀ x hx
      · rw [ofWeight_apply_of_notMem _ hx, hf.1 x hx]
    right_inv := fun s ↦ ofWeight_apply_of_mem s hi₀
    map_mul' := fun f g ↦ by
      classical
      have hf := (mem_weights_iff f.1).mp f.2
      have hg := (mem_weights_iff g.1).mp g.2
      change (f.1 * g.1) i₀ = f.1 i₀ * g.1 i₀
      rw [mul_apply_of_support_I hf.1 hg.1 i₀]
      simp [hi₀]
    map_add' := fun _ _ ↦ rfl }

/-- Formalization note witness (`main.tex:485`): without restricting complementation to `x ∈ P.I`,
the literal condition `(bar λ)(x) = 1 ↔ λ(x) ≠ 1` maps `0 ∈ B` outside `B` whenever `P.I ≠ univ`
and `S` is nontrivial. -/
theorem compl_unrestricted_not_mem_tests [CompleteIdemSemiring S] [Nontrivial S]
    {x₀ : P.Carrier} (hx₀ : x₀ ∉ P.I) :
    (⟨fun x ↦ @ite _ ((0 : PartialSemigroupFun P S) x ≠ 1) (Classical.propDecidable _) 1 0⟩ :
      PartialSemigroupFun P S) ∉ KleeneAlgebraWithTests.tests := by
  classical
  intro hmem
  have hzero := ((mem_tests_iff _).mp hmem).2 x₀ hx₀
  simp at hzero

end PartialSemigroupFun

end Papers.arxiv_2303_00322
