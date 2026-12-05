module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Data.Set.Prod

/-!
# Foundations of Weakening Relation Algebras

Core algebraic structures, concrete weakening relation algebras on partially ordered sets,
representations, and the first-order algebraic signature for bounded cyclic involutive unital
distributive lattice-ordered magmas.

## Main declarations

- `CyclicInvolutiveUnitalDLatticeMagma`: bounded cyclic involutive unital distributive
  lattice-ordered magma $(A, \cdot, +, \bot, \top, ;, 1, {\sim})$ with derived constant
  $0 = {\sim} 1$, order-reversing involution, De Morgan laws, and bilinearity of composition.
- `IsWeakeningRelation`, `WeakeningRel`: weakening relations $R \subseteq X^2$ on a poset
  $(X, \le)$ satisfying ${\le} ; R ; {\le} = R$, forming the full algebra $\mathbf{wk}(X, \le)$.
- `IsRepresentation`, `IsRepresentable`: injective homomorphisms
  $h : \mathcal{A} \to \mathbf{wk}(X, \le)$ such that $h(\top)$ is an equivalence relation on $X$.
- `wkRALang`, `wkRAVariety`: first-order algebraic language $\{\bot, \top, 1, {\sim}, \cdot, +, ;\}$
  and the equational variety of bounded cyclic involutive unital $d\ell$-magmas.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`):
- Section 1 (`main.tex:64-82`): `IsWeakeningRelation`, `WeakeningRel`,
  `instCyclicInvolutiveUnitalDLatticeMagmaWeakeningRel`.
- Section 2 Definition (`main.tex:110-128`): `CyclicInvolutiveUnitalDLatticeMagma`,
  `CyclicInvolutiveUnitalDLatticeMagma.zero`, `IsRepresentation`, `IsRepresentable`.
-/

public section

universe u v w

namespace Papers.arxiv_2301_02213

/-! ### Bounded Cyclic Involutive Unital Distributive Lattice-Ordered Magmas -/

/-- Typeclass providing the unary cyclic involution operation ${\sim}$ on an algebraic carrier. -/
class HasTilde (A : Type u) where
  /-- The cyclic involution operation ${\sim}$. -/
  tilde : A → A

/-- Scoped prefix notation `~` for the cyclic involution `HasTilde.tilde`. -/
scoped prefix:75 "~" => HasTilde.tilde

/-- Scoped infix notation `;` for relational/magma composition `HMul.hMul`. -/
scoped infixl:70 " ; " => HMul.hMul

/-- A *bounded cyclic involutive unital distributive lattice-ordered magma*
$(A, \cdot, +, \bot, \top, ;, 1, {\sim})$ is a bounded distributive lattice equipped with a
distributive unital multiplication `;` (with unit `1` and annihilator `⊥`) and a De Morgan
involution `~`. -/
class CyclicInvolutiveUnitalDLatticeMagma (A : Type u) extends
    DistribLattice A, BoundedOrder A, Mul A, One A, HasTilde A where
  /-- Left and right distributivity of composition over binary joins. -/
  sup_mul_sup : ∀ s t u v : A,
    (s ⊔ t) * (u ⊔ v) = s * u ⊔ s * v ⊔ t * u ⊔ t * v
  /-- Right annihilation of composition by bottom. -/
  mul_bot : ∀ s : A, s * ⊥ = ⊥
  /-- Left annihilation of composition by bottom. -/
  bot_mul : ∀ s : A, ⊥ * s = ⊥
  /-- Right unit law for composition. -/
  mul_one : ∀ s : A, s * 1 = s
  /-- Left unit law for composition. -/
  one_mul : ∀ s : A, 1 * s = s
  /-- Involutivity of `~`. -/
  tilde_tilde : ∀ s : A, ~(~s) = s
  /-- De Morgan law turning meets into joins under `~`. -/
  tilde_inf : ∀ s t : A, ~(s ⊓ t) = ~s ⊔ ~t

scoped[Papers.arxiv_2301_02213] attribute [simp]
  CyclicInvolutiveUnitalDLatticeMagma.mul_bot
  CyclicInvolutiveUnitalDLatticeMagma.bot_mul
  CyclicInvolutiveUnitalDLatticeMagma.mul_one
  CyclicInvolutiveUnitalDLatticeMagma.one_mul
  CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde
  CyclicInvolutiveUnitalDLatticeMagma.tilde_inf

namespace CyclicInvolutiveUnitalDLatticeMagma

section BasicAPI

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

/-- The dual identity constant $0 = {\sim} 1$. -/
@[expose] def zero : A := ~1

/-- Definitional unfolding of `CyclicInvolutiveUnitalDLatticeMagma.zero`. -/
theorem zero_def : (zero : A) = ~1 := rfl

/-- Right distributivity of composition over binary joins. -/
theorem mul_sup (s u v : A) : s * (u ⊔ v) = s * u ⊔ s * v := by
  have h := sup_mul_sup s s u v
  simpa [sup_idem, sup_assoc] using h

/-- Left distributivity of composition over binary joins. -/
theorem sup_mul (s t u : A) : (s ⊔ t) * u = s * u ⊔ t * u := by
  have h := sup_mul_sup s t u u
  simpa [sup_idem, sup_assoc] using h

/-- Monotonicity of composition in the left argument. -/
theorem mul_le_mul_right {s t : A} (h : s ≤ t) (u : A) : s * u ≤ t * u := by
  have hst : s ⊔ t = t := sup_of_le_right h
  calc
    s * u ≤ s * u ⊔ t * u := le_sup_left
    _ = (s ⊔ t) * u := (sup_mul s t u).symm
    _ = t * u := by rw [hst]

/-- Monotonicity of composition in the right argument. -/
theorem mul_le_mul_left (s : A) {u v : A} (h : u ≤ v) : s * u ≤ s * v := by
  have huv : u ⊔ v = v := sup_of_le_right h
  calc
    s * u ≤ s * u ⊔ s * v := le_sup_left
    _ = s * (u ⊔ v) := (mul_sup s u v).symm
    _ = s * v := by rw [huv]

/-- Two-sided monotonicity of composition. -/
theorem mul_le_mul {s t u v : A} (h₁ : s ≤ t) (h₂ : u ≤ v) : s * u ≤ t * v :=
  (mul_le_mul_right h₁ u).trans (mul_le_mul_left t h₂)

/-- Involution is injective. -/
theorem tilde_injective : Function.Injective (HasTilde.tilde : A → A) :=
  Function.Involutive.injective tilde_tilde

/-- Antitonicity of the involution `~`: `s ≤ t ↔ ~t ≤ ~s`. -/
@[simp]
theorem tilde_le_tilde_iff {s t : A} : ~t ≤ ~s ↔ s ≤ t := by
  constructor
  · intro h
    have h1 : ~(~s ⊔ ~t) = s := by
      have h0 : ~(~s ⊔ ~t) = ~(~s) := congrArg HasTilde.tilde (sup_of_le_left h)
      simpa only [tilde_tilde] using h0
    have h2 : s ⊓ t = ~(~s ⊔ ~t) := by
      have h0 := congrArg HasTilde.tilde (tilde_inf s t)
      simpa only [tilde_tilde] using h0
    exact inf_eq_left.mp (h2.trans h1)
  · intro h
    have h1 : ~(s ⊓ t) = ~s := by rw [inf_of_le_left h]
    rw [tilde_inf] at h1
    exact (sup_le_iff.mp h1.le).2

/-- Order-reversing property of `~`. -/
theorem tilde_anti : Antitone (HasTilde.tilde : A → A) :=
  fun _ _ h ↦ tilde_le_tilde_iff.mpr h

/-- De Morgan law turning joins into meets under `~`. -/
@[simp]
theorem tilde_sup (s t : A) : ~(s ⊔ t) = ~s ⊓ ~t := by
  apply tilde_injective
  rw [tilde_tilde, tilde_inf, tilde_tilde, tilde_tilde]

/-- Involution maps `⊤` to `⊥`. -/
@[simp]
theorem tilde_top : ~(⊤ : A) = ⊥ := by
  apply le_bot_iff.mp
  apply tilde_le_tilde_iff.mp
  rw [tilde_tilde]
  exact le_top

/-- Involution maps `⊥` to `⊤`. -/
@[simp]
theorem tilde_bot : ~(⊥ : A) = ⊤ := by
  rw [← tilde_top, tilde_tilde]

/-- Equivalence `~s ≤ t ↔ ~t ≤ s`. -/
theorem tilde_le_iff_tilde_le {s t : A} : ~s ≤ t ↔ ~t ≤ s := by
  rw [← tilde_le_tilde_iff, tilde_tilde]

/-- Equivalence `s ≤ ~t ↔ t ≤ ~s`. -/
theorem le_tilde_iff_le_tilde {s t : A} : s ≤ ~t ↔ t ≤ ~s := by
  rw [← tilde_le_tilde_iff, tilde_tilde]

/-- `~zero = 1`. -/
@[simp]
theorem tilde_zero : ~(zero : A) = 1 := by
  rw [zero_def, tilde_tilde]

/-- Any subsingleton algebra satisfies `CyclicInvolutiveUnitalDLatticeMagma` trivially. -/
@[instance_reducible]
def ofSubsingleton (A : Type u) [DistribLattice A] [BoundedOrder A] [Mul A] [One A] [HasTilde A]
    [Subsingleton A] : CyclicInvolutiveUnitalDLatticeMagma A where
  sup_mul_sup (a b c d : A) := Subsingleton.elim ((a ⊔ b) * (c ⊔ d)) _
  mul_bot (a : A) := Subsingleton.elim (a * ⊥) _
  bot_mul (a : A) := Subsingleton.elim (⊥ * a) _
  mul_one (a : A) := Subsingleton.elim (a * 1) _
  one_mul (a : A) := Subsingleton.elim (1 * a) _
  tilde_tilde (a : A) := Subsingleton.elim (~ ~a) _
  tilde_inf (a b : A) := Subsingleton.elim (~(a ⊓ b)) _

end BasicAPI

/-! ### Homomorphisms -/

/-- A homomorphism of bounded cyclic involutive unital $d\ell$-magmas. -/
@[ext]
structure Hom (A : Type u) (B : Type v)
    [CyclicInvolutiveUnitalDLatticeMagma A] [CyclicInvolutiveUnitalDLatticeMagma B] where
  /-- Underlying function. -/
  toFun : A → B
  /-- Preserves binary meets. -/
  map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preserves binary joins. -/
  map_sup' : ∀ a b : A, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preserves bottom. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preserves top. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preserves composition. -/
  map_mul' : ∀ a b : A, toFun (a * b) = toFun a * toFun b
  /-- Preserves identity. -/
  map_one' : toFun 1 = 1
  /-- Preserves cyclic involution. -/
  map_tilde' : ∀ a : A, toFun (~a) = ~(toFun a)

instance {A : Type u} {B : Type v}
    [CyclicInvolutiveUnitalDLatticeMagma A] [CyclicInvolutiveUnitalDLatticeMagma B] :
    CoeFun (Hom A B) (fun _ ↦ A → B) where
  coe := Hom.toFun

section HomAPI

variable {A : Type u} {B : Type v} {C : Type w}
  [CyclicInvolutiveUnitalDLatticeMagma A] [CyclicInvolutiveUnitalDLatticeMagma B]
  [CyclicInvolutiveUnitalDLatticeMagma C]

/-- Homomorphism preserves meets. -/
@[simp]
theorem Hom.map_inf (f : Hom A B) (a b : A) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b

/-- Homomorphism preserves joins. -/
@[simp]
theorem Hom.map_sup (f : Hom A B) (a b : A) : f (a ⊔ b) = f a ⊔ f b := f.map_sup' a b

/-- Homomorphism preserves bottom. -/
@[simp]
theorem Hom.map_bot (f : Hom A B) : f ⊥ = ⊥ := f.map_bot'

/-- Homomorphism preserves top. -/
@[simp]
theorem Hom.map_top (f : Hom A B) : f ⊤ = ⊤ := f.map_top'

/-- Homomorphism preserves composition. -/
@[simp]
theorem Hom.map_mul (f : Hom A B) (a b : A) : f (a * b) = f a * f b := f.map_mul' a b

/-- Homomorphism preserves identity. -/
@[simp]
theorem Hom.map_one (f : Hom A B) : f 1 = 1 := f.map_one'

/-- Homomorphism preserves cyclic involution. -/
@[simp]
theorem Hom.map_tilde (f : Hom A B) (a : A) : f (~a) = ~(f a) := f.map_tilde' a

/-- Homomorphism is monotone. -/
theorem Hom.monotone (f : Hom A B) : Monotone f := by
  intro a b hab
  have h := f.map_sup a b
  rw [sup_of_le_right hab] at h
  exact sup_eq_right.mp h.symm

/-- Identity homomorphism. -/
@[expose] def Hom.id : Hom A A where
  toFun x := x
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_tilde' _ := rfl

/-- Evaluation of `Hom.id`. -/
@[simp]
theorem Hom.id_apply (a : A) : (Hom.id : Hom A A) a = a := rfl

/-- Composition of homomorphisms. -/
@[expose] def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun x := g (f x)
  map_inf' a b := by rw [f.map_inf, g.map_inf]
  map_sup' a b := by rw [f.map_sup, g.map_sup]
  map_bot' := by rw [f.map_bot, g.map_bot]
  map_top' := by rw [f.map_top, g.map_top]
  map_mul' a b := by rw [f.map_mul, g.map_mul]
  map_one' := by rw [f.map_one, g.map_one]
  map_tilde' a := by rw [f.map_tilde, g.map_tilde]

/-- Evaluation of `Hom.comp`. -/
@[simp]
theorem Hom.comp_apply (g : Hom B C) (f : Hom A B) (a : A) : g.comp f a = g (f a) := rfl

end HomAPI

end CyclicInvolutiveUnitalDLatticeMagma

/-! ### Concrete Weakening Relations on a Poset -/

section ConcreteRelations

/-- Relational composition $R ; S = \{(x, z) \mid \exists y, (x, y) \in R \wedge (y, z) \in S\}$. -/
def relComp {X : Type u} (R S : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- Membership characterization for `relComp`. -/
@[simp]
theorem mem_relComp {X : Type u} {R S : Set (X × X)} {p : X × X} :
    p ∈ relComp R S ↔ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S := Iff.rfl

/-- Relational complement-converse ${\sim} R = \{(x, y) \mid (y, x) \notin R\}$. -/
def relTilde {X : Type u} (R : Set (X × X)) : Set (X × X) :=
  {p : X × X | (p.2, p.1) ∉ R}

/-- Membership characterization for `relTilde`. -/
@[simp]
theorem mem_relTilde {X : Type u} {R : Set (X × X)} {p : X × X} :
    p ∈ relTilde R ↔ (p.2, p.1) ∉ R := Iff.rfl

/-- The partial order relation $\{(x, y) \in X^2 \mid x \le y\}$. -/
def posetLeRel (X : Type u) [Preorder X] : Set (X × X) :=
  {p : X × X | p.1 ≤ p.2}

/-- Membership characterization for `posetLeRel`. -/
@[simp]
theorem mem_posetLeRel {X : Type u} [Preorder X] {p : X × X} :
    p ∈ posetLeRel X ↔ p.1 ≤ p.2 := Iff.rfl

/-- A binary relation $R \subseteq X^2$ on a poset $(X, \le)$ is a *weakening relation* if
$x' \le x$, $(x, y) \in R$, and $y \le y'$ imply $(x', y') \in R$ (equivalently
${\le} ; R ; {\le} = R$). -/
def IsWeakeningRelation {X : Type u} [PartialOrder X] (R : Set (X × X)) : Prop :=
  ∀ ⦃x' x y y' : X⦄, x' ≤ x → (x, y) ∈ R → y ≤ y' → (x', y') ∈ R

/-- Definitional unfolding of `IsWeakeningRelation`. -/
theorem isWeakeningRelation_def {X : Type u} [PartialOrder X] (R : Set (X × X)) :
    IsWeakeningRelation R =
      ∀ ⦃x' x y y' : X⦄, x' ≤ x → (x, y) ∈ R → y ≤ y' → (x', y') ∈ R := by
  unfold IsWeakeningRelation; rfl

/-- Characterization of `IsWeakeningRelation` via two-sided composition with `posetLeRel X`. -/
theorem isWeakeningRelation_iff_relComp_eq {X : Type u} [PartialOrder X] (R : Set (X × X)) :
    IsWeakeningRelation R ↔ relComp (relComp (posetLeRel X) R) (posetLeRel X) = R := by
  constructor
  · intro hR
    ext ⟨x', y'⟩
    simp only [mem_relComp, mem_posetLeRel]
    refine ⟨?_, fun h ↦ ⟨y', ⟨x', le_rfl, h⟩, le_rfl⟩⟩
    rintro ⟨y, ⟨x, hx'x, hxy⟩, hyy'⟩
    exact hR hx'x hxy hyy'
  · intro hEq x' x y y' hx'x hxy hyy'
    rw [← hEq]
    exact ⟨y, ⟨x, hx'x, hxy⟩, hyy'⟩

/-- The type of weakening relations $\mathcal{W}(X, \le)$ on a poset $(X, \le)$. -/
@[ext]
structure WeakeningRel (X : Type u) [PartialOrder X] : Type u where
  /-- Underlying binary relation. -/
  carrier : Set (X × X)
  /-- Weakening closure condition. -/
  isWeakening : IsWeakeningRelation carrier

namespace WeakeningRel

variable {X : Type u} [PartialOrder X]

instance : SetLike (WeakeningRel X) (X × X) where
  coe := WeakeningRel.carrier
  coe_injective R S h := by
    obtain ⟨c₁, h₁⟩ := R
    obtain ⟨c₂, h₂⟩ := S
    simp only at h
    subst h
    rfl

/-- Membership in `WeakeningRel` reduces to membership in `carrier`. -/
@[simp]
theorem mem_carrier {R : WeakeningRel X} {p : X × X} : p ∈ R.carrier ↔ p ∈ R := Iff.rfl

/-- Weakening closure applied to elements of `WeakeningRel`. -/
theorem weakening {R : WeakeningRel X} {x' x y y' : X}
    (hx : x' ≤ x) (hxy : (x, y) ∈ R) (hy : y ≤ y') : (x', y') ∈ R :=
  R.isWeakening hx hxy hy

instance : DistribLattice (WeakeningRel X) where
  sup R S := WeakeningRel.mk ((R : Set (X × X)) ∪ S) (by
    intro x' x y y' hx h hy
    exact h.elim (fun h1 ↦ Or.inl (R.weakening hx h1 hy)) (fun h2 ↦ Or.inr (S.weakening hx h2 hy)))
  inf R S := WeakeningRel.mk ((R : Set (X × X)) ∩ S) (by
    intro x' x y y' hx h hy
    exact ⟨R.weakening hx h.1 hy, S.weakening hx h.2 hy⟩)
  le R S := (R : Set (X × X)) ⊆ S
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := SetLike.ext' (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf R S T := by
    intro p hp
    rcases hp with ⟨hpR | hpS, hpR' | hpT⟩
    · exact Or.inl hpR
    · exact Or.inl hpR
    · exact Or.inl hpR'
    · exact Or.inr ⟨hpS, hpT⟩

instance : BoundedOrder (WeakeningRel X) where
  top := WeakeningRel.mk Set.univ (by intro _ _ _ _ _ _ _; exact Set.mem_univ _)
  bot := WeakeningRel.mk ∅ (by intro _ _ _ _ _ h _; exact False.elim h)
  le_top _ _ _ := Set.mem_univ _
  bot_le _ _ h := False.elim h

instance : Mul (WeakeningRel X) where
  mul R S := WeakeningRel.mk (relComp R S) (by
    rintro x' x z z' hx'x ⟨y, hxy, hyz⟩ hzz'
    exact ⟨y, R.weakening hx'x hxy le_rfl, S.weakening le_rfl hyz hzz'⟩)

instance : One (WeakeningRel X) where
  one := WeakeningRel.mk (posetLeRel X) (by
    intro x' x y y' hx'x hxy hyy'
    exact hx'x.trans (hxy.trans hyy'))

instance : HasTilde (WeakeningRel X) where
  tilde R := WeakeningRel.mk (relTilde R) (by
    intro x' x y y' hx'x hxy hyy' hy'x'
    exact hxy (R.weakening hyy' hy'x' hx'x))

/-- Membership characterization for `⊥` in `WeakeningRel X`. -/
@[simp]
theorem mem_bot (p : X × X) : p ∈ (⊥ : WeakeningRel X) ↔ False := Iff.rfl

/-- Membership characterization for `⊤` in `WeakeningRel X`. -/
@[simp]
theorem mem_top (p : X × X) : p ∈ (⊤ : WeakeningRel X) ↔ True := Iff.rfl

/-- Membership characterization for `⊓` in `WeakeningRel X`. -/
@[simp]
theorem mem_inf (R S : WeakeningRel X) (p : X × X) :
    p ∈ R ⊓ S ↔ p ∈ R ∧ p ∈ S := Iff.rfl

/-- Membership characterization for `⊔` in `WeakeningRel X`. -/
@[simp]
theorem mem_sup (R S : WeakeningRel X) (p : X × X) :
    p ∈ R ⊔ S ↔ p ∈ R ∨ p ∈ S := Iff.rfl

/-- Membership characterization for `*` (`;`) in `WeakeningRel X`. -/
@[simp]
theorem mem_mul (R S : WeakeningRel X) (p : X × X) :
    p ∈ R * S ↔ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S := Iff.rfl

/-- Membership characterization for `1` in `WeakeningRel X`. -/
@[simp]
theorem mem_one (p : X × X) : p ∈ (1 : WeakeningRel X) ↔ p.1 ≤ p.2 := Iff.rfl

/-- Membership characterization for `~` in `WeakeningRel X`. -/
@[simp]
theorem mem_tilde (R : WeakeningRel X) (p : X × X) :
    p ∈ ~R ↔ (p.2, p.1) ∉ R := Iff.rfl

/-- Ordering characterization in `WeakeningRel X`. -/
theorem le_iff_subset {R S : WeakeningRel X} : R ≤ S ↔ ∀ p : X × X, p ∈ R → p ∈ S := Iff.rfl

/-- The full algebra of weakening relations $\mathbf{wk}(X, \le)$ is a bounded cyclic involutive
unital $d\ell$-magma (and associative). -/
instance instCyclicInvolutiveUnitalDLatticeMagma :
    CyclicInvolutiveUnitalDLatticeMagma (WeakeningRel X) where
  sup_mul_sup R S U V := by
    ext ⟨x, z⟩
    change (x, z) ∈ (R ⊔ S) * (U ⊔ V) ↔ (x, z) ∈ R * U ⊔ R * V ⊔ S * U ⊔ S * V
    simp only [mem_mul, mem_sup]
    constructor
    · rintro ⟨y, hR | hS, hU | hV⟩
      · exact Or.inl (Or.inl (Or.inl ⟨y, hR, hU⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨y, hR, hV⟩))
      · exact Or.inl (Or.inr ⟨y, hS, hU⟩)
      · exact Or.inr ⟨y, hS, hV⟩
    · rintro (((⟨y, hR, hU⟩ | ⟨y, hR, hV⟩) | ⟨y, hS, hU⟩) | ⟨y, hS, hV⟩)
      · exact ⟨y, Or.inl hR, Or.inl hU⟩
      · exact ⟨y, Or.inl hR, Or.inr hV⟩
      · exact ⟨y, Or.inr hS, Or.inl hU⟩
      · exact ⟨y, Or.inr hS, Or.inr hV⟩
  mul_bot R := by
    ext ⟨x, z⟩
    change (x, z) ∈ R * (⊥ : WeakeningRel X) ↔ (x, z) ∈ (⊥ : WeakeningRel X)
    simp only [mem_mul, mem_bot, and_false, exists_false]
  bot_mul R := by
    ext ⟨x, z⟩
    change (x, z) ∈ (⊥ : WeakeningRel X) * R ↔ (x, z) ∈ (⊥ : WeakeningRel X)
    simp only [mem_mul, mem_bot, false_and, exists_false]
  mul_one R := by
    ext ⟨x, z⟩
    change (x, z) ∈ R * (1 : WeakeningRel X) ↔ (x, z) ∈ R
    simp only [mem_mul, mem_one]
    exact ⟨fun ⟨y, hxy, hyz⟩ ↦ R.weakening le_rfl hxy hyz, fun hxz ↦ ⟨z, hxz, le_rfl⟩⟩
  one_mul R := by
    ext ⟨x, z⟩
    change (x, z) ∈ (1 : WeakeningRel X) * R ↔ (x, z) ∈ R
    simp only [mem_mul, mem_one]
    exact ⟨fun ⟨y, hxy, hyz⟩ ↦ R.weakening hxy hyz le_rfl, fun hxz ↦ ⟨x, le_rfl, hxz⟩⟩
  tilde_tilde R := by
    ext ⟨x, y⟩
    change (x, y) ∈ ~(~R) ↔ (x, y) ∈ R
    simp only [mem_tilde, not_not]
  tilde_inf R S := by
    ext ⟨x, y⟩
    change (x, y) ∈ ~(R ⊓ S) ↔ (x, y) ∈ ~R ⊔ ~S
    simp only [mem_tilde, mem_inf, mem_sup, not_and_or]

/-- Composition in `WeakeningRel X` is associative. -/
theorem mul_assoc (R S T : WeakeningRel X) : (R * S) * T = R * (S * T) := by
  ext ⟨x, w⟩
  change (x, w) ∈ (R * S) * T ↔ (x, w) ∈ R * (S * T)
  simp only [mem_mul]
  constructor
  · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
    exact ⟨y, hxy, z, hyz, hzw⟩
  · rintro ⟨y, hxy, z, hyz, hzw⟩
    exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩

end WeakeningRel

end ConcreteRelations

/-! ### Representations and the Class $\mathsf{RwkRA}$ -/

section Representations

open CyclicInvolutiveUnitalDLatticeMagma

/-- A *representation* of a bounded cyclic involutive unital $d\ell$-magma $\mathcal{A}$ over a
poset $(X, \le)$ is an injective homomorphism $h : \mathcal{A} \to \mathbf{wk}(X, \le)$ such that
$h(\top)$ is an equivalence relation on $X$. -/
structure IsRepresentation {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {X : Type v} [PartialOrder X] (h : Hom A (WeakeningRel X)) : Prop where
  /-- Injectivity of `h`. -/
  injective : Function.Injective h
  /-- `h ⊤` is an equivalence relation on `X`. -/
  top_equivalence : Equivalence (fun x y : X ↦ (x, y) ∈ h ⊤)

/-- $\mathcal{A}$ is *representable* ($\mathcal{A} \in \mathsf{RwkRA}$) if it admits a
representation over some poset $(X, \le)$ in universe `u`. -/
@[expose] def IsRepresentable (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  ∃ (X : Type u) (_ : PartialOrder X) (h : Hom A (WeakeningRel X)), IsRepresentation h

/-- Definitional unfolding of `IsRepresentable`. -/
theorem isRepresentable_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsRepresentable A =
      ∃ (X : Type u) (_ : PartialOrder X) (h : Hom A (WeakeningRel X)), IsRepresentation h := rfl

/-- Any algebra isomorphic to a representable algebra is representable. -/
theorem isRepresentable_of_equiv {A B : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] [CyclicInvolutiveUnitalDLatticeMagma B]
    (f : Hom A B) (g : Hom B A) (hgf : ∀ a : A, g (f a) = a)
    (hB : IsRepresentable B) : IsRepresentable A := by
  obtain ⟨X, instPO, h, hh⟩ := hB
  refine ⟨X, instPO, h.comp f, ?_, ?_⟩
  · intro a₁ a₂ heq
    have hf : f a₁ = f a₂ := hh.injective heq
    calc
      a₁ = g (f a₁) := (hgf a₁).symm
      _ = g (f a₂) := by rw [hf]
      _ = a₂ := hgf a₂
  · simp only [Hom.comp_apply, f.map_top]
    exact hh.top_equivalence

end Representations

/-! ### First-Order Algebraic Language -/

section FirstOrderLanguage

/-- Function symbols of the algebraic language $\{\bot, \top, 1, {\sim}, \cdot, +, ;\}$ of
bounded cyclic involutive unital $d\ell$-magmas. -/
inductive WkRAFunc : ℕ → Type
  | bot : WkRAFunc 0
  | top : WkRAFunc 0
  | one : WkRAFunc 0
  | tilde : WkRAFunc 1
  | inf : WkRAFunc 2
  | sup : WkRAFunc 2
  | mul : WkRAFunc 2
  deriving DecidableEq

/-- The first-order algebraic language `wkRALang` for bounded cyclic involutive unital
$d\ell$-magmas. -/
@[expose] def wkRALang : FirstOrder.Language.{0, 0} where
  Functions := WkRAFunc
  Relations _ := Empty

instance : wkRALang.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `wkRALang.Structure` instance on any `CyclicInvolutiveUnitalDLatticeMagma A`. -/
instance instWkRALangStructure (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    wkRALang.Structure A where
  funMap {_} f v :=
    match f with
    | .bot => ⊥
    | .top => ⊤
    | .one => 1
    | .tilde => ~(v 0)
    | .inf => v 0 ⊓ v 1
    | .sup => v 0 ⊔ v 1
    | .mul => v 0 * v 1
  RelMap r := Empty.elim r

/-- Term constructors in `wkRALang.Term α`. -/
@[expose] def wkTermBot {α : Type*} : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.bot Fin.elim0

/-- Top constant term in `wkRALang.Term α`. -/
@[expose] def wkTermTop {α : Type*} : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.top Fin.elim0

/-- Identity constant term in `wkRALang.Term α`. -/
@[expose] def wkTermOne {α : Type*} : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.one Fin.elim0

/-- Cyclic involution term in `wkRALang.Term α`. -/
@[expose] def wkTermTilde {α : Type*} (t : wkRALang.Term α) : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.tilde ![t]

/-- Meet term in `wkRALang.Term α`. -/
@[expose] def wkTermInf {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.inf ![s, t]

/-- Join term in `wkRALang.Term α`. -/
@[expose] def wkTermSup {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.sup ![s, t]

/-- Composition term in `wkRALang.Term α`. -/
@[expose] def wkTermMul {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  FirstOrder.Language.Term.func WkRAFunc.mul ![s, t]

section TermRealize

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] {α : Type*} (v : α → A)

/-- Definitional unfolding of `wkTermBot`. -/
theorem wkTermBot_def {α : Type*} :
    (wkTermBot : wkRALang.Term α) = FirstOrder.Language.Term.func WkRAFunc.bot Fin.elim0 :=
  rfl

/-- Definitional unfolding of `wkTermTop`. -/
theorem wkTermTop_def {α : Type*} :
    (wkTermTop : wkRALang.Term α) = FirstOrder.Language.Term.func WkRAFunc.top Fin.elim0 :=
  rfl

/-- Definitional unfolding of `wkTermOne`. -/
theorem wkTermOne_def {α : Type*} :
    (wkTermOne : wkRALang.Term α) = FirstOrder.Language.Term.func WkRAFunc.one Fin.elim0 :=
  rfl

/-- Relabeling preserves `wkTermBot`. -/
@[simp]
theorem relabel_wkTermBot {α β : Type*} (f : α → β) :
    (wkTermBot : wkRALang.Term α).relabel f = wkTermBot := by
  simp only [wkTermBot_def, FirstOrder.Language.Term.relabel]
  congr 1
  exact funext fun i ↦ i.elim0

/-- Relabeling preserves `wkTermTop`. -/
@[simp]
theorem relabel_wkTermTop {α β : Type*} (f : α → β) :
    (wkTermTop : wkRALang.Term α).relabel f = wkTermTop := by
  simp only [wkTermTop_def, FirstOrder.Language.Term.relabel]
  congr 1
  exact funext fun i ↦ i.elim0

/-- Relabeling preserves `wkTermOne`. -/
@[simp]
theorem relabel_wkTermOne {α β : Type*} (f : α → β) :
    (wkTermOne : wkRALang.Term α).relabel f = wkTermOne := by
  simp only [wkTermOne_def, FirstOrder.Language.Term.relabel]
  congr 1
  exact funext fun i ↦ i.elim0

/-- Realization of `wkTermBot`. -/
@[simp]
theorem realize_wkTermBot : (wkTermBot : wkRALang.Term α).realize v = ⊥ := rfl

/-- Realization of `wkTermTop`. -/
@[simp]
theorem realize_wkTermTop : (wkTermTop : wkRALang.Term α).realize v = ⊤ := rfl

/-- Realization of `wkTermOne`. -/
@[simp]
theorem realize_wkTermOne : (wkTermOne : wkRALang.Term α).realize v = 1 := rfl

/-- Realization of `wkTermTilde`. -/
@[simp]
theorem realize_wkTermTilde (t : wkRALang.Term α) :
    (wkTermTilde t).realize v = ~(t.realize v) := rfl

/-- Realization of `wkTermInf`. -/
@[simp]
theorem realize_wkTermInf (s t : wkRALang.Term α) :
    (wkTermInf s t).realize v = s.realize v ⊓ t.realize v := rfl

/-- Realization of `wkTermSup`. -/
@[simp]
theorem realize_wkTermSup (s t : wkRALang.Term α) :
    (wkTermSup s t).realize v = s.realize v ⊔ t.realize v := rfl

/-- Realization of `wkTermMul`. -/
@[simp]
theorem realize_wkTermMul (s t : wkRALang.Term α) :
    (wkTermMul s t).realize v = s.realize v * t.realize v := rfl

end TermRealize

end FirstOrderLanguage

end Papers.arxiv_2301_02213
