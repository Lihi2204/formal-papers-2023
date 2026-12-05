module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Bhuniya, Puja Sarkar, "On the
   Jacobson radical and semisimplicity of a semiring", arXiv:2306.16417,
   https://arxiv.org/abs/2306.16417. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Opposites
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
public import PaperLib.Algebra.Tropical.Semiring

/-!
# Core Definitions for Jacobson Radicals and Semisimplicity of Semirings

This module defines the fundamental structures and predicates for the Jacobson radical and
semisimplicity theory of semirings (without assuming a multiplicative identity, with absorbing
additive identity `0`), following A. K. Bhuniya and Puja Sarkar (`arXiv:2306.16417`, Sections 2–4).

## Main declarations

- `RightCon`: right congruences on a non-unital semiring, forming a complete lattice.
- `RightIdeal`, `TwoSidedIdeal`: right and two-sided ideals in a non-unital semiring.
- `RightIdeal.bourneRightCon`, `TwoSidedIdeal.bourneRingCon`: Bourne right and two-sided
  congruences induced by an ideal, together with ideal saturation.
- `RightCon.IsRegular`, `RightCon.IsMRegular`, `RightCon.IsSRegular`: regular, m-regular, and
  s-regular right congruences.
- `RightSemimodule`, `RightSubsemimodule`, `RightSemimoduleCon`, `RightSemimoduleEnd`: right
  semimodules over a non-unital semiring, subsemimodules, congruences, and endomorphisms.
- `IsMinimalSemimodule`, `IsSimpleSemimodule`: minimal and simple right semimodules.
- `ann`, `radM`, `radS`: annihilator congruence and Jacobson m-radical and s-radical.
- `IsMSemisimple`, `IsSSemisimple`, `IsMPrimitive`, `IsSPrimitive`: m- and s-semisimple and
  primitive semirings.
- `IsSubdirectProduct`, `IsOneFoldTransitive`: subdirect products of semirings and 1-fold
  transitive endomorphism subsemirings.

## Source correspondence

- `main.tex` Section 2 (lines 89–180): semirings, right congruences, Bourne congruences,
  right semimodules, minimal and simple semimodules, annihilators, quotient semimodules.
- `main.tex` Section 3 (lines 184–408): `rad_m`, `rad_s`, regular/m-regular/s-regular right
  congruences, point annihilators `δ_m`, residuals `(ρ : ∇_S)`.
- `main.tex` Section 4 (lines 411–557): `m-primitive`, `s-primitive`, congruence-simple
  semirings, subdirect products, 1-fold transitive subsemirings.
-/

namespace Papers.arxiv_2306_16417

universe u v

public section

/-! ### Right congruences and ideals on a non-unital semiring -/

/-- A right congruence on a non-unital semiring `S` is an equivalence relation compatible with
addition and right multiplication. -/
structure RightCon (S : Type*) [NonUnitalSemiring S] extends AddCon S where
  /-- Compatibility with multiplication on the right. -/
  mul_right' : ∀ {a b : S} (c : S), r a b → r (a * c) (b * c)

namespace RightCon

section Basic

variable {S : Type*} [NonUnitalSemiring S]

instance instFunLike : DFunLike (RightCon S) S (fun _ ↦ S → Prop) where
  coe ρ := ρ.r
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁ with | mk a₁ _ =>
    cases ρ₂ with | mk a₂ _ =>
    cases a₁ with | mk s₁ _ =>
    cases a₂ with | mk s₂ _ =>
    cases s₁; cases s₂
    congr

@[ext]
theorem ext {ρ₁ ρ₂ : RightCon S} (h : ∀ a b, ρ₁ a b ↔ ρ₂ a b) : ρ₁ = ρ₂ :=
  DFunLike.ext _ _ fun a ↦ funext fun b ↦ propext (h a b)

/-- Reflexivity of a right congruence. -/
protected theorem refl (ρ : RightCon S) (a : S) : ρ a a :=
  ρ.iseqv.refl a

/-- Symmetry of a right congruence. -/
protected theorem symm (ρ : RightCon S) {a b : S} (h : ρ a b) : ρ b a :=
  ρ.iseqv.symm h

/-- Transitivity of a right congruence. -/
protected theorem trans (ρ : RightCon S) {a b c : S} (h₁ : ρ a b) (h₂ : ρ b c) : ρ a c :=
  ρ.iseqv.trans h₁ h₂

/-- Two-sided compatibility with addition. -/
theorem add (ρ : RightCon S) {a b c d : S} (hab : ρ a b) (hcd : ρ c d) : ρ (a + c) (b + d) :=
  ρ.add' hab hcd

/-- Right compatibility with addition. -/
theorem add_right (ρ : RightCon S) {a b : S} (c : S) (h : ρ a b) : ρ (a + c) (b + c) :=
  ρ.add h (ρ.refl c)

/-- Left compatibility with addition. -/
theorem add_left (ρ : RightCon S) (a : S) {b c : S} (h : ρ b c) : ρ (a + b) (a + c) :=
  ρ.add (ρ.refl a) h

/-- Right compatibility with multiplication. -/
theorem mul_right (ρ : RightCon S) {a b : S} (c : S) (h : ρ a b) : ρ (a * c) (b * c) :=
  ρ.mul_right' c h

/-- The congruence class `[a]_ρ` of `a : S`. -/
def equivClass (ρ : RightCon S) (a : S) : Set S :=
  {x : S | ρ x a}

theorem equivClass_def (ρ : RightCon S) (a : S) : ρ.equivClass a = {x : S | ρ x a} := by
  unfold equivClass
  rfl

@[simp]
theorem mem_equivClass_iff (ρ : RightCon S) {a x : S} : x ∈ ρ.equivClass a ↔ ρ x a := by
  rw [equivClass_def]
  rfl

instance instLE : LE (RightCon S) where
  le ρ₁ ρ₂ := ∀ ⦃a b⦄, ρ₁ a b → ρ₂ a b

theorem le_def {ρ₁ ρ₂ : RightCon S} : ρ₁ ≤ ρ₂ ↔ ∀ ⦃a b⦄, ρ₁ a b → ρ₂ a b :=
  Iff.rfl

instance instPartialOrder : PartialOrder (RightCon S) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun a b ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

instance instBot : Bot (RightCon S) where
  bot :=
    { toAddCon := ⊥
      mul_right' := fun _ h ↦ congrArg (· * _) h }

@[simp]
theorem bot_apply (a b : S) : (⊥ : RightCon S) a b ↔ a = b :=
  Iff.rfl

instance instTop : Top (RightCon S) where
  top :=
    { toAddCon := ⊤
      mul_right' := fun _ _ ↦ trivial }

@[simp]
theorem top_apply (a b : S) : (⊤ : RightCon S) a b :=
  trivial

instance instInfSet : InfSet (RightCon S) where
  sInf K :=
    { r := fun a b ↦ ∀ ρ ∈ K, ρ a b
      iseqv :=
        ⟨fun a _ _ ↦ RightCon.refl _ a,
         fun h _ hρ ↦ RightCon.symm _ (h _ hρ),
         fun h₁ h₂ _ hρ ↦ RightCon.trans _ (h₁ _ hρ) (h₂ _ hρ)⟩
      add' := fun h₁ h₂ _ hρ ↦ RightCon.add _ (h₁ _ hρ) (h₂ _ hρ)
      mul_right' := fun c h _ hρ ↦ RightCon.mul_right _ c (h _ hρ) }

@[simp]
theorem sInf_apply (K : Set (RightCon S)) (a b : S) : sInf K a b ↔ ∀ ρ ∈ K, ρ a b :=
  Iff.rfl

instance instCompleteLattice : CompleteLattice (RightCon S) :=
  completeLatticeOfInf (RightCon S) fun _ ↦
    ⟨fun _ hρ _ _ h ↦ h _ hρ, fun _ h _ _ h' _ hρ ↦ h hρ h'⟩

@[simp]
theorem inf_apply (ρ₁ ρ₂ : RightCon S) (a b : S) : (ρ₁ ⊓ ρ₂) a b ↔ ρ₁ a b ∧ ρ₂ a b := by
  change (sInf {ρ₁, ρ₂}) a b ↔ ρ₁ a b ∧ ρ₂ a b
  rw [sInf_apply]
  simp

@[simp]
theorem iInf_apply {ι : Sort*} (f : ι → RightCon S) (a b : S) :
    (⨅ i, f i) a b ↔ ∀ i, f i a b := by
  rw [iInf, sInf_apply]
  exact ⟨fun h i ↦ h (f i) ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

/-- A right congruence `μ` on `S` is regular if there exists `e ∈ S` such that `(e * s, s) ∈ μ`
for all `s ∈ S`. -/
def IsRegular (μ : RightCon S) : Prop :=
  ∃ e : S, ∀ s : S, μ (e * s) s

theorem isRegular_def (μ : RightCon S) : μ.IsRegular ↔ ∃ e : S, ∀ s : S, μ (e * s) s := by
  unfold IsRegular
  rfl

/-- A right congruence `μ` is maximal regular if it is proper, regular, and no strictly larger
proper regular right congruence contains it. -/
def IsMaximalRegular (μ : RightCon S) : Prop :=
  μ.IsRegular ∧ μ ≠ ⊤ ∧ ∀ φ : RightCon S, φ.IsRegular → μ ≤ φ → φ = μ ∨ φ = ⊤

theorem isMaximalRegular_def (μ : RightCon S) :
    μ.IsMaximalRegular ↔
      μ.IsRegular ∧ μ ≠ ⊤ ∧ ∀ φ : RightCon S, φ.IsRegular → μ ≤ φ → φ = μ ∨ φ = ⊤ := by
  unfold IsMaximalRegular
  rfl

/-- Pullback of a right congruence along a non-unital semiring homomorphism. -/
def comap {T : Type*} [NonUnitalSemiring T] (f : S →ₙ+* T) (μ : RightCon T) : RightCon S where
  r a b := μ (f a) (f b)
  iseqv :=
    ⟨fun a ↦ μ.refl (f a),
     fun h ↦ μ.symm h,
     fun h₁ h₂ ↦ μ.trans h₁ h₂⟩
  add' h₁ h₂ := by
    simpa [map_add] using μ.add h₁ h₂
  mul_right' c h := by
    simpa [map_mul] using μ.mul_right (f c) h

@[simp]
theorem comap_apply {T : Type*} [NonUnitalSemiring T] (f : S →ₙ+* T) (μ : RightCon T)
    (a b : S) : μ.comap f a b ↔ μ (f a) (f b) := by
  unfold comap
  rfl

/-- The residual `(μ : ∇_S) = {(x, y) | ∀ s, (s * x, s * y) ∈ μ}`, which is the largest
two-sided congruence contained in `μ` when `μ` is regular. -/
def residual (μ : RightCon S) : RingCon S where
  r x y := ∀ s : S, μ (s * x) (s * y)
  iseqv :=
    ⟨fun x s ↦ μ.refl (s * x),
     fun h s ↦ μ.symm (h s),
     fun h₁ h₂ s ↦ μ.trans (h₁ s) (h₂ s)⟩
  add' {w x y z} h₁ h₂ s := by
    simpa [mul_add] using μ.add (h₁ s) (h₂ s)
  mul' {w x y z} h₁ h₂ s := by
    have h1 : μ ((s * w) * y) ((s * x) * y) := μ.mul_right y (h₁ s)
    have h2 : μ ((s * x) * y) ((s * x) * z) := h₂ (s * x)
    simpa [mul_assoc] using μ.trans h1 h2

@[simp]
theorem residual_apply (μ : RightCon S) (x y : S) :
    μ.residual x y ↔ ∀ s : S, μ (s * x) (s * y) := by
  unfold residual
  rfl

end Basic

end RightCon

/-- View a two-sided `RingCon S` as a right congruence `RightCon S`. -/
def ringConToRightCon {S : Type*} [NonUnitalSemiring S] (c : RingCon S) : RightCon S where
  toAddCon := c.toAddCon
  mul_right' z h := c.mul h (c.refl z)

@[simp]
theorem ringConToRightCon_apply {S : Type*} [NonUnitalSemiring S] (c : RingCon S) (a b : S) :
    ringConToRightCon c a b ↔ c a b := by
  unfold ringConToRightCon
  rfl

@[simp]
theorem ringConToRightCon_bot {S : Type*} [NonUnitalSemiring S] :
    ringConToRightCon (⊥ : RingCon S) = ⊥ :=
  RightCon.ext fun _ _ ↦ Iff.rfl

@[simp]
theorem ringConToRightCon_top {S : Type*} [NonUnitalSemiring S] :
    ringConToRightCon (⊤ : RingCon S) = ⊤ :=
  RightCon.ext fun _ _ ↦ Iff.rfl

/-! ### Right ideals, two-sided ideals, Bourne congruences, and saturation -/

/-- A right ideal of a non-unital semiring `S` is an additive submonoid closed under right
multiplication by elements of `S`. -/
structure RightIdeal (S : Type*) [NonUnitalSemiring S] extends AddSubmonoid S where
  /-- Closure under right multiplication. -/
  mul_mem_right' : ∀ {a : S} (s : S), a ∈ carrier → a * s ∈ carrier

namespace RightIdeal

section Basic

variable {S : Type*} [NonUnitalSemiring S]

instance instSetLike : SetLike (RightIdeal S) S where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    cases I₁ with | mk a₁ _ =>
    cases I₂ with | mk a₂ _ =>
    cases a₁ with | mk s₁ _ =>
    cases a₂ with | mk s₂ _ =>
    cases s₁; cases s₂
    congr

instance instLE : LE (RightIdeal S) where
  le I₁ I₂ := ∀ ⦃x⦄, x ∈ I₁ → x ∈ I₂

theorem le_def {I₁ I₂ : RightIdeal S} : I₁ ≤ I₂ ↔ ∀ ⦃x⦄, x ∈ I₁ → x ∈ I₂ :=
  Iff.rfl

@[ext]
theorem ext {I₁ I₂ : RightIdeal S} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

theorem zero_mem (I : RightIdeal S) : (0 : S) ∈ I :=
  I.zero_mem'

theorem add_mem (I : RightIdeal S) {a b : S} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.add_mem' ha hb

theorem mul_mem_right (I : RightIdeal S) {a : S} (s : S) (ha : a ∈ I) : a * s ∈ I :=
  I.mul_mem_right' s ha

instance instBot : Bot (RightIdeal S) where
  bot :=
    { toAddSubmonoid := ⊥
      mul_mem_right' := fun _ ha ↦ by
        have ha0 : _ = (0 : S) := ha
        rw [ha0, zero_mul]
        rfl }

@[simp]
theorem mem_bot {x : S} : x ∈ (⊥ : RightIdeal S) ↔ x = 0 :=
  Iff.rfl

instance instTop : Top (RightIdeal S) where
  top :=
    { toAddSubmonoid := ⊤
      mul_mem_right' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (x : S) : x ∈ (⊤ : RightIdeal S) :=
  trivial

instance instInf : Min (RightIdeal S) where
  min I₁ I₂ :=
    { toAddSubmonoid := I₁.toAddSubmonoid ⊓ I₂.toAddSubmonoid
      mul_mem_right' := fun s h ↦ ⟨I₁.mul_mem_right s h.1, I₂.mul_mem_right s h.2⟩ }

@[simp]
theorem mem_inf {I₁ I₂ : RightIdeal S} {x : S} : x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ :=
  Iff.rfl

/-- The zero class `[0]_μ` of a right congruence `μ`, which is a right ideal of `S`. -/
def zeroIdeal (μ : RightCon S) : RightIdeal S where
  carrier := {s : S | μ s 0}
  zero_mem' := μ.refl 0
  add_mem' {a b} ha hb := by
    simpa using μ.add ha hb
  mul_mem_right' {a} s ha := by
    simpa using μ.mul_right s ha

@[simp]
theorem mem_zeroIdeal_iff (μ : RightCon S) {s : S} : s ∈ zeroIdeal μ ↔ μ s 0 := by
  unfold zeroIdeal
  rfl

/-- A right ideal `I` is `μ`-saturated if `(s, i) ∈ μ` with `i ∈ I` implies `s ∈ I`. -/
def IsSaturated (μ : RightCon S) (I : RightIdeal S) : Prop :=
  ∀ ⦃s i : S⦄, μ s i → i ∈ I → s ∈ I

theorem isSaturated_def (μ : RightCon S) (I : RightIdeal S) :
    I.IsSaturated μ ↔ ∀ ⦃s i : S⦄, μ s i → i ∈ I → s ∈ I := by
  unfold IsSaturated
  rfl

theorem zeroIdeal_isSaturated (μ : RightCon S) : (zeroIdeal μ).IsSaturated μ := by
  intro s i hsi hi
  rw [mem_zeroIdeal_iff] at hi ⊢
  exact μ.trans hsi hi

/-- A `μ`-saturated right ideal `I` is maximal `μ`-saturated if `I ≠ ⊤` and no proper
`μ`-saturated right ideal strictly contains `I`. -/
def IsMaximalSaturated (μ : RightCon S) (I : RightIdeal S) : Prop :=
  I.IsSaturated μ ∧ I ≠ ⊤ ∧ ∀ J : RightIdeal S, J.IsSaturated μ → I ≤ J → J = I ∨ J = ⊤

theorem isMaximalSaturated_def (μ : RightCon S) (I : RightIdeal S) :
    I.IsMaximalSaturated μ ↔
      I.IsSaturated μ ∧ I ≠ ⊤ ∧ ∀ J : RightIdeal S, J.IsSaturated μ → I ≤ J → J = I ∨ J = ⊤ := by
  unfold IsMaximalSaturated
  rfl

/-- The Bourne right congruence `σ_I` induced by a right ideal `I`: `x σ_I y` iff
`∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂`. -/
def bourneRightCon (I : RightIdeal S) : RightCon S where
  r x y := ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂
  iseqv :=
    ⟨fun x ↦ ⟨0, I.zero_mem, 0, I.zero_mem, rfl⟩,
     by
       rintro x y ⟨i₁, hi₁, i₂, hi₂, h⟩
       exact ⟨i₂, hi₂, i₁, hi₁, h.symm⟩,
     by
       rintro x y z ⟨i₁, hi₁, i₂, hi₂, h₁⟩ ⟨j₁, hj₁, j₂, hj₂, h₂⟩
       refine ⟨i₁ + j₁, I.add_mem hi₁ hj₁, i₂ + j₂, I.add_mem hi₂ hj₂, ?_⟩
       calc
         x + (i₁ + j₁) = (x + i₁) + j₁ := (add_assoc _ _ _).symm
         _ = (y + i₂) + j₁ := by rw [h₁]
         _ = (y + j₁) + i₂ := add_right_comm _ _ _
         _ = (z + j₂) + i₂ := by rw [h₂]
         _ = z + (i₂ + j₂) := by rw [add_assoc, add_comm j₂ i₂]⟩
  add' {w x y z} h₁ h₂ := by
    rcases h₁ with ⟨i₁, hi₁, i₂, hi₂, hw⟩
    rcases h₂ with ⟨j₁, hj₁, j₂, hj₂, hy⟩
    refine ⟨i₁ + j₁, I.add_mem hi₁ hj₁, i₂ + j₂, I.add_mem hi₂ hj₂, ?_⟩
    calc
      w + y + (i₁ + j₁) = (w + i₁) + (y + j₁) := add_add_add_comm _ _ _ _
      _ = (x + i₂) + (z + j₂) := by rw [hw, hy]
      _ = x + z + (i₂ + j₂) := add_add_add_comm _ _ _ _
  mul_right' {x y} c := by
    rintro ⟨i₁, hi₁, i₂, hi₂, h⟩
    refine ⟨i₁ * c, I.mul_mem_right c hi₁, i₂ * c, I.mul_mem_right c hi₂, ?_⟩
    calc
      x * c + i₁ * c = (x + i₁) * c := (add_mul _ _ _).symm
      _ = (y + i₂) * c := by rw [h]
      _ = y * c + i₂ * c := add_mul _ _ _

theorem bourneRightCon_def (I : RightIdeal S) :
    ⇑I.bourneRightCon = fun x y ↦ ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂ := by
  unfold bourneRightCon
  rfl

@[simp]
theorem bourneRightCon_apply (I : RightIdeal S) (x y : S) :
    I.bourneRightCon x y ↔ ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂ := by
  rw [bourneRightCon_def]

/-- The saturation `Ī = [0]_{σ_I}` of a right ideal `I`. -/
def saturation (I : RightIdeal S) : RightIdeal S :=
  zeroIdeal I.bourneRightCon

theorem mem_saturation_iff (I : RightIdeal S) {x : S} :
    x ∈ I.saturation ↔ ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = i₂ := by
  unfold saturation
  rw [mem_zeroIdeal_iff, bourneRightCon_apply]
  simp only [zero_add]

/-- A right ideal `I` is Bourne-saturated if `Ī = I`. -/
def IsBourneSaturated (I : RightIdeal S) : Prop :=
  I.saturation = I

end Basic

end RightIdeal

/-- A two-sided ideal of a non-unital semiring `S`. -/
structure TwoSidedIdeal (S : Type*) [NonUnitalSemiring S] extends RightIdeal S where
  /-- Closure under left multiplication. -/
  mul_mem_left' : ∀ (s : S) {a : S}, a ∈ carrier → s * a ∈ carrier

namespace TwoSidedIdeal

section Basic

variable {S : Type*} [NonUnitalSemiring S]

instance instSetLike : SetLike (TwoSidedIdeal S) S where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    cases I₁ with | mk r₁ _ =>
    cases I₂ with | mk r₂ _ =>
    have hr : r₁ = r₂ := RightIdeal.ext fun x ↦ Iff.of_eq (congrArg (fun s : Set S ↦ x ∈ s) h)
    subst hr
    rfl

@[ext]
theorem ext {I₁ I₂ : TwoSidedIdeal S} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

theorem zero_mem (I : TwoSidedIdeal S) : (0 : S) ∈ I :=
  I.toRightIdeal.zero_mem

theorem add_mem (I : TwoSidedIdeal S) {a b : S} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.toRightIdeal.add_mem ha hb

theorem mul_mem_right (I : TwoSidedIdeal S) {a : S} (s : S) (ha : a ∈ I) : a * s ∈ I :=
  I.toRightIdeal.mul_mem_right s ha

theorem mul_mem_left (I : TwoSidedIdeal S) (s : S) {a : S} (ha : a ∈ I) : s * a ∈ I :=
  I.mul_mem_left' s ha

/-- The two-sided Bourne congruence `σ_I` induced by a two-sided ideal `I`. -/
def bourneRingCon (I : TwoSidedIdeal S) : RingCon S where
  r x y := ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂
  iseqv :=
    ⟨fun x ↦ ⟨0, I.zero_mem, 0, I.zero_mem, rfl⟩,
     by
       rintro x y ⟨i₁, hi₁, i₂, hi₂, h⟩
       exact ⟨i₂, hi₂, i₁, hi₁, h.symm⟩,
     by
       rintro x y z ⟨i₁, hi₁, i₂, hi₂, h₁⟩ ⟨j₁, hj₁, j₂, hj₂, h₂⟩
       refine ⟨i₁ + j₁, I.add_mem hi₁ hj₁, i₂ + j₂, I.add_mem hi₂ hj₂, ?_⟩
       calc
         x + (i₁ + j₁) = (x + i₁) + j₁ := (add_assoc _ _ _).symm
         _ = (y + i₂) + j₁ := by rw [h₁]
         _ = (y + j₁) + i₂ := add_right_comm _ _ _
         _ = (z + j₂) + i₂ := by rw [h₂]
         _ = z + (i₂ + j₂) := by rw [add_assoc, add_comm j₂ i₂]⟩
  add' {w x y z} h₁ h₂ := by
    rcases h₁ with ⟨i₁, hi₁, i₂, hi₂, hw⟩
    rcases h₂ with ⟨j₁, hj₁, j₂, hj₂, hy⟩
    refine ⟨i₁ + j₁, I.add_mem hi₁ hj₁, i₂ + j₂, I.add_mem hi₂ hj₂, ?_⟩
    calc
      w + y + (i₁ + j₁) = (w + i₁) + (y + j₁) := add_add_add_comm _ _ _ _
      _ = (x + i₂) + (z + j₂) := by rw [hw, hy]
      _ = x + z + (i₂ + j₂) := add_add_add_comm _ _ _ _
  mul' {w x y z} h₁ h₂ := by
    rcases h₁ with ⟨i₁, hi₁, i₂, hi₂, hw⟩
    rcases h₂ with ⟨j₁, hj₁, j₂, hj₂, hy⟩
    refine ⟨w * j₁ + (i₁ * y + i₁ * j₁), ?_, x * j₂ + (i₂ * z + i₂ * j₂), ?_, ?_⟩
    · exact I.add_mem (I.mul_mem_left w hj₁)
        (I.add_mem (I.mul_mem_right y hi₁) (I.mul_mem_right j₁ hi₁))
    · exact I.add_mem (I.mul_mem_left x hj₂)
        (I.add_mem (I.mul_mem_right z hi₂) (I.mul_mem_right j₂ hi₂))
    · calc
        w * y + (w * j₁ + (i₁ * y + i₁ * j₁))
          = (w + i₁) * (y + j₁) := by
              rw [add_mul, mul_add, mul_add, add_assoc]
        _ = (x + i₂) * (z + j₂) := by rw [hw, hy]
        _ = x * z + (x * j₂ + (i₂ * z + i₂ * j₂)) := by
              rw [add_mul, mul_add, mul_add, add_assoc]

@[simp]
theorem bourneRingCon_apply (I : TwoSidedIdeal S) (x y : S) :
    I.bourneRingCon x y ↔ ∃ i₁ ∈ I, ∃ i₂ ∈ I, x + i₁ = y + i₂ := by
  unfold bourneRingCon
  rfl

end Basic

end TwoSidedIdeal

/-! ### M-regular and s-regular right congruences -/

/-- A right congruence `μ` on `S` is `m`-regular if it is regular and `[0]_μ` is a maximal
`μ`-saturated right ideal of `S`. -/
def RightCon.IsMRegular {S : Type*} [NonUnitalSemiring S] (μ : RightCon S) : Prop :=
  μ.IsRegular ∧ (RightIdeal.zeroIdeal μ).IsMaximalSaturated μ

theorem RightCon.isMRegular_def {S : Type*} [NonUnitalSemiring S] (μ : RightCon S) :
    μ.IsMRegular ↔ μ.IsRegular ∧ (RightIdeal.zeroIdeal μ).IsMaximalSaturated μ := by
  unfold RightCon.IsMRegular
  rfl

/-- A right congruence `μ` on `S` is `s`-regular if it is a maximal regular right congruence and
`[0]_μ` is a maximal `μ`-saturated right ideal of `S`. -/
def RightCon.IsSRegular {S : Type*} [NonUnitalSemiring S] (μ : RightCon S) : Prop :=
  μ.IsMaximalRegular ∧ (RightIdeal.zeroIdeal μ).IsMaximalSaturated μ

theorem RightCon.isSRegular_def {S : Type*} [NonUnitalSemiring S] (μ : RightCon S) :
    μ.IsSRegular ↔ μ.IsMaximalRegular ∧ (RightIdeal.zeroIdeal μ).IsMaximalSaturated μ := by
  unfold RightCon.IsSRegular
  rfl

theorem RightCon.IsSRegular.isMRegular {S : Type*} [NonUnitalSemiring S] {μ : RightCon S}
    (h : μ.IsSRegular) : μ.IsMRegular :=
  ⟨h.1.1, h.2⟩

/-! ### Right semimodules over a non-unital semiring -/

/-- A right semimodule `M` over a non-unital semiring `S` is a commutative monoid `(M, +, 0)`
equipped with a right action `rsmul : M → S → M` distributive over both additions, associative
with multiplication in `S`, and annihilated by `0` on both sides. -/
class RightSemimodule (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M] where
  /-- Right scalar multiplication `m · s`. -/
  rsmul : M → S → M
  /-- Distributivity over addition in `M`. -/
  add_rsmul : ∀ (m₁ m₂ : M) (s : S), rsmul (m₁ + m₂) s = rsmul m₁ s + rsmul m₂ s
  /-- Distributivity over addition in `S`. -/
  rsmul_add : ∀ (m : M) (s₁ s₂ : S), rsmul m (s₁ + s₂) = rsmul m s₁ + rsmul m s₂
  /-- Compatibility with multiplication in `S`. -/
  rsmul_mul : ∀ (m : M) (s₁ s₂ : S), rsmul m (s₁ * s₂) = rsmul (rsmul m s₁) s₂
  /-- Right annihilation by `0 : S`. -/
  rsmul_zero : ∀ (m : M), rsmul m 0 = 0
  /-- Left annihilation of `0 : M`. -/
  zero_rsmul : ∀ (s : S), rsmul 0 s = 0

export RightSemimodule (rsmul add_rsmul rsmul_add rsmul_mul rsmul_zero zero_rsmul)

attribute [local simp] rsmul_zero zero_rsmul

section RightSemimoduleInstances

variable {S : Type*} [NonUnitalSemiring S]

/-- Every non-unital semiring `S` is a right `S`-semimodule under right multiplication. -/
instance NonUnitalSemiring.toRightSemimodule : RightSemimodule S S where
  rsmul a s := a * s
  add_rsmul a b s := add_mul a b s
  rsmul_add a s₁ s₂ := mul_add a s₁ s₂
  rsmul_mul a s₁ s₂ := (mul_assoc a s₁ s₂).symm
  rsmul_zero a := mul_zero a
  zero_rsmul s := zero_mul s

@[simp]
theorem NonUnitalSemiring.rsmul_eq_mul (a s : S) : rsmul a s = a * s :=
  rfl

/-- For any right congruence `ρ` on `S`, the quotient `ρ.Quotient` is a right `S`-semimodule
via `[a]_ρ · s = [a * s]_ρ`. -/
instance RightCon.instRightSemimoduleQuotient (ρ : RightCon S) :
    RightSemimodule S ρ.Quotient where
  rsmul q s := Quotient.liftOn' q (fun a ↦ (↑(a * s) : ρ.Quotient)) fun a b hab ↦
    Quotient.sound (ρ.mul_right s hab)
  add_rsmul q₁ q₂ s := Quotient.inductionOn₂' q₁ q₂ fun a b ↦
    Quotient.sound (by rw [add_mul])
  rsmul_add q s₁ s₂ := Quotient.inductionOn' q fun a ↦
    Quotient.sound (by rw [mul_add])
  rsmul_mul q s₁ s₂ := Quotient.inductionOn' q fun a ↦
    Quotient.sound (by rw [mul_assoc])
  rsmul_zero q := Quotient.inductionOn' q fun a ↦
    Quotient.sound (by rw [mul_zero])
  zero_rsmul s := Quotient.sound (by rw [zero_mul])

@[simp]
theorem RightCon.quotient_rsmul_mk (ρ : RightCon S) (a s : S) :
    rsmul ((a : ρ.Quotient)) s = ((a * s : S) : ρ.Quotient) :=
  rfl

/-- Pull back a right `T`-semimodule along a non-unital semiring homomorphism `f : S →ₙ+* T`. -/
@[instance_reducible]
def RightSemimodule.comap {T M : Type*} [NonUnitalSemiring T] [AddCommMonoid M]
    [RightSemimodule T M] (f : S →ₙ+* T) : RightSemimodule S M where
  rsmul m s := rsmul m (f s)
  add_rsmul m₁ m₂ s := add_rsmul m₁ m₂ (f s)
  rsmul_add m s₁ s₂ := by rw [map_add, rsmul_add]
  rsmul_mul m s₁ s₂ := by rw [map_mul, rsmul_mul]
  rsmul_zero m := by rw [map_zero, rsmul_zero]
  zero_rsmul s := zero_rsmul (f s)

end RightSemimoduleInstances

/-- A subsemimodule of a right `S`-semimodule `M`. -/
structure RightSubsemimodule (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] extends AddSubmonoid M where
  /-- Closure under right scalar multiplication. -/
  rsmul_mem' : ∀ {m : M} (s : S), m ∈ carrier → rsmul m s ∈ carrier

namespace RightSubsemimodule

section Basic

variable {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M]

instance instSetLike : SetLike (RightSubsemimodule S M) M where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by
    cases N₁ with | mk a₁ _ =>
    cases N₂ with | mk a₂ _ =>
    cases a₁ with | mk s₁ _ =>
    cases a₂ with | mk s₂ _ =>
    cases s₁; cases s₂
    congr

@[ext]
theorem ext {N₁ N₂ : RightSubsemimodule S M} (h : ∀ m, m ∈ N₁ ↔ m ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

theorem zero_mem (N : RightSubsemimodule S M) : (0 : M) ∈ N :=
  N.zero_mem'

theorem add_mem (N : RightSubsemimodule S M) {m₁ m₂ : M} (h₁ : m₁ ∈ N) (h₂ : m₂ ∈ N) :
    m₁ + m₂ ∈ N :=
  N.add_mem' h₁ h₂

theorem rsmul_mem (N : RightSubsemimodule S M) {m : M} (s : S) (hm : m ∈ N) : rsmul m s ∈ N :=
  N.rsmul_mem' s hm

instance instBot : Bot (RightSubsemimodule S M) where
  bot :=
    { toAddSubmonoid := ⊥
      rsmul_mem' := fun _ hm ↦ by
        have hm0 : _ = (0 : M) := hm
        rw [hm0, zero_rsmul]
        rfl }

@[simp]
theorem mem_bot {m : M} : m ∈ (⊥ : RightSubsemimodule S M) ↔ m = 0 :=
  Iff.rfl

instance instTop : Top (RightSubsemimodule S M) where
  top :=
    { toAddSubmonoid := ⊤
      rsmul_mem' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (m : M) : m ∈ (⊤ : RightSubsemimodule S M) :=
  trivial

/-- The cyclic subsemimodule `mS = {rsmul m s | s : S}` generated by `m : M`. -/
def cyclic (m : M) : RightSubsemimodule S M where
  carrier := {x : M | ∃ s : S, rsmul m s = x}
  zero_mem' := ⟨0, rsmul_zero m⟩
  add_mem' {x y} := by
    rintro ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
    exact ⟨s₁ + s₂, rsmul_add m s₁ s₂⟩
  rsmul_mem' {x} t := by
    rintro ⟨s, rfl⟩
    exact ⟨s * t, rsmul_mul m s t⟩

@[simp]
theorem mem_cyclic_iff (m x : M) : x ∈ cyclic (S := S) m ↔ ∃ s : S, rsmul m s = x := by
  unfold cyclic
  rfl

end Basic

end RightSubsemimodule

/-- A congruence on a right `S`-semimodule `M`. -/
structure RightSemimoduleCon (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] extends AddCon M where
  /-- Compatibility with right scalar action by `S`. -/
  rsmul' : ∀ {m₁ m₂ : M} (s : S), r m₁ m₂ → r (rsmul m₁ s) (rsmul m₂ s)

namespace RightSemimoduleCon

section Basic

variable {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M]

instance instFunLike : DFunLike (RightSemimoduleCon S M) M (fun _ ↦ M → Prop) where
  coe θ := θ.r
  coe_injective θ₁ θ₂ h := by
    cases θ₁ with | mk a₁ _ =>
    cases θ₂ with | mk a₂ _ =>
    cases a₁ with | mk s₁ _ =>
    cases a₂ with | mk s₂ _ =>
    cases s₁; cases s₂
    congr

@[ext]
theorem ext {θ₁ θ₂ : RightSemimoduleCon S M} (h : ∀ m₁ m₂, θ₁ m₁ m₂ ↔ θ₂ m₁ m₂) : θ₁ = θ₂ :=
  DFunLike.ext _ _ fun a ↦ funext fun b ↦ propext (h a b)

protected theorem refl (θ : RightSemimoduleCon S M) (m : M) : θ m m :=
  θ.iseqv.refl m

protected theorem symm (θ : RightSemimoduleCon S M) {m₁ m₂ : M} (h : θ m₁ m₂) : θ m₂ m₁ :=
  θ.iseqv.symm h

protected theorem trans (θ : RightSemimoduleCon S M) {m₁ m₂ m₃ : M} (h₁ : θ m₁ m₂)
    (h₂ : θ m₂ m₃) : θ m₁ m₃ :=
  θ.iseqv.trans h₁ h₂

theorem add (θ : RightSemimoduleCon S M) {a b c d : M} (hab : θ a b) (hcd : θ c d) :
    θ (a + c) (b + d) :=
  θ.add' hab hcd

theorem rsmul_compat (θ : RightSemimoduleCon S M) {m₁ m₂ : M} (s : S) (h : θ m₁ m₂) :
    θ (rsmul m₁ s) (rsmul m₂ s) :=
  θ.rsmul' s h

instance instBot : Bot (RightSemimoduleCon S M) where
  bot :=
    { toAddCon := ⊥
      rsmul' := fun _ h ↦ congrArg (fun x ↦ rsmul x _) h }

@[simp]
theorem bot_apply (m₁ m₂ : M) : (⊥ : RightSemimoduleCon S M) m₁ m₂ ↔ m₁ = m₂ :=
  Iff.rfl

instance instTop : Top (RightSemimoduleCon S M) where
  top :=
    { toAddCon := ⊤
      rsmul' := fun _ _ ↦ trivial }

@[simp]
theorem top_apply (m₁ m₂ : M) : (⊤ : RightSemimoduleCon S M) m₁ m₂ :=
  trivial

end Basic

end RightSemimoduleCon

/-- A homomorphism of right `S`-semimodules. -/
structure RightSemimoduleHom (S : Type*) (M N : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [AddCommMonoid N] [RightSemimodule S M] [RightSemimodule S N] extends M →+ N where
  /-- Compatibility with right scalar multiplication. -/
  map_rsmul' : ∀ (m : M) (s : S), toFun (rsmul m s) = rsmul (toFun m) s

namespace RightSemimoduleHom

section Basic

variable {S M N : Type*} [NonUnitalSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [RightSemimodule S M] [RightSemimodule S N]

instance instFunLike : DFunLike (RightSemimoduleHom S M N) M (fun _ ↦ N) where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by
    cases f₁ with | mk a₁ _ =>
    cases f₂ with | mk a₂ _ =>
    cases a₁ with | mk z₁ _ =>
    cases a₂ with | mk z₂ _ =>
    cases z₁; cases z₂
    congr

@[ext]
theorem ext {f g : RightSemimoduleHom S M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem map_zero (f : RightSemimoduleHom S M N) : f 0 = 0 :=
  f.toAddMonoidHom.map_zero

@[simp]
theorem map_add (f : RightSemimoduleHom S M N) (m₁ m₂ : M) : f (m₁ + m₂) = f m₁ + f m₂ :=
  f.toAddMonoidHom.map_add m₁ m₂

@[simp]
theorem map_rsmul (f : RightSemimoduleHom S M N) (m : M) (s : S) :
    f (rsmul m s) = rsmul (f m) s :=
  f.map_rsmul' m s

/-- The identity endomorphism on a right `S`-semimodule `M`. -/
def id : RightSemimoduleHom S M M where
  toAddMonoidHom := AddMonoidHom.id M
  map_rsmul' _ _ := rfl

@[simp]
theorem id_apply (m : M) : (id : RightSemimoduleHom S M M) m = m := by
  unfold id
  rfl

/-- Composition of right `S`-semimodule homomorphisms. -/
def comp {P : Type*} [AddCommMonoid P] [RightSemimodule S P] (g : RightSemimoduleHom S N P)
    (f : RightSemimoduleHom S M N) : RightSemimoduleHom S M P where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_rsmul' m s := by
    change g (f (rsmul m s)) = rsmul (g (f m)) s
    simp

@[simp]
theorem comp_apply {P : Type*} [AddCommMonoid P] [RightSemimodule S P]
    (g : RightSemimoduleHom S N P) (f : RightSemimoduleHom S M N) (m : M) :
    g.comp f m = g (f m) := by
  unfold comp
  rfl

end Basic

end RightSemimoduleHom

/-- An isomorphism of right `S`-semimodules. -/
structure RightSemimoduleEquiv (S : Type*) (M N : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [AddCommMonoid N] [RightSemimodule S M] [RightSemimodule S N] extends M ≃+ N where
  /-- Compatibility with right scalar multiplication. -/
  map_rsmul' : ∀ (m : M) (s : S), toFun (rsmul m s) = rsmul (toFun m) s

namespace RightSemimoduleEquiv

section Basic

variable {S M N : Type*} [NonUnitalSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [RightSemimodule S M] [RightSemimodule S N]

instance instEquivLike : EquivLike (RightSemimoduleEquiv S M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk a₁ _ =>
    cases e₂ with | mk a₂ _ =>
    cases a₁ with | mk q₁ _ =>
    cases a₂ with | mk q₂ _ =>
    cases q₁; cases q₂
    congr

@[simp]
theorem map_zero (e : RightSemimoduleEquiv S M N) : e 0 = 0 :=
  e.toAddEquiv.map_zero

@[simp]
theorem map_add (e : RightSemimoduleEquiv S M N) (m₁ m₂ : M) : e (m₁ + m₂) = e m₁ + e m₂ :=
  e.toAddEquiv.map_add m₁ m₂

@[simp]
theorem map_rsmul (e : RightSemimoduleEquiv S M N) (m : M) (s : S) :
    e (rsmul m s) = rsmul (e m) s :=
  e.map_rsmul' m s

/-- The inverse of a right `S`-semimodule isomorphism. -/
def symm (e : RightSemimoduleEquiv S M N) : RightSemimoduleEquiv S N M where
  toAddEquiv := e.toAddEquiv.symm
  map_rsmul' n s := by
    apply e.injective
    have h1 : e.toAddEquiv (e.toAddEquiv.symm (rsmul n s)) = rsmul n s :=
      e.toAddEquiv.apply_symm_apply (rsmul n s)
    have h2 : e.toAddEquiv (e.toAddEquiv.symm n) = n :=
      e.toAddEquiv.apply_symm_apply n
    calc
      e.toAddEquiv (e.toAddEquiv.symm (rsmul n s)) = rsmul n s := h1
      _ = rsmul (e.toAddEquiv (e.toAddEquiv.symm n)) s := by rw [h2]
      _ = e.toAddEquiv (rsmul (e.toAddEquiv.symm n) s) :=
        (e.map_rsmul (e.toAddEquiv.symm n) s).symm

@[simp]
theorem symm_apply_apply (e : RightSemimoduleEquiv S M N) (m : M) : e.symm (e m) = m :=
  e.left_inv m

@[simp]
theorem apply_symm_apply (e : RightSemimoduleEquiv S M N) (n : N) : e (e.symm n) = n :=
  e.right_inv n

end Basic

end RightSemimoduleEquiv

/-- The endomorphism semiring `End_S(M)` of a right `S`-semimodule `M`. -/
abbrev RightSemimoduleEnd (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] : Type _ :=
  RightSemimoduleHom S M M

namespace RightSemimoduleEnd

section SemiringInstance

variable {S M : Type*} [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M]

instance instZero : Zero (RightSemimoduleEnd S M) where
  zero :=
    { toAddMonoidHom := 0
      map_rsmul' := fun _ _ ↦ by simp }

@[simp]
theorem zero_apply (m : M) : (0 : RightSemimoduleEnd S M) m = 0 :=
  rfl

instance instOne : One (RightSemimoduleEnd S M) where
  one := RightSemimoduleHom.id

@[simp]
theorem one_apply (m : M) : (1 : RightSemimoduleEnd S M) m = m :=
  RightSemimoduleHom.id_apply m

instance instAdd : Add (RightSemimoduleEnd S M) where
  add f g :=
    { toAddMonoidHom := f.toAddMonoidHom + g.toAddMonoidHom
      map_rsmul' := fun m s ↦ by
        change f (rsmul m s) + g (rsmul m s) = rsmul (f m + g m) s
        simp [add_rsmul] }

@[simp]
theorem add_apply (f g : RightSemimoduleEnd S M) (m : M) : (f + g) m = f m + g m :=
  rfl

instance instMul : Mul (RightSemimoduleEnd S M) where
  mul f g := f.comp g

@[simp]
theorem mul_apply (f g : RightSemimoduleEnd S M) (m : M) : (f * g) m = f (g m) :=
  RightSemimoduleHom.comp_apply f g m

instance instNatCast : NatCast (RightSemimoduleEnd S M) where
  natCast n :=
    { toAddMonoidHom :=
        { toFun := fun m ↦ n • m
          map_zero' := nsmul_zero n
          map_add' := fun m₁ m₂ ↦ nsmul_add m₁ m₂ n }
      map_rsmul' := fun m s ↦ by
        induction n with
        | zero => simp
        | succ k ih => simp [succ_nsmul, add_rsmul, ih] }

@[simp]
theorem natCast_apply (n : ℕ) (m : M) : (n : RightSemimoduleEnd S M) m = n • m :=
  rfl

instance instSemiring : Semiring (RightSemimoduleEnd S M) where
  add_assoc _ _ _ := RightSemimoduleHom.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := RightSemimoduleHom.ext fun _ ↦ zero_add _
  add_zero _ := RightSemimoduleHom.ext fun _ ↦ add_zero _
  nsmul n f :=
    { toAddMonoidHom :=
        { toFun := fun m ↦ n • f m
          map_zero' := by simp
          map_add' := fun m₁ m₂ ↦ by rw [f.map_add, nsmul_add] }
      map_rsmul' := fun m s ↦ by
        change n • f (rsmul m s) = rsmul (n • f m) s
        induction n with
        | zero => simp
        | succ k ih =>
            dsimp only at ih
            rw [succ_nsmul, succ_nsmul, add_rsmul, ih, f.map_rsmul] }
  nsmul_zero _ := RightSemimoduleHom.ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := RightSemimoduleHom.ext fun _ ↦ succ_nsmul _ _
  add_comm _ _ := RightSemimoduleHom.ext fun _ ↦ add_comm _ _
  left_distrib f g h := RightSemimoduleHom.ext fun m ↦ by
    change f (g m + h m) = f (g m) + f (h m)
    exact f.map_add (g m) (h m)
  right_distrib f g h := RightSemimoduleHom.ext fun m ↦ by
    change (f + g) (h m) = f (h m) + g (h m)
    rfl
  zero_mul _ := RightSemimoduleHom.ext fun _ ↦ RightSemimoduleHom.comp_apply _ _ _
  mul_zero f := RightSemimoduleHom.ext fun _ ↦ by
    change f 0 = 0
    exact f.map_zero
  mul_assoc _ _ _ := RightSemimoduleHom.ext fun _ ↦ by simp only [mul_apply]
  one_mul f := RightSemimoduleHom.ext fun m ↦ by
    rw [mul_apply, one_apply]
  mul_one f := RightSemimoduleHom.ext fun m ↦ by
    rw [mul_apply, one_apply]
  natCast_zero := RightSemimoduleHom.ext fun _ ↦ zero_nsmul _
  natCast_succ n := RightSemimoduleHom.ext fun m ↦ by
    rw [natCast_apply, add_apply, natCast_apply, one_apply, succ_nsmul]

end SemiringInstance

end RightSemimoduleEnd

/-! ### Minimal and simple semimodules, annihilators, and Jacobson radicals -/

/-- A right `S`-semimodule `M` is minimal if `M * S ≠ 0` and its only subsemimodules are `⊥`
and `⊤` (`main.tex` Definition 2.1(i)). -/
def IsMinimalSemimodule (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] : Prop :=
  (∃ (m : M) (s : S), rsmul m s ≠ 0) ∧
    ∀ N : RightSubsemimodule S M, N = ⊥ ∨ N = ⊤

theorem isMinimalSemimodule_def (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] :
    IsMinimalSemimodule S M ↔
      (∃ (m : M) (s : S), rsmul m s ≠ 0) ∧ ∀ N : RightSubsemimodule S M, N = ⊥ ∨ N = ⊤ := by
  unfold IsMinimalSemimodule
  rfl

/-- A right `S`-semimodule `M` is simple if it is minimal and its only semimodule congruences are
`⊥` and `⊤` (`main.tex` Definition 2.1(ii)). -/
def IsSimpleSemimodule (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] : Prop :=
  IsMinimalSemimodule S M ∧ ∀ θ : RightSemimoduleCon S M, θ = ⊥ ∨ θ = ⊤

theorem isSimpleSemimodule_def (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] :
    IsSimpleSemimodule S M ↔
      IsMinimalSemimodule S M ∧ ∀ θ : RightSemimoduleCon S M, θ = ⊥ ∨ θ = ⊤ := by
  unfold IsSimpleSemimodule
  rfl

theorem IsSimpleSemimodule.isMinimal {S : Type*} {M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (h : IsSimpleSemimodule S M) :
    IsMinimalSemimodule S M :=
  h.1

/-- The annihilator `ann_S(M) = {(s₁, s₂) ∈ S × S | ∀ m ∈ M, m · s₁ = m · s₂}`, which is a
two-sided congruence on `S`. -/
def ann (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] : RingCon S where
  r s₁ s₂ := ∀ m : M, rsmul m s₁ = rsmul m s₂
  iseqv :=
    ⟨fun _ _ ↦ rfl,
     fun h m ↦ (h m).symm,
     fun h₁ h₂ m ↦ (h₁ m).trans (h₂ m)⟩
  add' h₁ h₂ m := by
    simp [rsmul_add, h₁ m, h₂ m]
  mul' h₁ h₂ m := by
    simp [rsmul_mul, h₁ m, h₂ _]

@[simp]
theorem ann_apply {S : Type*} {M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] (s₁ s₂ : S) :
    ann S M s₁ s₂ ↔ ∀ m : M, rsmul m s₁ = rsmul m s₂ := by
  unfold ann
  rfl

/-- A right `S`-semimodule `M` is faithful if `ann_S(M) = Δ_S`. -/
def IsFaithfulSemimodule (S : Type*) (M : Type*) [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] : Prop :=
  ann S M = ⊥

@[simp]
theorem isFaithfulSemimodule_iff {S : Type*} {M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] :
    IsFaithfulSemimodule S M ↔ ∀ s₁ s₂ : S, (∀ m : M, rsmul m s₁ = rsmul m s₂) → s₁ = s₂ := by
  unfold IsFaithfulSemimodule
  rw [RingCon.ext_iff]
  simp only [ann_apply, RingCon.coe_bot]
  exact ⟨fun h s₁ s₂ hm ↦ (h s₁ s₂).mp hm, fun h s₁ s₂ ↦ ⟨h s₁ s₂, fun heq ↦ heq ▸ fun _ ↦ rfl⟩⟩

/-- The point annihilator right congruence `δ_m = {(a, b) ∈ S × S | m · a = m · b}` of `m ∈ M`. -/
def pointRightCon (S : Type*) {M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] (m : M) : RightCon S where
  r a b := rsmul m a = rsmul m b
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  add' h₁ h₂ := by simp [rsmul_add, h₁, h₂]
  mul_right' c h := by simp [rsmul_mul, h]

@[simp]
theorem pointRightCon_apply {S : Type*} {M : Type*} [NonUnitalSemiring S] [AddCommMonoid M]
    [RightSemimodule S M] (m : M) (a b : S) :
    pointRightCon S m a b ↔ rsmul m a = rsmul m b := by
  unfold pointRightCon
  rfl

/-- The Jacobson `m`-radical `rad_m(S)` of a non-unital semiring `S`, defined as the intersection
of `ann_S(M)` over all minimal right `S`-semimodules `M` (`main.tex` Definition 3.1(i)). -/
def radM (S : Type u) [NonUnitalSemiring S] : RingCon S :=
  ⨅ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M) (_ : IsMinimalSemimodule S M),
    ann S M

theorem radM_def (S : Type u) [NonUnitalSemiring S] :
    radM S =
      ⨅ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M)
        (_ : IsMinimalSemimodule S M), ann S M := by
  unfold radM
  rfl

@[simp]
theorem radM_apply {S : Type u} [NonUnitalSemiring S] (a b : S) :
    radM S a b ↔
      ∀ (M : Type u) [AddCommMonoid M] [RightSemimodule S M],
        IsMinimalSemimodule S M → ann S M a b := by
  rw [radM_def]
  simp [RingCon.coe_iInf]

/-- The Jacobson `s`-radical `rad_s(S)` of a non-unital semiring `S`, defined as the intersection
of `ann_S(M)` over all simple right `S`-semimodules `M` (`main.tex` Definition 3.1(ii)). -/
def radS (S : Type u) [NonUnitalSemiring S] : RingCon S :=
  ⨅ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M) (_ : IsSimpleSemimodule S M),
    ann S M

theorem radS_def (S : Type u) [NonUnitalSemiring S] :
    radS S =
      ⨅ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M)
        (_ : IsSimpleSemimodule S M), ann S M := by
  unfold radS
  rfl

@[simp]
theorem radS_apply {S : Type u} [NonUnitalSemiring S] (a b : S) :
    radS S a b ↔
      ∀ (M : Type u) [AddCommMonoid M] [RightSemimodule S M],
        IsSimpleSemimodule S M → ann S M a b := by
  rw [radS_def]
  simp [RingCon.coe_iInf]

theorem radM_le_radS (S : Type u) [NonUnitalSemiring S] : radM S ≤ radS S := by
  intro a b hab
  rw [radS_apply]
  intro M _ _ hM
  exact (radM_apply a b).mp hab M hM.isMinimal

/-! ### Semisimplicity, primitivity, subdirect products, and canonical examples -/

/-- A non-unital semiring `S` is `m`-semisimple if `rad_m(S) = Δ_S`. -/
def IsMSemisimple (S : Type u) [NonUnitalSemiring S] : Prop :=
  radM S = ⊥

@[simp]
theorem isMSemisimple_iff {S : Type u} [NonUnitalSemiring S] : IsMSemisimple S ↔ radM S = ⊥ :=
  Iff.rfl

/-- A non-unital semiring `S` is `s`-semisimple if `rad_s(S) = Δ_S`. -/
def IsSSemisimple (S : Type u) [NonUnitalSemiring S] : Prop :=
  radS S = ⊥

@[simp]
theorem isSSemisimple_iff {S : Type u} [NonUnitalSemiring S] : IsSSemisimple S ↔ radS S = ⊥ :=
  Iff.rfl

/-- A non-unital semiring `S` is `m`-primitive if it admits a faithful minimal right
`S`-semimodule (`main.tex` Definition 4.1(i)). -/
def IsMPrimitive (S : Type u) [NonUnitalSemiring S] : Prop :=
  ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
    IsMinimalSemimodule S M ∧ IsFaithfulSemimodule S M

theorem isMPrimitive_def (S : Type u) [NonUnitalSemiring S] :
    IsMPrimitive S ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
        IsMinimalSemimodule S M ∧ IsFaithfulSemimodule S M :=
  Iff.rfl

/-- A non-unital semiring `S` is `s`-primitive if it admits a faithful simple right
`S`-semimodule (`main.tex` Definition 4.1(ii)). -/
def IsSPrimitive (S : Type u) [NonUnitalSemiring S] : Prop :=
  ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
    IsSimpleSemimodule S M ∧ IsFaithfulSemimodule S M

theorem isSPrimitive_def (S : Type u) [NonUnitalSemiring S] :
    IsSPrimitive S ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
        IsSimpleSemimodule S M ∧ IsFaithfulSemimodule S M :=
  Iff.rfl

/-- A non-unital semiring `S` is congruence-simple if `⊥ ≠ ⊤` and its only two-sided
congruences are `⊥` and `⊤`. -/
def IsCongruenceSimple (S : Type*) [NonUnitalSemiring S] : Prop :=
  Nontrivial S ∧ ∀ c : RingCon S, c = ⊥ ∨ c = ⊤

theorem isCongruenceSimple_def (S : Type*) [NonUnitalSemiring S] :
    IsCongruenceSimple S ↔ Nontrivial S ∧ ∀ c : RingCon S, c = ⊥ ∨ c = ⊤ :=
  Iff.rfl

/-- A non-unital semiring `S` is a subdirect product of a family `F : ι → Type*` of non-unital
semirings if there is an injective homomorphism `φ : S →ₙ+* ∀ i, F i` whose coordinate projections
`s ↦ φ s i` are all surjective (`main.tex` Section 4, line 494). -/
def IsSubdirectProduct {ι : Type*} (S : Type*) [NonUnitalSemiring S]
    (F : ι → Type*) [∀ i, NonUnitalSemiring (F i)] : Prop :=
  ∃ φ : S →ₙ+* (∀ i, F i),
    Function.Injective φ ∧ ∀ i, Function.Surjective (fun s ↦ φ s i)

theorem isSubdirectProduct_def {ι : Type*} (S : Type*) [NonUnitalSemiring S]
    (F : ι → Type*) [∀ i, NonUnitalSemiring (F i)] :
    IsSubdirectProduct S F ↔
      ∃ φ : S →ₙ+* (∀ i, F i),
        Function.Injective φ ∧ ∀ i, Function.Surjective (fun s ↦ φ s i) :=
  Iff.rfl

/-- A subsemiring `T` of `End_D(M)` is 1-fold transitive if for every nonzero `m ∈ M` and every
`n ∈ M`, there exists `α ∈ T` such that `α m = n` (`main.tex` Section 4, line 525). -/
def IsOneFoldTransitive (D : Type*) (M : Type*) [DivisionSemiring D] [AddCommMonoid M]
    [RightSemimodule D M] (T : Subsemiring (RightSemimoduleEnd D M)) : Prop :=
  ∀ ⦃m : M⦄, m ≠ 0 → ∀ n : M, ∃ α ∈ T, α m = n

theorem isOneFoldTransitive_def (D : Type*) (M : Type*) [DivisionSemiring D] [AddCommMonoid M]
    [RightSemimodule D M] (T : Subsemiring (RightSemimoduleEnd D M)) :
    IsOneFoldTransitive D M T ↔ ∀ ⦃m : M⦄, m ≠ 0 → ∀ n : M, ∃ α ∈ T, α m = n :=
  Iff.rfl

/-- The two-element Boolean semifield `𝔹`, realized canonically as `MaxTropical (WithBot Unit)`. -/
abbrev BooleanSemifield : Type :=
  MaxTropical (WithBot Unit)

/-- The max-plus semifield `ℝ_max`, realized canonically as `MaxTropical (WithBot ℝ)`. -/
abbrev MaxPlusSemifield : Type :=
  MaxTropical (WithBot ℝ)

end

end Papers.arxiv_2306_16417
