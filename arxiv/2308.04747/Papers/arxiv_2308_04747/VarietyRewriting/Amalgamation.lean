module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04747.VarietyRewriting.Basic

import Mathlib.Logic.Small.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Amalgamated Term Rewriting, Quotient Presentation, and Unique Normal Forms

This module formalizes the amalgamated reduction system and normal-form theorem for amalgamated free
products from Section 2 of Guram Samsonadze and Dali Zangurashvili, *Descent in the dual category
of ternary rings* (`arXiv:2308.04747v1`), under standard Lean axioms: the amalgamated generator
set `AmalgUnion m`, the literal reduction relation `LitAmalgStep` and constant-normalized reduction
relation `AmalgStep`, the quotient isomorphism `(amalgStepCongruence R m).Quotient ≃[L]
amalgFreeProd m`, termination and confluence of `AmalgStep`, existence and uniqueness of normal
forms (`existsUnique_amalgNormalForm`), and functoriality / injectivity of induced amalgamated maps
(`amalgNormalForm_amalgMap`, `amalgMap_injective`, `mem_range_amalgMap_iff_varFinset_subset`).

## Main declarations

- `Papers.«arxiv-2308.04747».AmalgUnion`, `Papers.«arxiv-2308.04747».LitAmalgStep`,
  `Papers.«arxiv-2308.04747».not_symmetric_reflTransGen_of_isTerminating`.
- `Papers.«arxiv-2308.04747».normVar`, `Papers.«arxiv-2308.04747».atomOf`,
  `Papers.«arxiv-2308.04747».AmalgStep`, `Papers.«arxiv-2308.04747».amalgStepQuotientEquiv`.
- `Papers.«arxiv-2308.04747».isTerminating_amalgStep`,
  `Papers.«arxiv-2308.04747».isNormalForm_atomOf`,
  `Papers.«arxiv-2308.04747».isConfluent_amalgStep`,
  `Papers.«arxiv-2308.04747».existsUnique_amalgNormalForm`,
  `Papers.«arxiv-2308.04747».amalgNormalForm`.
- `Papers.«arxiv-2308.04747».amalgNormalForm_amalgMap`,
  `Papers.«arxiv-2308.04747».amalgMap_injective`,
  `Papers.«arxiv-2308.04747».mem_range_amalgMap_iff_varFinset_subset`.

## Source correspondence

- `main.tex`, lines 144–158.

## Formalization notes

In `main.tex`, lines 141–150 (`arXiv:2308.04747v1`):
1. Allowing `0`-ary `(C1)` steps from nullary symbols `c ∈ F_0` to algebra constants `c_B` prevents
   `(C)` rules containing `c` from firing across distinct factors (`LitAmalgStep`); unique normal
   forms require normalizing `Set.range ν_B` to syntactic constants via `(C0)` with `(C1)`
   restricted to arity `n ≥ 1` when `ν_B : L.Constants → B` is injective, and collapsing to the
   unique element in the `Subsingleton` case `¬ Function.Injective ν_B` (`AmalgStep`).
2. Line 150 writes "reflexive transitive closure" of `⇝` for the quotient presenting the
   amalgamated free product; since any nonempty terminating relation has non-symmetric
   `Relation.ReflTransGen` (`not_symmetric_reflTransGen_of_isTerminating`), `Relation.EqvGen` is
   required.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u w

/-! ### Amalgamated Rewriting, Quotient Presentation, and Unique Normal Forms -/

section AmalgamatedRewriting

variable {L : FirstOrder.Language.{u, 0}}

section AmalgUnionCarrier

variable {K : Set (Bundled.{max u w} L.Structure)} {I : Type*} {B : VarietyAlg K}
  {A : I → VarietyAlg K}

/-- Generator relation identifying `.inl b` with `.inr ⟨i, m i b⟩` in `B ⊕ Σ i, A i`. -/
def AmalgGlueRel (m : ∀ i, B ⟶ A i) : (B ⊕ Σ i : I, A i) → (B ⊕ Σ i : I, A i) → Prop :=
  fun x y ↦ ∃ (i : I) (b : B), x = .inl b ∧ y = .inr ⟨i, m i b⟩

/-- Amalgamated union `B ∪_B ∐_i A_i` of the carriers of `B` and `A i` along `m`. -/
def AmalgUnion (m : ∀ i, B ⟶ A i) : Type _ := Quot (AmalgGlueRel m)
/-- Canonical map `B → AmalgUnion m`. -/
def amalgInB (m : ∀ i, B ⟶ A i) (b : B) : AmalgUnion m := Quot.mk _ (.inl b)
/-- Canonical map `A i → AmalgUnion m`. -/
def amalgIn (m : ∀ i, B ⟶ A i) (i : I) (a : A i) : AmalgUnion m := Quot.mk _ (.inr ⟨i, a⟩)
/-- Identification `amalgIn m i (m i b) = amalgInB m b` in `AmalgUnion m`. -/
@[simp, grind =] theorem amalgIn_m (m : ∀ i, B ⟶ A i) (i : I) (b : B) :
    amalgIn m i (m i b) = amalgInB m b := (Quot.sound ⟨i, b, rfl, rfl⟩).symm

private def AmalgUnionEqv (m : ∀ i, B ⟶ A i) : (B ⊕ Σ i : I, A i) → (B ⊕ Σ i : I, A i) → Prop
  | .inl b₁, .inl b₂ => b₁ = b₂
  | .inl b, .inr p => m p.1 b = p.2
  | .inr p, .inl b => m p.1 b = p.2
  | .inr p₁, .inr p₂ => p₁ = p₂ ∨ ∃ b : B, m p₁.1 b = p₁.2 ∧ m p₂.1 b = p₂.2

private theorem amalgUnionEqv_equivalence {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i)) : Equivalence (AmalgUnionEqv m) where
  refl x := by rcases x with _ | _ <;> simp [AmalgUnionEqv]
  symm {x y} h := by
    rcases x with b₁ | p₁ <;> rcases y with b₂ | p₂
    · exact h.symm
    · exact h
    · exact h
    · rcases h with rfl | ⟨b, h₁, h₂⟩
      exacts [Or.inl rfl, Or.inr ⟨b, h₂, h₁⟩]
  trans {x y z} h₁ h₂ := by
    rcases x with b₁ | p₁ <;> rcases y with b₂ | p₂ <;> rcases z with b₃ | p₃
    · exact h₁.trans h₂
    · exact h₁ ▸ h₂
    · exact hm p₂.1 (h₁.trans h₂.symm)
    · rcases h₂ with rfl | ⟨b, hb₂, hb₃⟩
      · exact h₁
      · exact hm p₂.1 (h₁.trans hb₂.symm) ▸ hb₃
    · exact h₂ ▸ h₁
    · exact Or.inr ⟨b₂, h₁, h₂⟩
    · rcases h₁ with rfl | ⟨b, hb₁, hb₂⟩
      · exact h₂
      · exact hm p₂.1 (hb₂.trans h₂.symm) ▸ hb₁
    · rcases h₁ with rfl | ⟨b, hb₁, hb₂⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨b', hb₂', hb₃⟩
        · exact Or.inr ⟨b, hb₁, hb₂⟩
        · exact Or.inr ⟨b, hb₁, hm p₂.1 (hb₂.trans hb₂'.symm) ▸ hb₃⟩

private theorem quot_amalgGlueRel_eq_iff {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    {x y : B ⊕ Σ i : I, A i} :
    Quot.mk (AmalgGlueRel m) x = Quot.mk (AmalgGlueRel m) y ↔ AmalgUnionEqv m x y := by
  have heqv := amalgUnionEqv_equivalence hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let relLift : AmalgUnion m → AmalgUnion m → Prop :=
      Quot.lift (fun a ↦ Quot.lift (fun b ↦ AmalgUnionEqv m a b)
        fun b₁ b₂ ⟨j, b₀, hb₁, hb₂⟩ ↦ propext <| by
          subst hb₁ hb₂; exact ⟨fun h₁ ↦ heqv.trans h₁ (by simp [AmalgUnionEqv]),
            fun h₁ ↦ heqv.trans h₁ (by simp [AmalgUnionEqv])⟩)
        fun a₁ a₂ ⟨i, b₀, ha₁, ha₂⟩ ↦ funext fun q ↦ Quot.inductionOn q fun c ↦ propext <| by
          subst ha₁ ha₂; exact ⟨fun h₁ ↦ heqv.trans (by simp [AmalgUnionEqv]) h₁,
            fun h₁ ↦ heqv.trans (by simp [AmalgUnionEqv]) h₁⟩
    change relLift (Quot.mk _ x) (Quot.mk _ y)
    rw [← h]; exact heqv.refl x
  · rcases x with b₁ | ⟨i, a₁⟩ <;> rcases y with b₂ | ⟨j, a₂⟩
    · exact congrArg _ (congrArg Sum.inl h)
    · exact Quot.sound ⟨j, b₁, rfl, congrArg Sum.inr (congrArg (Sigma.mk j) h.symm)⟩
    · exact (Quot.sound ⟨i, b₂, rfl, congrArg Sum.inr (congrArg (Sigma.mk i) h.symm)⟩).symm
    · rcases h with h | ⟨b, ha₁, ha₂⟩
      · exact congrArg _ (congrArg Sum.inr h)
      · exact (Quot.sound ⟨i, b, rfl, congrArg Sum.inr (congrArg (Sigma.mk i) ha₁.symm)⟩).symm.trans
          (Quot.sound ⟨j, b, rfl, congrArg Sum.inr (congrArg (Sigma.mk j) ha₂.symm)⟩)

/-- When all `m i` are injective, `amalgInB m` is injective. -/
theorem amalgInB_injective {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) :
    Function.Injective (amalgInB m) := fun _ _ h ↦ (quot_amalgGlueRel_eq_iff hm).mp h

/-- When all `m i` are injective, every `amalgIn m i` is injective. -/
theorem amalgIn_injective {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i)) (i : I) :
    Function.Injective (amalgIn m i) := fun a₁ a₂ h ↦ by
  rcases (quot_amalgGlueRel_eq_iff hm).mp h with heq | ⟨_, ha₁, ha₂⟩
  · exact eq_of_heq (Sigma.mk.inj heq).2
  · exact ha₁.symm.trans ha₂

/-- When all `m i` are injective, `amalgIn m i a = amalgInB m b` iff `m i b = a`. -/
theorem amalgIn_eq_amalgInB_iff {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    {i : I} {a : A i} {b : B} : amalgIn m i a = amalgInB m b ↔ m i b = a :=
  quot_amalgGlueRel_eq_iff hm

/-- When all `m i` are injective and `i ≠ j`, `amalgIn m i a = amalgIn m j a'` iff they come from a
common `b : B`. -/
theorem amalgIn_eq_amalgIn_iff_of_ne {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    {i j : I} (hij : i ≠ j) {a : A i} {a' : A j} :
    amalgIn m i a = amalgIn m j a' ↔ ∃ b : B, m i b = a ∧ m j b = a' :=
  (quot_amalgGlueRel_eq_iff hm).trans
    ⟨fun h ↦ h.resolve_left fun hp ↦ hij (Sigma.mk.inj hp).1, Or.inr⟩

/-- Over nonempty `I`, every element of `AmalgUnion m` lies in `Set.range (amalgIn m i)` for some
`i : I`. -/
theorem exists_amalgIn [Nonempty I] (m : ∀ i, B ⟶ A i) (x : AmalgUnion m) :
    ∃ (i : I) (a : A i), amalgIn m i a = x := by
  refine Quot.inductionOn x fun s ↦ ?_
  rcases s with b | ⟨i, a⟩
  · exact ⟨Classical.arbitrary I, m (Classical.arbitrary I) b, amalgIn_m m _ b⟩
  · exact ⟨i, a, rfl⟩

/-- Literal amalgamated reduction relation from `main.tex`
(lines 145–149), allowing `0`-ary `(C1)` steps from constants `c ∈ F_0` to `amalgInB m (c : B)`. -/
inductive LitAmalgStep (R : Set (L.Term ℕ × L.Term ℕ)) (m : ∀ i, B ⟶ A i) :
    L.Term (AmalgUnion m) → L.Term (AmalgUnion m) → Prop
  /-- `(C)` Root application of `(l, r) ∈ R` under substitution `σ`. -/
  | trsRoot {l r : L.Term ℕ} (hlr : (l, r) ∈ R) (σ : ℕ → L.Term (AmalgUnion m)) :
      LitAmalgStep R m (l.subst σ) (r.subst σ)
  /-- `(C1)` Unrestricted factor operation evaluation (including `n = 0`). -/
  | opEval {n : ℕ} (f : L.Functions n) (i : I) (a : Fin n → A i) :
      LitAmalgStep R m (.func f fun k ↦ .var (amalgIn m i (a k)))
        (.var (amalgIn m i (Structure.funMap f a)))
  /-- Context compatibility in the `k`-th argument of `Term.func f`. -/
  | cong {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term (AmalgUnion m)) (k : Fin n)
      {s' : L.Term (AmalgUnion m)} :
      LitAmalgStep R m (ts k) s' →
        LitAmalgStep R m (.func f ts) (.func f (Function.update ts k s'))

/-- In `LitAmalgStep`, every syntactic constant `c.term` steps to `.var (amalgInB m (c : B))`
whenever `I` is nonempty. -/
theorem litAmalgStep_const {R : Set (L.Term ℕ × L.Term ℕ)} (m : ∀ i, B ⟶ A i) (i : I)
    (c : L.Constants) : LitAmalgStep R m c.term (.var (amalgInB m (c : B))) := by
  have hc : (m i (c : B) : A i) = (c : A i) := HomClass.map_constants (m i) c
  have h0 : (c.term : L.Term (AmalgUnion m)) =
      .func c (fun k : Fin 0 ↦ .var (amalgIn m i (finZeroElim (α := fun _ ↦ A i) k))) :=
    congrArg (Term.func c) (funext finZeroElim)
  rw [h0, ← amalgIn_m m i (c : B), hc]
  exact .opEval c i finZeroElim

/-- Any terminating relation `r` admitting at least one step `r x y` has a non-symmetric reflexive
transitive closure `Relation.ReflTransGen r`. -/
theorem not_symmetric_reflTransGen_of_isTerminating {α : Type*} {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hne : ∃ x y, r x y) :
    ¬ Std.Symm (Relation.ReflTransGen r) := by
  intro ⟨hsym⟩
  obtain ⟨x, y, hxy⟩ := hne
  have hyx : Relation.ReflTransGen r y x := hsym _ _ (.single hxy)
  have hflip : ∀ {u v}, Relation.ReflTransGen r u v → u = v ∨ Relation.TransGen (flip r) v u := by
    intro u v huv; induction huv with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | htr
      exacts [Or.inr (.single hbc), Or.inr (.head hbc htr)]
  have hloop : Relation.TransGen (flip r) x x := by
    rcases hflip hyx with rfl | htr
    exacts [.single hxy, htr.tail hxy]
  exact (WellFounded.irrefl hterm.transGen).irrefl x hloop

/-- Normalize an element `x : AmalgUnion m` to `c.term` if `x = amalgInB m (c : B)` for some
constant `c : L.Constants`, and `.var x` otherwise. -/
noncomputable def normVar (m : ∀ i, B ⟶ A i) (x : AmalgUnion m) : L.Term (AmalgUnion m) :=
  @dite _ (∃ c : L.Constants, amalgInB m (c : B) = x) (Classical.propDecidable _)
    (fun h ↦ h.choose.term) (fun _ ↦ .var x)

/-- Canonical atomic term representing `a : A i` in `L.Term (AmalgUnion m)`: `c.term` when
`amalgIn m i a = amalgInB m (c : B)`, and `.var (amalgIn m i a)` otherwise. -/
noncomputable def atomOf (m : ∀ i, B ⟶ A i) (i : I) (a : A i) : L.Term (AmalgUnion m) :=
  normVar m (amalgIn m i a)

/-- Definitional expansion of `atomOf`. -/
theorem atomOf_def (m : ∀ i, B ⟶ A i) (i : I) (a : A i) :
    atomOf m i a = normVar m (amalgIn m i a) := rfl

/-- `termSize (normVar m x)` is always `1`. -/
@[simp] theorem termSize_normVar (m : ∀ i, B ⟶ A i) (x : AmalgUnion m) :
    termSize (normVar m x) = 1 := by
  dsimp only [normVar]; split_ifs <;> simp

/-- `termSize (atomOf m i a)` is always `1`. -/
@[simp] theorem termSize_atomOf (m : ∀ i, B ⟶ A i) (i : I) (a : A i) :
    termSize (atomOf m i a) = 1 := termSize_normVar m _

/-- When all `m i` and `c ↦ (c : B)` are injective, `normVar m (amalgInB m (c : B)) = c.term`. -/
theorem normVar_amalgInB_const {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (c : L.Constants) :
    normVar m (amalgInB m (c : B)) = c.term := by
  dsimp only [normVar]; split_ifs with h
  · exact congrArg Constants.term (hν (amalgInB_injective hm h.choose_spec))
  · exact absurd ⟨c, rfl⟩ h

/-- When all `m i` and `c ↦ (c : B)` are injective, `atomOf m i (c : A i) = c.term`. -/
theorem atomOf_const {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (i : I) (c : L.Constants) :
    atomOf m i (c : A i) = c.term := by
  have hc : (c : A i) = m i (c : B) := (HomClass.map_constants (m i) c).symm
  rw [atomOf, hc, amalgIn_m, normVar_amalgInB_const hm hν]

/-- When `x` is not in the image of `L.Constants`, `normVar m x = .var x`. -/
theorem normVar_of_not_exists_const (m : ∀ i, B ⟶ A i) (x : AmalgUnion m)
    (hx : ¬ ∃ c : L.Constants, amalgInB m (c : B) = x) : normVar m x = .var x := by
  dsimp only [normVar]; exact dite_eq_right_of_eq_false (eq_false hx)

/-- When `amalgIn m i a` is not in the image of `L.Constants`, `atomOf m i a = .var _`. -/
theorem atomOf_of_not_exists_const (m : ∀ i, B ⟶ A i) (i : I) (a : A i)
    (ha : ¬ ∃ c : L.Constants, amalgInB m (c : B) = amalgIn m i a) :
    atomOf m i a = .var (amalgIn m i a) := normVar_of_not_exists_const m _ ha

/-- When all `m i` and `c ↦ (c : B)` are injective, `normVar m` is injective. -/
theorem normVar_injective {m : ∀ i, B ⟶ A i} (_hm : ∀ i, Function.Injective (m i))
    (_hν : Function.Injective (fun c : L.Constants ↦ (c : B))) :
    Function.Injective (normVar m) := by
  intro x₁ x₂ h
  dsimp only [normVar] at h
  split_ifs at h with h₁ h₂ h₂
  · simp only [Constants.term, Term.func.injEq] at h
    rw [← h₁.choose_spec, ← h₂.choose_spec, eq_of_heq h.2.1]
  · simp [Constants.term] at h
  · simp [Constants.term] at h
  · exact Term.var.inj h

/-- When all `m i` and `c ↦ (c : B)` are injective, `atomOf m i a = atomOf m j a'` iff
`amalgIn m i a = amalgIn m j a'`. -/
theorem atomOf_eq_atomOf_iff {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) {i j : I} {a : A i} {a' : A j} :
    atomOf m i a = atomOf m j a' ↔ amalgIn m i a = amalgIn m j a' :=
  (normVar_injective hm hν).eq_iff

/-- When all `m i` and `c ↦ (c : B)` are injective, `atomOf m i` is injective. -/
theorem atomOf_injective {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (i : I) :
    Function.Injective (atomOf m i) :=
  (normVar_injective hm hν).comp (amalgIn_injective hm i)

/-- Constant-normalized amalgamated reduction relation `AmalgStep R m` on `L.Term (AmalgUnion m)`:
when `c ↦ (c : B)` is injective, constants in `B` normalize to `c.term` via `(C0)` and `(C1)`
applies positive-arity operations to `atomOf` arguments; when `c ↦ (c : B)` is not injective,
unrestricted `(C1)` collapses terms to the unique carrier element under `(**)`. -/
inductive AmalgStep (R : Set (L.Term ℕ × L.Term ℕ)) (m : ∀ i, B ⟶ A i) :
    L.Term (AmalgUnion m) → L.Term (AmalgUnion m) → Prop
  /-- `(C)` Root application of `(l, r) ∈ R` under substitution `σ`. -/
  | trsRoot {l r : L.Term ℕ} (hlr : (l, r) ∈ R) (σ : ℕ → L.Term (AmalgUnion m)) :
      AmalgStep R m (l.subst σ) (r.subst σ)
  /-- `(C0)` Constant-normalization `.var (amalgInB m (c : B)) → c.term` when `ν_B` is injective. -/
  | constNorm (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (c : L.Constants) :
      AmalgStep R m (.var (amalgInB m (c : B))) c.term
  /-- `(C1)` Positive-arity factor evaluation on `atomOf` arguments when `ν_B` is injective. -/
  | opEvalInj (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) {n : ℕ} (hn : 0 < n)
      (f : L.Functions n) (i : I) (a : Fin n → A i) :
      AmalgStep R m (.func f fun k ↦ atomOf m i (a k)) (atomOf m i (Structure.funMap f a))
  /-- `(C1)` Unrestricted factor evaluation when `ν_B` is not injective. -/
  | opEvalNonInj (hν : ¬ Function.Injective (fun c : L.Constants ↦ (c : B))) {n : ℕ}
      (f : L.Functions n) (i : I) (a : Fin n → A i) :
      AmalgStep R m (.func f fun k ↦ .var (amalgIn m i (a k)))
        (.var (amalgIn m i (Structure.funMap f a)))
  /-- Context compatibility in the `k`-th argument of `Term.func f`. -/
  | cong {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term (AmalgUnion m)) (k : Fin n)
      {s' : L.Term (AmalgUnion m)} :
      AmalgStep R m (ts k) s' → AmalgStep R m (.func f ts) (.func f (Function.update ts k s'))

/-- Every `TrsStep R` step over `AmalgUnion m` is an `AmalgStep R m` step. -/
theorem amalgStep_of_trsStep {R : Set (L.Term ℕ × L.Term ℕ)} {m : ∀ i, B ⟶ A i}
    {t₁ t₂ : L.Term (AmalgUnion m)} (h : TrsStep R t₁ t₂) : AmalgStep R m t₁ t₂ := by
  induction h with
  | root hlr σ => exact .trsRoot hlr σ
  | cong f ts k _ ih => exact .cong f ts k ih

/-- Congruence on `L.Term (AmalgUnion m)` generated by `AmalgStep R m`. -/
def amalgStepCongruence (R : Set (L.Term ℕ × L.Term ℕ)) (m : ∀ i, B ⟶ A i) :
    L.Congruence (L.Term (AmalgUnion m)) where
  toSetoid := ⟨Relation.EqvGen (AmalgStep R m), Relation.EqvGen.is_equivalence _⟩
  fun_equiv' {_} f {_ _} h := eqvGen_func_congr AmalgStep.cong f h

/-- Relation characterization of `amalgStepCongruence R m`. -/
@[simp, grind =] theorem amalgStepCongruence_rel {R : Set (L.Term ℕ × L.Term ℕ)}
    {m : ∀ i, B ⟶ A i} {t₁ t₂ : L.Term (AmalgUnion m)} :
    amalgStepCongruence R m t₁ t₂ ↔ Relation.EqvGen (AmalgStep R m) t₁ t₂ := Iff.rfl

end AmalgUnionCarrier

section AmalgQuotientAndNormalForms

variable [L.IsAlgebraic] {R : Set (L.Term ℕ × L.Term ℕ)} {I : Type*} [Small.{max u w} I]
  {B : VarietyAlg (trsVariety.{u, w} R)} {A : I → VarietyAlg (trsVariety.{u, w} R)}

/-- Canonical map `AmalgUnion m → amalgFreeProd m`. -/
noncomputable def amalgUnionEval (m : ∀ i, B ⟶ A i) : AmalgUnion m → amalgFreeProd m :=
  Quot.lift (fun s ↦ match s with | .inl b => amalgBase m b | .inr p => amalgCoproj m p.1 p.2)
    fun _ _ ⟨i, b, hx, hy⟩ ↦ by subst hx hy; exact (amalgCoproj_apply_m m i b).symm

/-- `amalgUnionEval m` on `amalgInB m b` is `amalgBase m b`. -/
@[simp, grind =] theorem amalgUnionEval_amalgInB (m : ∀ i, B ⟶ A i) (b : B) :
    amalgUnionEval m (amalgInB m b) = amalgBase m b := rfl
/-- `amalgUnionEval m` on `amalgIn m i a` is `amalgCoproj m i a`. -/
@[simp, grind =] theorem amalgUnionEval_amalgIn (m : ∀ i, B ⟶ A i) (i : I) (a : A i) :
    amalgUnionEval m (amalgIn m i a) = amalgCoproj m i a := rfl

/-- Canonical `L`-homomorphism `L.Term (AmalgUnion m) →[L] amalgFreeProd m`. -/
noncomputable def amalgTermEval (m : ∀ i, B ⟶ A i) :
    L.Term (AmalgUnion m) →[L] amalgFreeProd m where
  toFun := Term.realize (amalgUnionEval m)
  map_fun' _ _ := rfl
  map_rel' r _ _ := IsEmpty.elim inferInstance r

/-- `amalgTermEval m` evaluates `t` via `Term.realize (amalgUnionEval m) t`. -/
@[simp, grind =] theorem amalgTermEval_apply (m : ∀ i, B ⟶ A i) (t : L.Term (AmalgUnion m)) :
    amalgTermEval m t = t.realize (amalgUnionEval m) := rfl

/-- `amalgTermEval m` evaluates `atomOf m i a` to `amalgCoproj m i a`. -/
theorem amalgTermEval_atomOf (m : ∀ i, B ⟶ A i) (i : I) (a : A i) :
    amalgTermEval m (atomOf m i a) = amalgCoproj m i a := by
  dsimp only [atomOf, normVar, amalgTermEval_apply]
  split_ifs with h
  · have hspec := congrArg (amalgUnionEval m) h.choose_spec
    simp only [amalgUnionEval_amalgInB, amalgUnionEval_amalgIn] at hspec
    rw [← hspec, Term.realize_constants]
    exact (HomClass.map_constants (amalgBase m) h.choose).symm
  · rfl

/-- Every `AmalgStep R m` step preserves `amalgTermEval m`. -/
theorem amalgTermEval_eq_of_amalgStep {m : ∀ i, B ⟶ A i} {t₁ t₂ : L.Term (AmalgUnion m)}
    (h : AmalgStep R m t₁ t₂) : amalgTermEval m t₁ = amalgTermEval m t₂ := by
  induction h with
  | trsRoot hlr σ =>
    simp only [amalgTermEval_apply, Term.realize_subst]
    exact (amalgFreeProd m).mem _ hlr _
  | constNorm _ c =>
    change amalgBase m (c : B) = (c : amalgFreeProd m)
    exact HomClass.map_constants (amalgBase m) c
  | opEvalInj _ _ f i a =>
    rw [amalgTermEval_atomOf, HomClass.map_fun]
    simp only [amalgTermEval_apply, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext fun k ↦ amalgTermEval_atomOf m i (a k))
  | opEvalNonInj _ f i a =>
    simp only [amalgTermEval_apply, Term.realize_func, Term.realize_var, amalgUnionEval_amalgIn]
    exact (HomClass.map_fun (amalgCoproj m i) f a).symm
  | cong f ts k _ ih =>
    simp only [amalgTermEval_apply, Term.realize_func]
    congr 1; ext j
    by_cases hjk : j = k <;> [ (subst hjk; simpa using ih); simp [hjk] ]

omit [L.IsAlgebraic] in
private theorem small_amalgUnion (m : ∀ i, B ⟶ A i) : Small.{max u w} (AmalgUnion m) :=
  small_of_surjective (f := fun g : Shrink.{max u w} (B ⊕ Σ i : I, A i) ↦
      Quot.mk (AmalgGlueRel m) ((equivShrink _).symm g))
    fun q ↦ Quot.inductionOn q fun s ↦
      ⟨equivShrink _ s, congrArg (Quot.mk _) (Equiv.symm_apply_apply _ s)⟩

private noncomputable def shrunkAmalgCong (m : ∀ i, B ⟶ A i) :
    L.Congruence (L.Term (@Shrink (AmalgUnion m) (small_amalgUnion m))) where
  toSetoid := Setoid.comap
    (Term.relabel (@equivShrink (AmalgUnion m) (small_amalgUnion m)).symm)
    (amalgStepCongruence R m).toSetoid
  fun_equiv' {_} f {xs ys} h := by
    change Relation.EqvGen (AmalgStep R m)
      (Term.func f fun k ↦ (xs k).relabel _) (Term.func f fun k ↦ (ys k).relabel _)
    exact eqvGen_func_congr AmalgStep.cong f h

/-- Over nonempty `I` with injective `m i`, `Relation.EqvGen (AmalgStep R m) t₁ t₂` holds iff
`amalgTermEval m t₁ = amalgTermEval m t₂`, and `amalgTermEval m` is surjective. -/
theorem eqvGen_amalgStep_iff_amalgTermEval_eq_and_surjective [Nonempty I] {m : ∀ i, B ⟶ A i}
    (_hm : ∀ i, Function.Injective (m i)) :
    (∀ t₁ t₂, Relation.EqvGen (AmalgStep R m) t₁ t₂ ↔ amalgTermEval m t₁ = amalgTermEval m t₂) ∧
      Function.Surjective (amalgTermEval m) := by
  let eU := @equivShrink (AmalgUnion m) (small_amalgUnion m)
  let cS := shrunkAmalgCong (R := R) m
  have hQmem : Bundled.of (c := L.Structure) cS.Quotient ∈ trsVariety.{u, w} R := by
    intro lr hlr u
    choose σ hσ using fun n ↦ cS.quotMk_surjective (u n)
    have hu : cS.quotMk ∘ σ = u := funext hσ
    rw [← hu, cS.realize_term_quotMk, cS.realize_term_quotMk, Term.realize_term_eq_subst,
      Term.realize_term_eq_subst, cS.quotMk_eq_iff]
    change Relation.EqvGen (AmalgStep R m) ((lr.1.subst σ).relabel eU.symm)
      ((lr.2.subst σ).relabel eU.symm)
    rw [Term.relabel_subst, Term.relabel_subst]
    exact .rel _ _ (.trsRoot hlr _)
  let QAlg : VarietyAlg (trsVariety.{u, w} R) := VarietyAlg.of cS.Quotient hQmem
  have hvar_norm : Function.Injective (fun c : L.Constants ↦ (c : B)) →
      ∀ x : AmalgUnion m, Relation.EqvGen (AmalgStep R m) (.var x) (normVar m x) := by
    intro hν x; dsimp only [normVar]; split_ifs with hx
    · have hst : AmalgStep R m (.var (amalgInB m (hx.choose : B))) hx.choose.term :=
        .constNorm hν hx.choose
      rw [hx.choose_spec] at hst; exact .rel _ _ hst
    · exact .refl _
  let aMap : ∀ i, A i ⟶ QAlg := fun i ↦
    { toFun := fun a ↦ cS.quotMk (.var (eU (amalgIn m i a)))
      map_fun' := fun {n} fn as ↦ by
        symm; change Structure.funMap fn (fun k ↦ cS.quotMk _) = _
        rw [cS.funMap_quotMk, cS.quotMk_eq_iff]
        change Relation.EqvGen (AmalgStep R m)
          (.func fn fun k ↦ .var (eU.symm (eU (amalgIn m i (as k)))))
          (.var (eU.symm (eU (amalgIn m i (Structure.funMap fn as)))))
        simp only [Equiv.symm_apply_apply]
        by_cases hν : Function.Injective (fun c : L.Constants ↦ (c : B))
        · by_cases hn : n = 0
          · subst hn
            have h0 : (Term.func fn fun k : Fin 0 ↦ .var (amalgIn m i (as k))) =
                Constants.term (α := AmalgUnion m) fn :=
              congrArg (Term.func fn) (funext finZeroElim)
            have has : as = finZeroElim := funext finZeroElim
            have hc : Structure.funMap fn finZeroElim = ((fn : L.Constants) : A i) := rfl
            have hm_c : m i ((fn : L.Constants) : B) = ((fn : L.Constants) : A i) :=
              HomClass.map_constants (m i) fn
            rw [h0, has, hc, ← hm_c, amalgIn_m]
            exact .symm _ _ (.rel _ _ (.constNorm hν fn))
          · exact .trans _ _ _
              (eqvGen_func_congr AmalgStep.cong fn fun k ↦ hvar_norm hν _)
              (.trans _ _ _ (.rel _ _ (.opEvalInj hν (Nat.pos_of_ne_zero hn) fn i as))
                (.symm _ _ (hvar_norm hν _)))
        · exact .rel _ _ (.opEvalNonInj hν fn i as)
      map_rel' := fun r _ _ ↦ IsEmpty.elim inferInstance r }
  have hcomp : ∀ i j, m i ≫ aMap i = m j ≫ aMap j := fun i j ↦ VarietyAlg.hom_ext fun b ↦ by
    change cS.quotMk (.var (eU (amalgIn m i (m i b)))) =
      cS.quotMk (.var (eU (amalgIn m j (m j b))))
    rw [amalgIn_m, amalgIn_m]
  let ψ : amalgFreeProd m ⟶ QAlg := amalgDescNonempty m aMap hcomp
  let relHom : L.Term (AmalgUnion m) →[L] L.Term (@Shrink (AmalgUnion m) (small_amalgUnion m)) :=
    { toFun := Term.relabel eU, map_fun' := fun _ _ ↦ rfl
      map_rel' := fun r _ _ ↦ IsEmpty.elim inferInstance r }
  let relInvHom : L.Term (@Shrink (AmalgUnion m) (small_amalgUnion m)) →[L] L.Term (AmalgUnion m) :=
    { toFun := Term.relabel eU.symm, map_fun' := fun _ _ ↦ rfl
      map_rel' := fun r _ _ ↦ IsEmpty.elim inferInstance r }
  have hψ_eval : ∀ t : L.Term (AmalgUnion m), ψ (amalgTermEval m t) = cS.quotMk (t.relabel eU) := by
    have hhom : (ψ : amalgFreeProd m →[L] QAlg).comp (amalgTermEval m) = cS.quotMk.comp relHom := by
      refine Term.hom_ext fun x ↦ ?_
      obtain ⟨i, a, rfl⟩ := exists_amalgIn m x
      change ψ (amalgCoproj m i a) = cS.quotMk (.var (eU (amalgIn m i a)))
      exact amalgDescNonempty_amalgCoproj m aMap hcomp i a
    exact fun t ↦ DFunLike.congr_fun hhom t
  have heqv_fwd : ∀ {t₁ t₂}, Relation.EqvGen (AmalgStep R m) t₁ t₂ →
      amalgTermEval m t₁ = amalgTermEval m t₂ := by
    intro t₁ t₂ h; induction h with
    | rel _ _ hst => exact amalgTermEval_eq_of_amalgStep hst
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun t₁ t₂ ↦ ⟨heqv_fwd, fun heq ↦ ?_⟩, fun α ↦ ?_⟩
  · have hq : cS.quotMk (t₁.relabel eU) = cS.quotMk (t₂.relabel eU) := by
      rw [← hψ_eval, ← hψ_eval, heq]
    have hrel := cS.quotMk_eq_iff.mp hq
    change Relation.EqvGen (AmalgStep R m) ((t₁.relabel eU).relabel eU.symm)
      ((t₂.relabel eU).relabel eU.symm) at hrel
    simpa [Term.relabel_relabel] using hrel
  · have hdesc_compat : ∀ s₁ s₂, cS s₁ s₂ →
        ((amalgTermEval m).comp relInvHom) s₁ = ((amalgTermEval m).comp relInvHom) s₂ :=
      fun s₁ s₂ hs ↦ heqv_fwd (t₁ := s₁.relabel eU.symm) (t₂ := s₂.relabel eU.symm) hs
    let desc : QAlg ⟶ amalgFreeProd m := cS.lift ((amalgTermEval m).comp relInvHom) hdesc_compat
    have hid : ψ ≫ desc = 𝟙 (amalgFreeProd m) := amalg_hom_ext_nonempty fun i ↦ by
      ext a; simp only [VarietyAlg.comp_apply, VarietyAlg.id_apply]
      rw [amalgDescNonempty_amalgCoproj]
      exact (cS.lift_quotMk ((amalgTermEval m).comp relInvHom) hdesc_compat
        (.var (eU (amalgIn m i a)))).trans <| by
          change Term.realize (L := L) (amalgUnionEval m) (.var (eU.symm (eU (amalgIn m i a)))) =
            amalgCoproj m i a
          simp
    obtain ⟨s, hs⟩ := cS.quotMk_surjective (ψ α)
    refine ⟨s.relabel eU.symm, ?_⟩
    have hα : desc (ψ α) = α := DFunLike.congr_fun hid α
    rw [← hs] at hα
    exact (cS.lift_quotMk ((amalgTermEval m).comp relInvHom) hdesc_compat s).symm.trans hα

/-- Over nonempty `I` with injective `m i`, `Relation.EqvGen (AmalgStep R m) t₁ t₂` holds iff
`amalgTermEval m t₁ = amalgTermEval m t₂`. -/
theorem eqvGen_amalgStep_iff_amalgTermEval_eq [Nonempty I] {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i)) {t₁ t₂ : L.Term (AmalgUnion m)} :
    Relation.EqvGen (AmalgStep R m) t₁ t₂ ↔ amalgTermEval m t₁ = amalgTermEval m t₂ :=
  (eqvGen_amalgStep_iff_amalgTermEval_eq_and_surjective hm).1 t₁ t₂

/-- Over nonempty `I` with injective `m i`, `amalgTermEval m` is surjective. -/
theorem amalgTermEval_surjective [Nonempty I] {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i)) : Function.Surjective (amalgTermEval m) :=
  (eqvGen_amalgStep_iff_amalgTermEval_eq_and_surjective hm).2

/-- First-order `L`-isomorphism `(amalgStepCongruence R m).Quotient ≃[L] amalgFreeProd m`. -/
noncomputable def amalgStepQuotientEquiv [Nonempty I] {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i)) :
    (amalgStepCongruence R m).Quotient ≃[L] amalgFreeProd m := by
  let φ : (amalgStepCongruence R m).Quotient →[L] amalgFreeProd m :=
    (amalgStepCongruence R m).lift (amalgTermEval m) fun _ _ h ↦
      (eqvGen_amalgStep_iff_amalgTermEval_eq hm).mp h
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨t₁, rfl⟩ := (amalgStepCongruence R m).quotMk_surjective q₁
      obtain ⟨t₂, rfl⟩ := (amalgStepCongruence R m).quotMk_surjective q₂
      rw [(amalgStepCongruence R m).quotMk_eq_iff]
      exact (eqvGen_amalgStep_iff_amalgTermEval_eq hm).mpr hq
    · obtain ⟨t, ht⟩ := amalgTermEval_surjective hm α
      exact ⟨(amalgStepCongruence R m).quotMk t, ht⟩
  let e := Equiv.ofBijective φ hbij
  exact
    { toEquiv := e
      map_fun' := φ.map_fun'
      map_rel' := fun r _ ↦ IsEmpty.elim inferInstance r }

end AmalgQuotientAndNormalForms

section NormalFormTheorem

variable {R : Set (L.Term ℕ × L.Term ℕ)} {I : Type*}
  {B : VarietyAlg (trsVariety.{u, w} R)} {A : I → VarietyAlg (trsVariety.{u, w} R)}

private noncomputable def constVarCount (m : ∀ i, B ⟶ A i) : L.Term (AmalgUnion m) → ℕ
  | .var x => @ite _ (∃ c : L.Constants, amalgInB m (c : B) = x) (Classical.propDecidable _) 1 0
  | .func _ ts => ∑ k, constVarCount m (ts k)

private def funcCount {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => 1 + ∑ k, funcCount (ts k)

private noncomputable def amalgAuxCount (m : ∀ i, B ⟶ A i) (t : L.Term (AmalgUnion m)) : ℕ :=
  @ite _ (Function.Injective (fun c : L.Constants ↦ (c : B))) (Classical.propDecidable _)
    (constVarCount m t) (funcCount t)

private theorem amalgLex_lt_of_amalgStep (hstar : SatisfiesCondStar R) {m : ∀ i, B ⟶ A i}
    {t₁ t₂ : L.Term (AmalgUnion m)} (h : AmalgStep R m t₁ t₂) :
    Prod.Lex (· < ·) (· < ·) (termSize t₂, amalgAuxCount m t₂)
      (termSize t₁, amalgAuxCount m t₁) := by
  induction h with
  | trsRoot hlr σ => exact .left _ _ (termSize_subst_lt_of_satisfiesCondStar hstar hlr σ)
  | constNorm hν c =>
    refine (Prod.lex_iff).mpr (Or.inr ⟨by simp [Constants.term], ?_⟩)
    have hc : ∃ c' : L.Constants, amalgInB m (c' : B) = amalgInB m (c : B) := ⟨c, rfl⟩
    simp [amalgAuxCount, hν, constVarCount, hc, Constants.term]
  | @opEvalInj _ n hn f i a =>
    refine .left _ _ ?_
    have h0 : termSize (atomOf m i (a ⟨0, hn⟩)) ≤ ∑ k : Fin n, termSize (atomOf m i (a k)) :=
      Finset.single_le_sum (f := fun k ↦ termSize (atomOf m i (a k)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [termSize_atomOf, termSize_func] at h0 ⊢; omega
  | @opEvalNonInj hν n f i a =>
    by_cases hn : n = 0
    · subst hn
      refine (Prod.lex_iff).mpr (Or.inr ⟨by simp, ?_⟩)
      simp [amalgAuxCount, hν, funcCount]
    · refine .left _ _ ?_
      let k₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have h0 : termSize (.var (amalgIn m i (a k₀)) : L.Term (AmalgUnion m)) ≤
          ∑ k : Fin n, termSize (.var (amalgIn m i (a k)) : L.Term (AmalgUnion m)) :=
        Finset.single_le_sum (f := fun k ↦ termSize (.var (amalgIn m i (a k)) : L.Term _))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
      simp only [termSize_var, termSize_func] at h0 ⊢; omega
  | @cong _ f ts k s' _ ih =>
    have hsum_sz : ∑ j, termSize (Function.update ts k s' j) + termSize (ts k) =
        ∑ j, termSize (ts j) + termSize s' := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ termSize (ts j)) (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j ↦ termSize (Function.update ts k s' j)) (Finset.mem_univ k)
      have her : (Finset.univ.erase k).sum (fun j ↦ termSize (Function.update ts k s' j)) =
          (Finset.univ.erase k).sum (fun j ↦ termSize (ts j)) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      simp only [Function.update_self, her] at h2; omega
    rcases (Prod.lex_iff).mp ih with hlt | ⟨heq, haux⟩
    · exact .left _ _ (by simp only [termSize_func]; omega)
    · refine (Prod.lex_iff).mpr (Or.inr ⟨by simp only [termSize_func]; omega, ?_⟩)
      by_cases hν : Function.Injective (fun c : L.Constants ↦ (c : B))
      · simp only [amalgAuxCount, hν, ↓reduceIte, constVarCount] at haux ⊢
        have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ constVarCount m (ts j))
          (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j ↦ constVarCount m (Function.update ts k s' j)) (Finset.mem_univ k)
        have her : (Finset.univ.erase k).sum
            (fun j ↦ constVarCount m (Function.update ts k s' j)) =
            (Finset.univ.erase k).sum (fun j ↦ constVarCount m (ts j)) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        simp only [Function.update_self, her] at h2; omega
      · simp only [amalgAuxCount, hν, ↓reduceIte, funcCount] at haux ⊢
        have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ funcCount (ts j)) (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j ↦ funcCount (Function.update ts k s' j)) (Finset.mem_univ k)
        have her : (Finset.univ.erase k).sum (fun j ↦ funcCount (Function.update ts k s' j)) =
            (Finset.univ.erase k).sum (fun j ↦ funcCount (ts j)) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        simp only [Function.update_self, her] at h2; omega

/-- Under `SatisfiesCondStar R`, `AmalgStep R m` is terminating. -/
theorem isTerminating_amalgStep (hstar : SatisfiesCondStar R) {m : ∀ i, B ⟶ A i} :
    Relation.IsTerminating (AmalgStep R m) :=
  Subrelation.wf (fun {_ _} h ↦ amalgLex_lt_of_amalgStep hstar h)
    (InvImage.wf (fun t ↦ (termSize t, amalgAuxCount m t))
      (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

/-- When all `m i` and `c ↦ (c : B)` are injective and `SatisfiesCondStar R` holds, every
`atomOf m i a` is an `AmalgStep R m`-normal form. -/
theorem isNormalForm_atomOf (hstar : SatisfiesCondStar R) {m : ∀ i, B ⟶ A i}
    (_hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (i : I) (a : A i) :
    Relation.IsNormalForm (AmalgStep R m) (atomOf m i a) := by
  intro u hu
  dsimp only [atomOf, normVar] at hu
  split_ifs at hu with hc
  · generalize heq : (hc.choose.term : L.Term (AmalgUnion m)) = t₀ at hu
    cases hu with
    | @trsRoot l r hlr σ =>
      have h1 : termSize (l.subst σ) = 1 := by
        rw [← heq]; exact termSize_constants hc.choose
      have h2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
        (termSize_le_termSize_subst σ l)
      omega
    | constNorm _ _ => simp [Constants.term] at heq
    | @opEvalInj _ n hn _ _ _ =>
      simp only [Constants.term, Term.func.injEq] at heq; omega
    | opEvalNonInj hν' _ _ _ => exact hν' hν
    | @cong n _ _ k _ _ =>
      simp only [Constants.term, Term.func.injEq] at heq
      rcases heq with ⟨rfl, _⟩; exact Fin.elim0 k
  · generalize heq : (Term.var (amalgIn m i a) : L.Term (AmalgUnion m)) = t₀ at hu
    cases hu with
    | @trsRoot l r hlr σ =>
      have h1 : termSize (l.subst σ) = 1 := by rw [← heq]; rfl
      have h2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
        (termSize_le_termSize_subst σ l)
      omega
    | constNorm _ c => exact hc ⟨c, (Term.var.inj heq).symm⟩
    | opEvalInj _ _ _ _ _ => cases heq
    | opEvalNonInj _ _ _ _ => cases heq
    | cong _ _ _ _ => cases heq

private theorem reflTransGen_amalgStep_of_trsStep {m : ∀ i, B ⟶ A i}
    {t₁ t₂ : L.Term (AmalgUnion m)} (h : Relation.ReflTransGen (TrsStep R) t₁ t₂) :
    Relation.ReflTransGen (AmalgStep R m) t₁ t₂ := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (amalgStep_of_trsStep hst)

private theorem reflTransGen_amalgStep_subst {m : ∀ i, B ⟶ A i} (w : L.Term ℕ)
    {σ₁ σ₂ : ℕ → L.Term (AmalgUnion m)}
    (hσ : ∀ x ∈ w.varFinset, Relation.ReflTransGen (AmalgStep R m) (σ₁ x) (σ₂ x)) :
    Relation.ReflTransGen (AmalgStep R m) (w.subst σ₁) (w.subst σ₂) := by
  induction w with
  | var x => exact hσ x (by simp [Term.varFinset])
  | func f ws ih =>
    exact reflTransGen_func_congr AmalgStep.cong f fun k ↦
      ih k fun x hx ↦ hσ x (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)

private theorem reflTransGen_atomOf_realize {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (i : I) (w : L.Term ℕ)
    (v : ℕ → A i) {σ : ℕ → L.Term (AmalgUnion m)}
    (hσ : ∀ z ∈ w.varFinset, σ z = atomOf m i (v z)) :
    Relation.ReflTransGen (AmalgStep R m) (w.subst σ) (atomOf m i (w.realize v)) := by
  induction w with
  | var z => rw [Term.subst, hσ z (by simp [Term.varFinset]), Term.realize_var]
  | @func n f ws ih =>
    have hchildren : Relation.ReflTransGen (AmalgStep R m)
        (.func f fun k ↦ (ws k).subst σ) (.func f fun k ↦ atomOf m i ((ws k).realize v)) :=
      reflTransGen_func_congr AmalgStep.cong f fun k ↦
        ih k fun z hz ↦ hσ z (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩)
    by_cases hn : n = 0
    · subst hn
      have h1 : (Term.func f fun k : Fin 0 ↦ atomOf m i ((ws k).realize v)) =
          Constants.term (α := AmalgUnion m) f := congrArg (Term.func f) (funext finZeroElim)
      have h2 : Structure.funMap f (fun k : Fin 0 ↦ (ws k).realize v) = ((f : L.Constants) : A i) :=
        congrArg (Structure.funMap f) (funext finZeroElim)
      rw [Term.subst, Term.realize_func, h2, atomOf_const hm hν i f, ← h1]
      exact hchildren
    · exact hchildren.tail (.opEvalInj hν (Nat.pos_of_ne_zero hn) f i fun k ↦ (ws k).realize v)

private inductive C01Step (m : ∀ i, B ⟶ A i) :
    L.Term (AmalgUnion m) → L.Term (AmalgUnion m) → Prop
  | constNorm (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (c : L.Constants) :
      C01Step m (.var (amalgInB m (c : B))) c.term
  | opEvalInj (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) {n : ℕ} (hn : 0 < n)
      (f : L.Functions n) (i : I) (a : Fin n → A i) :
      C01Step m (.func f fun k ↦ atomOf m i (a k)) (atomOf m i (Structure.funMap f a))
  | cong {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term (AmalgUnion m)) (k : Fin n)
      {s' : L.Term (AmalgUnion m)} :
      C01Step m (ts k) s' → C01Step m (.func f ts) (.func f (Function.update ts k s'))

private theorem amalgStep_iff_trs_or_c01 {m : ∀ i, B ⟶ A i}
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B)))
    {t₁ t₂ : L.Term (AmalgUnion m)} :
    AmalgStep R m t₁ t₂ ↔ TrsStep R t₁ t₂ ∨ C01Step m t₁ t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | trsRoot hlr σ => exact Or.inl (.root hlr σ)
    | constNorm hν' c => exact Or.inr (.constNorm hν' c)
    | opEvalInj hν' hn f i a => exact Or.inr (.opEvalInj hν' hn f i a)
    | opEvalNonInj hν' _ _ _ => exact absurd hν hν'
    | cong f ts k _ ih =>
      rcases ih with htrs | hc01
      exacts [Or.inl (.cong f ts k htrs), Or.inr (.cong f ts k hc01)]
  · rcases h with htrs | hc01
    · exact amalgStep_of_trsStep htrs
    · induction hc01 with
      | constNorm hν' c => exact .constNorm hν' c
      | opEvalInj hν' hn f i a => exact .opEvalInj hν' hn f i a
      | cong f ts k _ ih => exact .cong f ts k ih

private theorem c01Step_subst_decomp {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) (w : L.Term ℕ)
    {σ : ℕ → L.Term (AmalgUnion m)} {s' : L.Term (AmalgUnion m)} (hs : C01Step m (w.subst σ) s') :
    (∃ (x : ℕ) (u' : L.Term (AmalgUnion m)), x ∈ w.varFinset ∧ C01Step m (σ x) u' ∧
      Relation.ReflTransGen (AmalgStep R m) s' (w.subst (Function.update σ x u'))) ∨
    ∃ (p : TermPos w) (i : I) (_a₀ : A i),
      (∀ x, subtermAt w p ≠ .var x) ∧ (∀ c : L.Constants, subtermAt w p ≠ c.term) ∧
      (∀ z ∈ (subtermAt w p).varFinset, ∃ az : A i, σ z = atomOf m i az) ∧
      ∀ v : ℕ → A i, (∀ z ∈ w.varFinset, σ z = atomOf m i (v z)) →
        Relation.ReflTransGen (AmalgStep R m) s' (atomOf m i (w.realize v)) := by
  classical
  induction w generalizing s' with
  | var x =>
    exact Or.inl ⟨x, s', by simp [Term.varFinset], hs,
      by simp only [Term.subst, Function.update_self]; exact .refl⟩
  | @func n f ws ih =>
    generalize heq : (Term.func f ws).subst σ = t₀ at hs
    cases hs with
    | constNorm _ _ => simp [Term.subst] at heq
    | @opEvalInj _ n' hn f' i a =>
      simp only [Term.subst, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hws⟩
      have hws' : (fun k ↦ (ws k).subst σ) = fun k ↦ atomOf m i (a k) := eq_of_heq hws
      have hchild : ∀ k : Fin n, (∃ z, ws k = .var z ∧ σ z = atomOf m i (a k)) ∨
          ∃ c : L.Constants, ws k = c.term ∧ a k = (c : A i) := by
        intro k
        have hk := congrFun hws' k
        cases hwk : ws k with
        | var z => exact Or.inl ⟨z, rfl, by simpa [hwk, Term.subst] using hk⟩
        | @func m_ar g us =>
          by_cases hm0 : m_ar = 0
          · subst hm0
            have hc : Term.func g us = Constants.term (α := ℕ) g :=
              congrArg (Term.func g) (funext finZeroElim)
            have hgk : atomOf m i ((g : L.Constants) : A i) = atomOf m i (a k) := by
              rw [atomOf_const hm hν i g, ← hk, hwk, hc]
              exact congrArg (Term.func g) (funext finZeroElim)
            exact Or.inr ⟨g, hc, (atomOf_injective hm hν i hgk).symm⟩
          · exfalso
            have hsz1 : termSize ((Term.func g us).subst σ) = 1 := by
              rw [← hwk, hk, termSize_atomOf]
            let j₀ : Fin m_ar := ⟨0, Nat.pos_of_ne_zero hm0⟩
            have h0 : 1 ≤ ∑ j : Fin m_ar, termSize ((us j).subst σ) :=
              le_trans (termSize_pos ((us j₀).subst σ))
                (Finset.single_le_sum (f := fun j ↦ termSize ((us j).subst σ))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
            simp only [Term.subst, termSize_func] at hsz1; omega
      have hvars : ∀ z ∈ (Term.func f ws).varFinset, ∃ az : A i, σ z = atomOf m i az := by
        intro z hz; obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz
        rcases hchild k with ⟨z', hwk, hσz⟩ | ⟨c, hwk, _⟩
        · rw [hwk] at hzk; simp only [Term.varFinset, Finset.mem_singleton] at hzk
          subst hzk; exact ⟨a k, hσz⟩
        · rw [hwk] at hzk; simp [Constants.term, Term.varFinset] at hzk
      refine Or.inr ⟨.root, i, a ⟨0, hn⟩, fun _ h ↦ by simp [subtermAt_root] at h, ?_, hvars,
        fun v hv ↦ ?_⟩
      · intro c hc; simp only [Constants.term, subtermAt_root, Term.func.injEq] at hc; omega
      · have ha_eq : a = fun k ↦ (ws k).realize v := funext fun k ↦ by
          rcases hchild k with ⟨z, hwk, hσz⟩ | ⟨c, hwk, hak⟩
          · have hz : z ∈ (Term.func f ws).varFinset :=
              Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [hwk, Term.varFinset]⟩
            rw [hwk, Term.realize_var]
            exact atomOf_injective hm hν i (hσz.symm.trans (hv z hz))
          · rw [hwk, hak]; simp
        rw [ha_eq, Term.realize_func]
    | @cong n' f' ts' k u' hck =>
      simp only [Term.subst, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hts⟩
      have hts' : (fun j ↦ (ws j).subst σ) = ts' := eq_of_heq hts; subst hts'
      rcases ih k hck with ⟨x, u₀, hxk, hstep, hred⟩ | ⟨p, i, a₀, hnv, hnc, hvars, heval⟩
      · refine Or.inl ⟨x, u₀, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxk⟩, hstep, ?_⟩
        simp only [Term.subst]
        exact reflTransGen_func_congr AmalgStep.cong f fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using hred
          · simp only [Function.update_of_ne hjk]
            exact reflTransGen_amalgStep_subst (ws j) fun z _ ↦ by
              by_cases hzx : z = x
              · subst hzx; simp only [Function.update_self]
                exact .single ((amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep))
              · simp only [Function.update_of_ne hzx]; exact .refl
      · refine Or.inr ⟨.arg k p, i, a₀, hnv, hnc, hvars, fun v hv ↦ ?_⟩
        have hchildren : Relation.ReflTransGen (AmalgStep R m)
            (.func f (Function.update (fun j ↦ (ws j).subst σ) k u'))
            (.func f fun j ↦ atomOf m i ((ws j).realize v)) :=
          reflTransGen_func_congr AmalgStep.cong f fun j ↦ by
            by_cases hjk : j = k
            · subst hjk; simp only [Function.update_self]
              exact heval v fun z hz ↦ hv z (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩)
            · simp only [Function.update_of_ne hjk]
              exact reflTransGen_atomOf_realize hm hν i (ws j) v fun z hz ↦
                hv z (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩)
        exact hchildren.tail (.opEvalInj hν k.pos f i fun j ↦ (ws j).realize v)

private theorem joinable_trsRoot_c01 {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hstar : SatisfiesCondStar R) (htstar : SatisfiesCondTripleStar R)
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B)))
    {l r : L.Term ℕ} (hlr : (l, r) ∈ R) {σ : ℕ → L.Term (AmalgUnion m)}
    {t₂ : L.Term (AmalgUnion m)} (hc01 : C01Step m (l.subst σ) t₂) :
    Relation.Joinable (AmalgStep R m) (r.subst σ) t₂ := by
  classical
  rcases c01Step_subst_decomp (R := R) hm hν l hc01 with
    ⟨x, u', _, hstep, hred⟩ | ⟨p, i, a₀, hnv, hnc, hvars, heval⟩
  · refine ⟨r.subst (Function.update σ x u'), ?_, hred.tail (.trsRoot hlr _)⟩
    exact reflTransGen_amalgStep_subst r fun z _ ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [Function.update_self]
        exact .single ((amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep))
      · simp only [Function.update_of_ne hzx]; exact .refl
  · have hsub : IsSubterm (subtermAt l p) l := isSubterm_iff_exists_termPos.mpr ⟨p, rfl⟩
    have hlvars : (subtermAt l p).varFinset = l.varFinset := htstar (l, r) hlr _ hsub hnv hnc
    have hvars_l : ∀ z ∈ l.varFinset, ∃ az : A i, σ z = atomOf m i az :=
      fun z hz ↦ hvars z (hlvars.symm ▸ hz)
    let v : ℕ → A i := fun z ↦ if hz : z ∈ l.varFinset then (hvars_l z hz).choose else a₀
    have hv : ∀ z ∈ l.varFinset, σ z = atomOf m i (v z) := fun z hz ↦ by
      dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true hz)]; exact (hvars_l z hz).choose_spec
    have hsat : l.realize v = r.realize v := (A i).mem (l, r) hlr v
    refine ⟨atomOf m i (l.realize v), ?_, heval v hv⟩
    rw [hsat]
    exact reflTransGen_atomOf_realize hm hν i r v fun z hz ↦
      hv z (varFinset_subset_of_satisfiesCondStar hstar hlr hz)

private theorem joinable_func_cong {m : ∀ i, B ⟶ A i} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (AmalgUnion m)) {k₁ k₂ : Fin n} {u₁ u₂ : L.Term (AmalgUnion m)}
    (hs₁ : AmalgStep R m (ts k₁) u₁) (hs₂ : AmalgStep R m (ts k₂) u₂)
    (hih : ∀ v₁ v₂, AmalgStep R m (ts k₁) v₁ → AmalgStep R m (ts k₁) v₂ →
      Relation.Joinable (AmalgStep R m) v₁ v₂) :
    Relation.Joinable (AmalgStep R m)
      (.func f (Function.update ts k₁ u₁)) (.func f (Function.update ts k₂ u₂)) := by
  by_cases hk : k₁ = k₂
  · subst hk
    obtain ⟨w, hw₁, hw₂⟩ := hih u₁ u₂ hs₁ hs₂
    exact ⟨.func f (Function.update ts k₁ w),
      reflTransGen_func_congr AmalgStep.cong f fun j ↦ by
        by_cases hjk : j = k₁
        · subst hjk; simpa using hw₁
        · simp only [Function.update_of_ne hjk]; exact .refl,
      reflTransGen_func_congr AmalgStep.cong f fun j ↦ by
        by_cases hjk : j = k₁
        · subst hjk; simpa using hw₂
        · simp only [Function.update_of_ne hjk]; exact .refl⟩
  · refine ⟨.func f (Function.update (Function.update ts k₁ u₁) k₂ u₂), ?_, ?_⟩
    · have h₂' : AmalgStep R m (Function.update ts k₁ u₁ k₂) u₂ := by
        simpa [Function.update_of_ne (Ne.symm hk)] using hs₂
      exact .single (.cong f (Function.update ts k₁ u₁) k₂ h₂')
    · rw [Function.update_comm hk]
      have h₁' : AmalgStep R m (Function.update ts k₂ u₂ k₁) u₁ := by
        simpa [Function.update_of_ne hk] using hs₁
      exact .single (.cong f (Function.update ts k₂ u₂) k₁ h₁')

private theorem isLocallyConfluent_amalgStep_of_inj {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ))) (hstar : SatisfiesCondStar R)
    (htstar : SatisfiesCondTripleStar R)
    (hν : Function.Injective (fun c : L.Constants ↦ (c : B))) :
    Relation.IsLocallyConfluent (AmalgStep R m) := by
  have hconfU := isConfluent_trsStep_of_nat hconf hstar (AmalgUnion m)
  intro t; induction t with
  | var x =>
    intro t₁ t₂ h₁ h₂
    generalize heq₁ : (Term.var x : L.Term (AmalgUnion m)) = s₁ at h₁
    cases h₁ with
    | @trsRoot l r hlr σ =>
      have hsz1 : termSize (l.subst σ) = 1 := by rw [← heq₁]; rfl
      have hsz2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
        (termSize_le_termSize_subst σ l)
      omega
    | constNorm _ c₁ =>
      generalize heq₂ : (Term.var x : L.Term (AmalgUnion m)) = s₂ at h₂
      cases h₂ with
      | @trsRoot l r hlr σ =>
        have hsz1 : termSize (l.subst σ) = 1 := by rw [← heq₂]; rfl
        have hsz2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
          (termSize_le_termSize_subst σ l)
        omega
      | constNorm _ c₂ =>
        have hc : c₁ = c₂ := hν (amalgInB_injective hm
          ((Term.var.inj heq₁).symm.trans (Term.var.inj heq₂)))
        subst hc; exact ⟨c₁.term, .refl, .refl⟩
      | opEvalInj _ _ _ _ _ => cases heq₂
      | opEvalNonInj hν' _ _ _ => exact absurd hν hν'
      | cong _ _ _ _ => cases heq₂
    | opEvalInj _ _ _ _ _ => cases heq₁
    | opEvalNonInj hν' _ _ _ => exact absurd hν hν'
    | cong _ _ _ _ => cases heq₁
  | @func n f ts ih =>
    have htrs_c01 : ∀ {u₁ u₂}, TrsStep R (.func f ts) u₁ → C01Step m (.func f ts) u₂ →
        Relation.Joinable (AmalgStep R m) u₁ u₂ := by
      intro u₁ u₂ htrs hc01
      generalize heq₁ : Term.func f ts = s₁ at htrs
      cases htrs with
      | @root l r hlr σ => rw [heq₁] at hc01; exact joinable_trsRoot_c01 hm hstar htstar hν hlr hc01
      | @cong _ _ ts₁ k₁ v₁ hstep₁ =>
        simp only [Term.func.injEq] at heq₁; rcases heq₁ with ⟨rfl, rfl, hts₁⟩
        obtain rfl : ts = ts₁ := eq_of_heq hts₁
        generalize heq₂ : Term.func f ts = s₂ at hc01
        cases hc01 with
        | constNorm _ _ => cases heq₂
        | @opEvalInj _ _ _ _ i a =>
          simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, ha⟩
          have hta : ts = fun k ↦ atomOf m i (a k) := eq_of_heq ha
          rw [hta] at hstep₁
          exact absurd (amalgStep_of_trsStep (m := m) hstep₁)
            (isNormalForm_atomOf hstar hm hν i (a k₁) v₁)
        | @cong _ _ ts₂ k₂ v₂ hstep₂ =>
          simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, hts₂⟩
          obtain rfl : ts = ts₂ := eq_of_heq hts₂
          have hs₁ : AmalgStep R m (ts k₁) v₁ := amalgStep_of_trsStep hstep₁
          have hs₂ : AmalgStep R m (ts k₂) v₂ := (amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep₂)
          exact joinable_func_cong f ts hs₁ hs₂ (ih k₁)
    intro t₁ t₂ h₁ h₂
    rcases (amalgStep_iff_trs_or_c01 (R := R) hν).mp h₁ with htrs₁ | hc01₁
    · rcases (amalgStep_iff_trs_or_c01 (R := R) hν).mp h₂ with htrs₂ | hc01₂
      · obtain ⟨d, hd₁, hd₂⟩ := hconfU _ _ _ (.single htrs₁) (.single htrs₂)
        exact ⟨d, reflTransGen_amalgStep_of_trsStep hd₁, reflTransGen_amalgStep_of_trsStep hd₂⟩
      · exact htrs_c01 htrs₁ hc01₂
    · rcases (amalgStep_iff_trs_or_c01 (R := R) hν).mp h₂ with htrs₂ | hc01₂
      · obtain ⟨d, hd₂, hd₁⟩ := htrs_c01 htrs₂ hc01₁; exact ⟨d, hd₁, hd₂⟩
      · generalize heq₁ : Term.func f ts = s₁ at hc01₁
        cases hc01₁ with
        | constNorm _ _ => cases heq₁
        | @opEvalInj _ _ _ _ i a =>
          simp only [Term.func.injEq] at heq₁; rcases heq₁ with ⟨rfl, rfl, ha⟩
          have hta : ts = fun k ↦ atomOf m i (a k) := eq_of_heq ha
          generalize heq₂ : Term.func f ts = s₂ at hc01₂
          cases hc01₂ with
          | constNorm _ _ => cases heq₂
          | @opEvalInj _ _ _ _ j a' =>
            simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, ha'⟩
            have hta' : ts = fun k ↦ atomOf m j (a' k) := eq_of_heq ha'
            have hrel : ∀ k, amalgIn m i (a k) = amalgIn m j (a' k) := fun k ↦
              (atomOf_eq_atomOf_iff hm hν).mp ((congrFun hta k).symm.trans (congrFun hta' k))
            have heq_res : atomOf m i (Structure.funMap f a) =
                atomOf m j (Structure.funMap f a') := by
              by_cases hij : i = j
              · subst hij
                have haa : a = a' := funext fun k ↦ amalgIn_injective hm i (hrel k)
                rw [haa]
              · choose bs hbs using fun k ↦ (amalgIn_eq_amalgIn_iff_of_ne hm hij).mp (hrel k)
                have ha_b : a = m i ∘ bs := funext fun k ↦ (hbs k).1.symm
                have ha'_b : a' = m j ∘ bs := funext fun k ↦ (hbs k).2.symm
                rw [atomOf_eq_atomOf_iff hm hν, ha_b, ha'_b, ← HomClass.map_fun (m i),
                  ← HomClass.map_fun (m j), amalgIn_m, amalgIn_m]
            rw [heq_res]; exact ⟨_, .refl, .refl⟩
          | @cong _ _ ts₂ k₂ u₂ hstep₂ =>
            simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, hts₂⟩
            obtain rfl : ts = ts₂ := eq_of_heq hts₂; rw [hta] at hstep₂
            exact absurd ((amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep₂))
              (isNormalForm_atomOf hstar hm hν i (a k₂) u₂)
        | @cong _ _ ts₁ k₁ u₁ hstep₁ =>
          simp only [Term.func.injEq] at heq₁; rcases heq₁ with ⟨rfl, rfl, hts₁⟩
          obtain rfl : ts = ts₁ := eq_of_heq hts₁
          generalize heq₂ : Term.func f ts = s₂ at hc01₂
          cases hc01₂ with
          | constNorm _ _ => cases heq₂
          | @opEvalInj _ _ _ _ j a' =>
            simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, ha'⟩
            have hta' : ts = fun k ↦ atomOf m j (a' k) := eq_of_heq ha'; rw [hta'] at hstep₁
            exact absurd ((amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep₁))
              (isNormalForm_atomOf hstar hm hν j (a' k₁) u₁)
          | @cong _ _ ts₂ k₂ u₂ hstep₂ =>
            simp only [Term.func.injEq] at heq₂; rcases heq₂ with ⟨rfl, rfl, hts₂⟩
            obtain rfl : ts = ts₂ := eq_of_heq hts₂
            have hs₁ : AmalgStep R m (ts k₁) u₁ := (amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep₁)
            have hs₂ : AmalgStep R m (ts k₂) u₂ := (amalgStep_iff_trs_or_c01 hν).mpr (Or.inr hstep₂)
            exact joinable_func_cong f ts hs₁ hs₂ (ih k₁)

/-- **Confluence of `AmalgStep`**: over a nonempty index set `I` with injective `m i`, if
`TrsStep R` is confluent over `ℕ` and `(*)`, `(**)`, `(***)` hold, then `AmalgStep R m` is
confluent. -/
theorem isConfluent_amalgStep [Nonempty I] {m : ∀ i, B ⟶ A i}
    (hm : ∀ i, Function.Injective (m i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) :
    Relation.IsConfluent (AmalgStep R m) := by
  by_cases hν : Function.Injective (fun c : L.Constants ↦ (c : B))
  · exact Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
      (isTerminating_amalgStep hstar) (isLocallyConfluent_amalgStep_of_inj hm hconf hstar htstar hν)
  · have hneC : Nonempty L.Constants := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hν fun c ↦ IsEmpty.elim hempty c
    obtain ⟨c₀⟩ := hneC
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hsubA : ∀ i : I, Subsingleton (A i) := fun i ↦ by
      rw [← not_nontrivial_iff_subsingleton]
      intro hnt
      have hinjA := hdstar ⟨c₀⟩ (A i).toBundled (A i).mem hnt
      refine hν fun c₁ c₂ hc ↦ hinjA ?_
      dsimp only at hc
      change ((c₁ : L.Constants) : A i) = ((c₂ : L.Constants) : A i)
      rw [← HomClass.map_constants (m i) c₁, ← HomClass.map_constants (m i) c₂, hc]
    let x₀ : AmalgUnion m := amalgIn m i₀ (m i₀ (c₀ : B))
    have hx₀ : ∀ x : AmalgUnion m, x = x₀ := fun x ↦ by
      obtain ⟨i, a, rfl⟩ := exists_amalgIn m x
      have ha : a = m i (c₀ : B) := @Subsingleton.elim (A i) (hsubA i) a (m i (c₀ : B))
      rw [ha, amalgIn_m]; exact (amalgIn_m m i₀ (c₀ : B)).symm
    have hto_x₀ : ∀ t : L.Term (AmalgUnion m),
        Relation.ReflTransGen (AmalgStep R m) t (.var x₀) := fun t ↦ by
      induction t with
      | var x => rw [hx₀ x]
      | func f ts ih =>
        have hch : Relation.ReflTransGen (AmalgStep R m) (.func f ts)
            (.func f fun _ ↦ .var (amalgIn m i₀ (m i₀ (c₀ : B)))) :=
          reflTransGen_func_congr AmalgStep.cong f ih
        have hres : amalgIn m i₀ (Structure.funMap f fun _ ↦ m i₀ (c₀ : B)) = x₀ := hx₀ _
        exact hch.tail (hres ▸ AmalgStep.opEvalNonInj hν f i₀ fun _ ↦ m i₀ (c₀ : B))
    exact fun _ b c _ _ ↦ ⟨.var x₀, hto_x₀ b, hto_x₀ c⟩

/-- **Unique Normal Forms in Amalgamated Free Products**: under confluence of `TrsStep R` over `ℕ`
and conditions `(*)`, `(**)`, `(***)`, every element `α : amalgFreeProd m` has a unique
`AmalgStep R m`-normal form `τ : L.Term (AmalgUnion m)` with `amalgTermEval m τ = α`. -/
theorem existsUnique_amalgNormalForm [L.IsAlgebraic] [Small.{max u w} I] [Nonempty I]
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) (α : amalgFreeProd m) :
    ∃! τ : L.Term (AmalgUnion m),
      Relation.IsNormalForm (AmalgStep R m) τ ∧ amalgTermEval m τ = α := by
  have hterm := isTerminating_amalgStep (m := m) hstar
  have hcf := isConfluent_amalgStep hm hconf hstar hdstar htstar
  obtain ⟨t₀, rfl⟩ := amalgTermEval_surjective hm α
  obtain ⟨τ, hred, hnf⟩ := Relation.exists_hasNormalForm_of_isTerminating hterm t₀
  have hτ_eval : amalgTermEval m τ = amalgTermEval m t₀ :=
    ((eqvGen_amalgStep_iff_amalgTermEval_eq hm).mp
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hred)).symm
  refine ⟨τ, ⟨hnf, hτ_eval⟩, fun τ' ⟨hnf', hτ'_eval⟩ ↦ ?_⟩
  exact Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent hcf
    ((eqvGen_amalgStep_iff_amalgTermEval_eq hm).mpr (hτ'_eval.trans hτ_eval.symm)) hnf' hnf

/-- Canonical normal-form representative in `L.Term (AmalgUnion m)` of `α : amalgFreeProd m`. -/
noncomputable def amalgNormalForm [L.IsAlgebraic] [Small.{max u w} I] [Nonempty I]
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) (α : amalgFreeProd m) : L.Term (AmalgUnion m) :=
  (existsUnique_amalgNormalForm hm hconf hstar hdstar htstar α).choose

/-- `amalgNormalForm` is an `AmalgStep R m`-normal form evaluating to `α`. -/
theorem amalgNormalForm_spec [L.IsAlgebraic] [Small.{max u w} I] [Nonempty I]
    {m : ∀ i, B ⟶ A i} (hm : ∀ i, Function.Injective (m i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) (α : amalgFreeProd m) :
    Relation.IsNormalForm (AmalgStep R m) (amalgNormalForm hm hconf hstar hdstar htstar α) ∧
      amalgTermEval m (amalgNormalForm hm hconf hstar hdstar htstar α) = α :=
  (existsUnique_amalgNormalForm hm hconf hstar hdstar htstar α).choose_spec.1

end NormalFormTheorem

section NormalFormFunctoriality

variable {R : Set (L.Term ℕ × L.Term ℕ)} {I J : Type*}
  {B : VarietyAlg (trsVariety.{u, w} R)}
  {A : I → VarietyAlg (trsVariety.{u, w} R)} {A' : J → VarietyAlg (trsVariety.{u, w} R)}

/-- Map `AmalgUnion m → AmalgUnion m'` induced by an index map `ι : I → J` and compatible factor
morphisms `e : ∀ i, A i ⟶ A' (ι i)`. -/
def amalgUnionMap {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j} (ι : I → J)
    (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i)) :
    AmalgUnion m → AmalgUnion m' :=
  Quot.lift
    (fun s ↦ match s with | .inl b => amalgInB m' b | .inr p => amalgIn m' (ι p.1) (e p.1 p.2))
    fun _ _ ⟨i, b, hx, hy⟩ ↦ by
      subst hx hy
      have hb : e i (m i b) = m' (ι i) b := DFunLike.congr_fun (hcomm i) b
      dsimp only; rw [hb, amalgIn_m]

/-- `amalgUnionMap` maps `amalgInB m b` to `amalgInB m' b`. -/
@[simp, grind =] theorem amalgUnionMap_amalgInB {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (ι : I → J) (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i)) (b : B) :
    amalgUnionMap ι e hcomm (amalgInB m b) = amalgInB m' b := rfl

/-- `amalgUnionMap` maps `amalgIn m i a` to `amalgIn m' (ι i) (e i a)`. -/
@[simp, grind =] theorem amalgUnionMap_amalgIn {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (ι : I → J) (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i)) (i : I) (a : A i) :
    amalgUnionMap ι e hcomm (amalgIn m i a) = amalgIn m' (ι i) (e i a) := rfl

/-- When `ι`, all `m' j`, and all `e i` are injective, `amalgUnionMap ι e hcomm` is injective. -/
theorem amalgUnionMap_injective {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (hm' : ∀ j, Function.Injective (m' j)) {ι : I → J} (hι : Function.Injective ι)
    {e : ∀ i, A i ⟶ A' (ι i)} (he : ∀ i, Function.Injective (e i))
    (hcomm : ∀ i, m i ≫ e i = m' (ι i)) :
    Function.Injective (amalgUnionMap ι e hcomm) := by
  have hm : ∀ i, Function.Injective (m i) := fun i b₁ b₂ hb ↦ hm' (ι i) <| by
    rw [← DFunLike.congr_fun (hcomm i) b₁, ← DFunLike.congr_fun (hcomm i) b₂]
    exact congrArg (e i) hb
  intro q₁ q₂
  refine Quot.inductionOn q₁ fun s₁ ↦ Quot.inductionOn q₂ fun s₂ hs ↦
    (quot_amalgGlueRel_eq_iff hm).mpr ?_
  rcases s₁ with b₁ | ⟨i₁, a₁⟩ <;> rcases s₂ with b₂ | ⟨i₂, a₂⟩
  · exact amalgInB_injective hm' hs
  · have hm'_eq : m' (ι i₂) b₁ = e i₂ a₂ := (amalgIn_eq_amalgInB_iff hm').mp hs.symm
    rw [← DFunLike.congr_fun (hcomm i₂) b₁] at hm'_eq
    exact he i₂ hm'_eq
  · have hm'_eq : m' (ι i₁) b₂ = e i₁ a₁ := (amalgIn_eq_amalgInB_iff hm').mp hs
    rw [← DFunLike.congr_fun (hcomm i₁) b₂] at hm'_eq
    exact he i₁ hm'_eq
  · by_cases hi : i₁ = i₂
    · subst hi
      exact Or.inl (Sigma.ext rfl (heq_of_eq (he i₁ (amalgIn_injective hm' (ι i₁) hs))))
    · obtain ⟨b, hb₁, hb₂⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm' (hι.ne hi)).mp hs
      rw [← DFunLike.congr_fun (hcomm i₁) b] at hb₁
      rw [← DFunLike.congr_fun (hcomm i₂) b] at hb₂
      exact Or.inr ⟨b, he i₁ hb₁, he i₂ hb₂⟩

section NormalFormFunctorialityAlg

variable [L.IsAlgebraic] [Small.{max u w} I] [Small.{max u w} J]

/-- Induced morphism `amalgFreeProd m ⟶ amalgFreeProd m'` in `VarietyAlg (trsVariety R)`. -/
noncomputable def amalgMap {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j} (ι : I → J)
    (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i)) :
    amalgFreeProd m ⟶ amalgFreeProd m' :=
  amalgDesc m (amalgBase m') (fun i ↦ e i ≫ amalgCoproj m' (ι i)) fun i ↦ by
    rw [← Category.assoc, hcomm i, amalgCoproj_comp]

/-- `amalgMap` commutes with `amalgTermEval` and `Term.relabel (amalgUnionMap ι e hcomm)`. -/
theorem amalgMap_amalgTermEval {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j} (ι : I → J)
    (e : ∀ i, A i ⟶ A' (ι i)) (hcomm : ∀ i, m i ≫ e i = m' (ι i))
    (t : L.Term (AmalgUnion m)) :
    amalgMap ι e hcomm (amalgTermEval m t) =
      amalgTermEval m' (t.relabel (amalgUnionMap ι e hcomm)) := by
  induction t with
  | var q =>
    refine Quot.inductionOn q fun s ↦ ?_
    rcases s with b | ⟨i, a⟩
    · exact amalgDesc_amalgBase m _ _ _ b
    · exact amalgDesc_amalgCoproj m _ _ _ i a
  | func fn ts ih =>
    simp only [amalgTermEval_apply, Term.relabel, Term.realize_func]
    rw [HomClass.map_fun (amalgMap ι e hcomm)]
    exact congrArg (Structure.funMap fn) (funext ih)

omit [L.IsAlgebraic] [Small.{max u w} I] [Small.{max u w} J] in
/-- Along injective `ι`, `m' j`, and `e i`, `Term.relabel (amalgUnionMap ι e hcomm)` preserves
`AmalgStep`-normal forms. -/
theorem isNormalForm_relabel_amalgUnionMap [Nonempty I] {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (hm' : ∀ j, Function.Injective (m' j)) {ι : I → J} (hι : Function.Injective ι)
    {e : ∀ i, A i ⟶ A' (ι i)} (he : ∀ i, Function.Injective (e i))
    (hcomm : ∀ i, m i ≫ e i = m' (ι i)) (hstar : SatisfiesCondStar R)
    {t : L.Term (AmalgUnion m)} (ht : Relation.IsNormalForm (AmalgStep R m) t) :
    Relation.IsNormalForm (AmalgStep R m') (t.relabel (amalgUnionMap ι e hcomm)) := by
  classical
  have hg : Function.Injective (amalgUnionMap ι e hcomm) := amalgUnionMap_injective hm' hι he hcomm
  have hm : ∀ i, Function.Injective (m i) := fun i b₁ b₂ hb ↦ hm' (ι i) <| by
    rw [← DFunLike.congr_fun (hcomm i) b₁, ← DFunLike.congr_fun (hcomm i) b₂]
    exact congrArg (e i) hb
  have hpull_factor : ∀ {n : ℕ} (xs : Fin n → AmalgUnion m) (j : J) (a' : Fin n → A' j),
      (∀ k, amalgUnionMap ι e hcomm (xs k) = amalgIn m' j (a' k)) →
      ∃ (i₀ : I) (as : Fin n → A i₀), ∀ k, xs k = amalgIn m i₀ (as k) := by
    intro n xs j a' hgx
    by_cases hallB : ∀ k : Fin n, ∃ b : B, xs k = amalgInB m b
    · choose bs hbs using hallB
      obtain ⟨i₀⟩ := ‹Nonempty I›
      exact ⟨i₀, fun k ↦ m i₀ (bs k), fun k ↦ (hbs k).trans (amalgIn_m m i₀ (bs k)).symm⟩
    · push Not at hallB
      obtain ⟨k₀, hk₀⟩ := hallB
      obtain ⟨i₀, a₀, hxs₀⟩ := exists_amalgIn m (xs k₀)
      have hji₀ : j = ι i₀ := by
        by_contra hne
        have heq_in : amalgIn m' (ι i₀) (e i₀ a₀) = amalgIn m' j (a' k₀) :=
          (amalgUnionMap_amalgIn ι e hcomm i₀ a₀).symm.trans
            ((congrArg (amalgUnionMap ι e hcomm) hxs₀).trans (hgx k₀))
        obtain ⟨b, hb₁, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm' (Ne.symm hne)).mp heq_in
        rw [← DFunLike.congr_fun (hcomm i₀) b] at hb₁
        exact hk₀ b (hxs₀.symm.trans (he i₀ hb₁ ▸ amalgIn_m m i₀ b))
      subst hji₀
      have hall : ∀ k : Fin n, ∃ ak : A i₀, xs k = amalgIn m i₀ ak := fun k ↦ by
        obtain ⟨ik, ak, hxk⟩ := exists_amalgIn m (xs k)
        by_cases hik : ik = i₀
        · subst hik; exact ⟨ak, hxk.symm⟩
        · have heq_in : amalgIn m' (ι ik) (e ik ak) = amalgIn m' (ι i₀) (a' k) :=
            (amalgUnionMap_amalgIn ι e hcomm ik ak).symm.trans
              ((congrArg (amalgUnionMap ι e hcomm) hxk).trans (hgx k))
          obtain ⟨b, hb₁, _⟩ := (amalgIn_eq_amalgIn_iff_of_ne hm' (hι.ne hik)).mp heq_in
          rw [← DFunLike.congr_fun (hcomm ik) b] at hb₁
          exact ⟨m i₀ b, hxk.symm.trans ((he ik hb₁ ▸ amalgIn_m m ik b).trans
            (amalgIn_m m i₀ b).symm)⟩
      choose as has using hall
      exact ⟨i₀, as, has⟩
  induction t with
  | var x =>
    intro u' hu'
    dsimp only [Term.relabel] at hu'
    generalize heq : (Term.var (amalgUnionMap ι e hcomm x) : L.Term (AmalgUnion m')) = s₀ at hu'
    cases hu' with
    | @trsRoot l r hlr σ =>
      have hsz1 : termSize (l.subst σ) = 1 := by rw [← heq]; rfl
      have hsz2 := (two_le_termSize_lhs_of_satisfiesCondStar hstar hlr).trans
        (termSize_le_termSize_subst σ l)
      omega
    | constNorm hν c =>
      have hx : x = amalgInB m (c : B) := hg (Term.var.inj heq)
      subst hx; exact ht c.term (.constNorm hν c)
    | opEvalInj _ _ _ _ _ => cases heq
    | opEvalNonInj _ _ _ _ => cases heq
    | cong _ _ _ _ => cases heq
  | @func n f ts ih =>
    have hts_nf : ∀ k, Relation.IsNormalForm (AmalgStep R m) (ts k) := fun k u hu ↦
      ht (.func f (Function.update ts k u)) (.cong f ts k hu)
    intro u' hu'
    generalize heq : (Term.func f ts).relabel (amalgUnionMap ι e hcomm) = s₀ at hu'
    cases hu' with
    | @trsRoot l r hlr σ =>
      have hstep : TrsStep R ((Term.func f ts).relabel (amalgUnionMap ι e hcomm)) (r.subst σ) :=
        heq ▸ TrsStep.root hlr σ
      obtain ⟨s', _, hs'⟩ := (trsStep_relabel_iff_of_injective hstar hg).mp hstep
      exact ht s' (amalgStep_of_trsStep hs')
    | constNorm _ _ => simp [Term.relabel] at heq
    | @opEvalInj hν _ hn _ j a' =>
      simp only [Term.relabel, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hts⟩
      have hts' : (fun k ↦ (ts k).relabel (amalgUnionMap ι e hcomm)) =
          fun k ↦ atomOf m' j (a' k) := eq_of_heq hts
      have hchild_in : ∀ k : Fin n, ∃ x : AmalgUnion m,
          ts k = normVar m x ∧ amalgUnionMap ι e hcomm x = amalgIn m' j (a' k) := fun k ↦ by
        have hk := congrFun hts' k
        dsimp only [atomOf, normVar] at hk
        split_ifs at hk with hc
        · cases htk : ts k with
          | var x => simp [htk, Term.relabel, Constants.term] at hk
          | @func m_ar fn us =>
            simp only [htk, Term.relabel, Constants.term, Term.func.injEq] at hk
            rcases hk with ⟨rfl, rfl, _⟩
            refine ⟨amalgInB m (hc.choose : B), ?_, ?_⟩
            · rw [normVar_amalgInB_const hm hν hc.choose]
              exact congrArg (Term.func hc.choose) (funext finZeroElim)
            · simpa using hc.choose_spec
        · cases htk : ts k with
          | var x =>
            simp only [htk, Term.relabel, Term.var.injEq] at hk
            refine ⟨x, ?_, hk⟩
            symm; refine normVar_of_not_exists_const m x fun ⟨c, hc'⟩ ↦ hc ⟨c, ?_⟩
            rw [← hk, ← hc']; rfl
          | func _ _ => simp [htk, Term.relabel] at hk
      choose xs hxs using hchild_in
      obtain ⟨i₀, as, has⟩ := hpull_factor xs j a' fun k ↦ (hxs k).2
      have hts_atom : ts = fun k ↦ atomOf m i₀ (as k) := funext fun k ↦ by
        rw [(hxs k).1, has k, ← atomOf_def]
      exact ht (atomOf m i₀ (Structure.funMap f as)) (hts_atom ▸ AmalgStep.opEvalInj hν hn f i₀ as)
    | @opEvalNonInj hν _ _ j a' =>
      simp only [Term.relabel, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hts⟩
      have hts' : (fun k ↦ (ts k).relabel (amalgUnionMap ι e hcomm)) =
          fun k ↦ .var (amalgIn m' j (a' k)) := eq_of_heq hts
      have hchild_var : ∀ k : Fin n, ∃ x : AmalgUnion m,
          ts k = .var x ∧ amalgUnionMap ι e hcomm x = amalgIn m' j (a' k) := fun k ↦ by
        have hk := congrFun hts' k
        cases htk : ts k with
        | var x => exact ⟨x, rfl, Term.var.inj (L := L) (by simpa [htk, Term.relabel] using hk)⟩
        | func _ _ => simp [htk, Term.relabel] at hk
      choose xs hxs using hchild_var
      obtain ⟨i₀, as, has⟩ := hpull_factor xs j a' fun k ↦ (hxs k).2
      have hts_var : ts = fun k ↦ .var (amalgIn m i₀ (as k)) := funext fun k ↦ by
        rw [(hxs k).1, has k]
      exact ht (.var (amalgIn m i₀ (Structure.funMap f as)))
        (hts_var ▸ AmalgStep.opEvalNonInj hν f i₀ as)
    | @cong _ _ ts' k v' hck =>
      simp only [Term.relabel, Term.func.injEq] at heq
      rcases heq with ⟨rfl, rfl, hts⟩
      have hts' : (fun j ↦ (ts j).relabel (amalgUnionMap ι e hcomm)) = ts' := eq_of_heq hts
      subst hts'; exact ih k (hts_nf k) v' hck

/-- Along injective `ι`, `m' j`, and `e i`, the normal form of `amalgMap ι e hcomm α` is
`(amalgNormalForm ... α).relabel (amalgUnionMap ι e hcomm)`. -/
theorem amalgNormalForm_amalgMap [Nonempty I] [Nonempty J]
    {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (hm' : ∀ j, Function.Injective (m' j)) {ι : I → J} (hι : Function.Injective ι)
    {e : ∀ i, A i ⟶ A' (ι i)} (he : ∀ i, Function.Injective (e i))
    (hcomm : ∀ i, m i ≫ e i = m' (ι i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) (α : amalgFreeProd m) :
    amalgNormalForm hm' hconf hstar hdstar htstar (amalgMap ι e hcomm α) =
      (amalgNormalForm (fun i b₁ b₂ hb ↦ hm' (ι i) <| by
          rw [← DFunLike.congr_fun (hcomm i) b₁, ← DFunLike.congr_fun (hcomm i) b₂]
          exact congrArg (e i) hb)
        hconf hstar hdstar htstar α).relabel (amalgUnionMap ι e hcomm) := by
  have hm : ∀ i, Function.Injective (m i) := fun i b₁ b₂ hb ↦ hm' (ι i) <| by
    rw [← DFunLike.congr_fun (hcomm i) b₁, ← DFunLike.congr_fun (hcomm i) b₂]
    exact congrArg (e i) hb
  obtain ⟨hnf, heval⟩ := amalgNormalForm_spec hm hconf hstar hdstar htstar α
  symm
  refine (existsUnique_amalgNormalForm hm' hconf hstar hdstar htstar (amalgMap ι e hcomm α)).unique
    ⟨isNormalForm_relabel_amalgUnionMap hm' hι he hcomm hstar hnf, ?_⟩
    (amalgNormalForm_spec hm' hconf hstar hdstar htstar (amalgMap ι e hcomm α))
  rw [← amalgMap_amalgTermEval, heval]

/-- Along injective `ι`, `m' j`, and `e i`, `amalgMap ι e hcomm` is injective. -/
theorem amalgMap_injective [Nonempty I] [Nonempty J]
    {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j}
    (hm' : ∀ j, Function.Injective (m' j)) {ι : I → J} (hι : Function.Injective ι)
    {e : ∀ i, A i ⟶ A' (ι i)} (he : ∀ i, Function.Injective (e i))
    (hcomm : ∀ i, m i ≫ e i = m' (ι i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) :
    Function.Injective (amalgMap ι e hcomm) := by
  have hm : ∀ i, Function.Injective (m i) := fun i b₁ b₂ hb ↦ hm' (ι i) <| by
    rw [← DFunLike.congr_fun (hcomm i) b₁, ← DFunLike.congr_fun (hcomm i) b₂]
    exact congrArg (e i) hb
  intro α₁ α₂ hα
  have hnf_eq : (amalgNormalForm hm hconf hstar hdstar htstar α₁).relabel
        (amalgUnionMap ι e hcomm) =
      (amalgNormalForm hm hconf hstar hdstar htstar α₂).relabel (amalgUnionMap ι e hcomm) := by
    rw [← amalgNormalForm_amalgMap hm' hι he hcomm hconf hstar hdstar htstar α₁,
      ← amalgNormalForm_amalgMap hm' hι he hcomm hconf hstar hdstar htstar α₂, hα]
  have hτ := relabel_injective (amalgUnionMap_injective hm' hι he hcomm) hnf_eq
  rw [← (amalgNormalForm_spec hm hconf hstar hdstar htstar α₁).2,
    ← (amalgNormalForm_spec hm hconf hstar hdstar htstar α₂).2, hτ]

/-- An element `β : amalgFreeProd m'` lies in `Set.range (amalgMap ι e hcomm)` iff every variable
occurring in its `AmalgStep R m'`-normal form lies in `Set.range (amalgUnionMap ι e hcomm)`. -/
theorem mem_range_amalgMap_iff_varFinset_subset [Nonempty I] [Nonempty J]
    {m : ∀ i, B ⟶ A i} {m' : ∀ j, B ⟶ A' j} [DecidableEq (AmalgUnion m')]
    (hm' : ∀ j, Function.Injective (m' j)) {ι : I → J} (hι : Function.Injective ι)
    {e : ∀ i, A i ⟶ A' (ι i)} (he : ∀ i, Function.Injective (e i))
    (hcomm : ∀ i, m i ≫ e i = m' (ι i))
    (hconf : Relation.IsConfluent (TrsStep R (α := ℕ)))
    (hstar : SatisfiesCondStar R)
    (hdstar : SatisfiesCondDoubleStar (trsVariety.{u, w} R))
    (htstar : SatisfiesCondTripleStar R) (β : amalgFreeProd m') :
    β ∈ Set.range (amalgMap ι e hcomm) ↔
      ∀ x ∈ (amalgNormalForm hm' hconf hstar hdstar htstar β).varFinset,
        x ∈ Set.range (amalgUnionMap ι e hcomm) := by
  let g := amalgUnionMap ι e hcomm
  refine ⟨fun ⟨α, hα⟩ x hx ↦ ?_, fun hsub ↦ ?_⟩
  · subst hα
    rw [amalgNormalForm_amalgMap hm' hι he hcomm hconf hstar hdstar htstar α] at hx
    have hvr : ∀ u : L.Term (AmalgUnion m), ∀ y ∈ (u.relabel g).varFinset, y ∈ Set.range g := by
      intro u; induction u with
      | var z =>
        intro y hy; simp only [Term.relabel, Term.varFinset, Finset.mem_singleton] at hy
        exact ⟨z, hy.symm⟩
      | func _ _ ih =>
        intro y hy; obtain ⟨k, _, hyk⟩ := Finset.mem_biUnion.mp hy; exact ih k y hyk
    exact hvr _ x hx
  · obtain ⟨τ₀, hτ₀⟩ := exists_relabel_of_varFinset_subset hsub
    refine ⟨amalgTermEval m τ₀, ?_⟩
    rw [amalgMap_amalgTermEval, hτ₀]
    exact (amalgNormalForm_spec hm' hconf hstar hdstar htstar β).2

end NormalFormFunctorialityAlg

end NormalFormFunctoriality

end AmalgamatedRewriting

end Papers.arxiv_2308_04747
