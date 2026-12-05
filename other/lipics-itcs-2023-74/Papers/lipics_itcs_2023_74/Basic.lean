module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Foundations for Hazard-Free Computation and Communication Complexity

This module defines the three-valued Kleene logic (`Option Bool`, where `none` represents the
unstable/undefined value `u`, `some false` represents `0`, and `some true` represents `1`),
resolutions, the instability partial order, hazard-free extensions of Boolean functions,
prime implicants and prime implicates, De Morgan formula size/depth measures, and leaf-count
communication complexity (`emonorect`), including the duplicate-submatrix invariance
(Proposition 16).
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Ternary strings, resolutions, and the instability order -/

/-- A ternary string of length `n` over `{0, u, 1}`, represented as `Fin n → Option Bool`
where `none` is `u`, `some false` is `0`, and `some true` is `1`. -/
public abbrev TernaryString (n : ℕ) : Type := Fin n → Option Bool

/-- A single-bit Kleene approximation / instability order: `none ≤ some b` and `x ≤ x`. -/
@[expose] public def BitInstabLe (x y : Option Bool) : Prop :=
  ∀ b : Bool, x = some b → y = some b

/-- Pointwise instability order on ternary strings: `α` is at most as stable as `β`
(`u ≤ 0`, `u ≤ 1`). -/
@[expose] public def InstabLe {n : ℕ} (α β : TernaryString n) : Prop :=
  ∀ i : Fin n, BitInstabLe (α i) (β i)

/-- A binary string `a` is a resolution of a ternary string `α` if it agrees with `α` on all
stable (non-`u`) coordinates. -/
@[expose] public def IsResolution {n : ℕ} (α : TernaryString n) (a : BitString n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, α i = some b → a i = b

/-- Embed a binary string into ternary strings by marking every bit stable. -/
@[expose] public def ofBitString {n : ℕ} (a : BitString n) : TernaryString n :=
  fun i => some (a i)

/-- Every ternary string has at least one resolution (e.g. replacing every `u` with `false`). -/
@[expose] public def defaultResolution {n : ℕ} (α : TernaryString n) : BitString n :=
  fun i => (α i).getD false

public theorem isResolution_iff {n : ℕ} (α : TernaryString n) (a : BitString n) :
    IsResolution α a ↔ ∀ i : Fin n, ∀ b : Bool, α i = some b → a i = b :=
  Iff.rfl

@[simp] public theorem isResolution_zero (α : TernaryString 0) (a : BitString 0) :
    IsResolution α a :=
  fun i => i.elim0

@[simp] public theorem ofBitString_apply {n : ℕ} (a : BitString n) (i : Fin n) :
    ofBitString a i = some (a i) :=
  rfl

public theorem defaultResolution_apply {n : ℕ} (α : TernaryString n) (i : Fin n) :
    defaultResolution α i = (α i).getD false :=
  rfl

public theorem isResolution_defaultResolution {n : ℕ} (α : TernaryString n) :
    IsResolution α (defaultResolution α) := by
  intro i b h
  simp [defaultResolution, h]

public theorem exists_isResolution {n : ℕ} (α : TernaryString n) :
    ∃ a : BitString n, IsResolution α a :=
  ⟨defaultResolution α, isResolution_defaultResolution α⟩

public theorem bitInstabLe_refl (x : Option Bool) : BitInstabLe x x :=
  fun _ h => h

public theorem bitInstabLe_none (x : Option Bool) : BitInstabLe none x :=
  fun _ h => nomatch h

public theorem bitInstabLe_some_iff {b : Bool} {y : Option Bool} :
    BitInstabLe (some b) y ↔ y = some b :=
  ⟨fun h => h b rfl, fun hy _ hb => by cases hb; exact hy⟩

public theorem bitInstabLe_trans {x y z : Option Bool}
    (hxy : BitInstabLe x y) (hyz : BitInstabLe y z) : BitInstabLe x z :=
  fun b hb => hyz b (hxy b hb)

public theorem bitInstabLe_antisymm {x y : Option Bool}
    (hxy : BitInstabLe x y) (hyx : BitInstabLe y x) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact hyx b rfl
  | some b => exact (hxy b rfl).symm

public theorem instabLe_refl {n : ℕ} (α : TernaryString n) : InstabLe α α :=
  fun _ => bitInstabLe_refl _

public theorem instabLe_trans {n : ℕ} {α β γ : TernaryString n}
    (h₁ : InstabLe α β) (h₂ : InstabLe β γ) : InstabLe α γ :=
  fun i => bitInstabLe_trans (h₁ i) (h₂ i)

public theorem instabLe_antisymm {n : ℕ} {α β : TernaryString n}
    (h₁ : InstabLe α β) (h₂ : InstabLe β α) : α = β :=
  funext fun i => bitInstabLe_antisymm (h₁ i) (h₂ i)

public theorem isResolution_iff_instabLe {n : ℕ} (α : TernaryString n) (a : BitString n) :
    IsResolution α a ↔ InstabLe α (ofBitString a) := by
  constructor
  · intro h i b hb
    exact congrArg some (h i b hb)
  · intro h i b hb
    exact Option.some.inj (h i b hb)

public theorem isResolution_ofBitString_iff {n : ℕ} (a b : BitString n) :
    IsResolution (ofBitString a) b ↔ b = a := by
  constructor
  · intro h
    funext i
    exact h i (a i) rfl
  · rintro rfl i c hc
    exact Option.some.inj hc

public theorem isResolution_of_instabLe {n : ℕ} {α β : TernaryString n} {a : BitString n}
    (hαβ : InstabLe α β) (ha : IsResolution β a) : IsResolution α a :=
  fun i b hb => ha i b (hαβ i b hb)

/-- The number of stable (non-`u`) coordinates of a ternary string. -/
@[expose] public def stableCount {n : ℕ} (α : TernaryString n) : ℕ :=
  (Finset.univ.filter fun i => (α i).isSome).card

public theorem stableCount_eq_card {n : ℕ} (α : TernaryString n) :
    stableCount α = (Finset.univ.filter fun i => (α i).isSome).card :=
  rfl

@[simp] public theorem stableCount_zero (α : TernaryString 0) : stableCount α = 0 := by
  simp [stableCount]

@[simp] public theorem stableCount_ofBitString {n : ℕ} (a : BitString n) :
    stableCount (ofBitString a) = n := by
  simp [stableCount, ofBitString]

public theorem stableCount_le_of_instabLe {n : ℕ} {α β : TernaryString n}
    (h : InstabLe α β) : stableCount α ≤ stableCount β := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hi ⊢
  obtain ⟨b, hb⟩ := hi
  exact ⟨b, h i b hb⟩

public theorem eq_of_instabLe_of_stableCount_eq {n : ℕ} {α β : TernaryString n}
    (h : InstabLe α β) (hcard : stableCount α = stableCount β) : α = β := by
  have hsub : (Finset.univ.filter fun i => (α i).isSome) ⊆
      (Finset.univ.filter fun i => (β i).isSome) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hi ⊢
    obtain ⟨b, hb⟩ := hi
    exact ⟨b, h i b hb⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  funext i
  cases hβ : β i with
  | none =>
    cases hα : α i with
    | none => rfl
    | some b => exact absurd (h i b hα) (by simp [hβ])
  | some b =>
    have hiβ : i ∈ Finset.univ.filter fun j => (β j).isSome := by simp [hβ]
    rw [← heq] at hiβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hiβ
    obtain ⟨b', hb'⟩ := hiβ
    have hbb := h i b' hb'
    rw [hβ] at hbb
    cases hbb
    exact hb'

/-! ### Kleene three-valued operations and interpretation -/

/-- Kleene three-valued negation (`¬0 = 1`, `¬1 = 0`, `¬u = u`). -/
@[expose] public def kleeneNot : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

/-- Kleene three-valued conjunction (`min` on `0 < u < 1`). -/
@[expose] public def kleeneAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Kleene three-valued disjunction (`max` on `0 < u < 1`). -/
@[expose] public def kleeneOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- The Kleene three-valued interpretation of the De Morgan basis `Boolean.signature`. -/
@[expose] public def kleeneInterpretation : Interpretation Boolean.signature (Option Bool)
  | .const c, _ => some c
  | .not, args => kleeneNot (args 0)
  | .and, args => kleeneAnd (args 0) (args 1)
  | .or, args => kleeneOr (args 0) (args 1)

@[simp] public theorem eval_kleene_input {n : ℕ} (i : Fin n) (α : TernaryString n) :
    (Formula.input i : Formula Boolean.signature n).eval kleeneInterpretation α = α i := rfl

@[simp] public theorem eval_kleene_const {n : ℕ} (c : Bool) (α : TernaryString n) :
    (Formula.const c : Formula Boolean.signature n).eval kleeneInterpretation α = some c := rfl

@[simp] public theorem eval_kleene_not {n : ℕ} (F : Formula Boolean.signature n)
    (α : TernaryString n) :
    F.not.eval kleeneInterpretation α = kleeneNot (F.eval kleeneInterpretation α) := rfl

@[simp] public theorem eval_kleene_and {n : ℕ} (F G : Formula Boolean.signature n)
    (α : TernaryString n) :
    (F.and G).eval kleeneInterpretation α =
      kleeneAnd (F.eval kleeneInterpretation α) (G.eval kleeneInterpretation α) := rfl

@[simp] public theorem eval_kleene_or {n : ℕ} (F G : Formula Boolean.signature n)
    (α : TernaryString n) :
    (F.or G).eval kleeneInterpretation α =
      kleeneOr (F.eval kleeneInterpretation α) (G.eval kleeneInterpretation α) := rfl

public theorem eval_kleene_gate_const {n : ℕ} (c : Bool)
    (args : Fin (Boolean.signature.Arity (.const c)) → Formula Boolean.signature n)
    (α : TernaryString n) :
    (Formula.gate (Boolean.Op.const c) args).eval kleeneInterpretation α = some c := rfl

public theorem eval_kleene_gate_not {n : ℕ}
    (args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature n)
    (α : TernaryString n) :
    (Formula.gate Boolean.Op.not args).eval kleeneInterpretation α =
      kleeneNot ((args 0).eval kleeneInterpretation α) := rfl

public theorem eval_kleene_gate_and {n : ℕ}
    (args : Fin (Boolean.signature.Arity .and) → Formula Boolean.signature n)
    (α : TernaryString n) :
    (Formula.gate Boolean.Op.and args).eval kleeneInterpretation α =
      kleeneAnd ((args 0).eval kleeneInterpretation α)
        ((args 1).eval kleeneInterpretation α) := rfl

public theorem eval_kleene_gate_or {n : ℕ}
    (args : Fin (Boolean.signature.Arity .or) → Formula Boolean.signature n)
    (α : TernaryString n) :
    (Formula.gate Boolean.Op.or args).eval kleeneInterpretation α =
      kleeneOr ((args 0).eval kleeneInterpretation α)
        ((args 1).eval kleeneInterpretation α) := rfl

@[simp] public theorem kleeneNot_none : kleeneNot none = none := rfl

public theorem kleeneNot_some (b : Bool) : kleeneNot (some b) = some (!b) := rfl

public theorem kleeneAnd_some (a b : Bool) : kleeneAnd (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

public theorem kleeneOr_some (a b : Bool) : kleeneOr (some a) (some b) = some (a || b) := by
  cases a <;> cases b <;> rfl

public theorem kleeneAnd_false_left (x : Option Bool) :
    kleeneAnd (some false) x = some false := rfl

public theorem kleeneAnd_false_right (x : Option Bool) :
    kleeneAnd x (some false) = some false := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneAnd_true_left (x : Option Bool) :
    kleeneAnd (some true) x = x := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneAnd_true_right (x : Option Bool) :
    kleeneAnd x (some true) = x := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneOr_true_left (x : Option Bool) :
    kleeneOr (some true) x = some true := rfl

public theorem kleeneOr_true_right (x : Option Bool) :
    kleeneOr x (some true) = some true := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneOr_false_left (x : Option Bool) :
    kleeneOr (some false) x = x := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneOr_false_right (x : Option Bool) :
    kleeneOr x (some false) = x := by
  rcases x with _ | (_ | _) <;> rfl

public theorem kleeneNot_mono {x y : Option Bool} (h : BitInstabLe x y) :
    BitInstabLe (kleeneNot x) (kleeneNot y) := by
  cases x with
  | none => exact bitInstabLe_none _
  | some b =>
    rw [bitInstabLe_some_iff.mp h]
    exact bitInstabLe_refl _

public theorem kleeneAnd_mono {x₁ y₁ x₂ y₂ : Option Bool}
    (h₁ : BitInstabLe x₁ y₁) (h₂ : BitInstabLe x₂ y₂) :
    BitInstabLe (kleeneAnd x₁ x₂) (kleeneAnd y₁ y₂) := by
  cases x₁ with
  | none =>
    cases x₂ with
    | none => exact bitInstabLe_none _
    | some b₂ =>
      cases b₂
      · rw [bitInstabLe_some_iff.mp h₂]
        rcases y₁ with _ | (_ | _) <;> simp [kleeneAnd, bitInstabLe_refl]
      · exact bitInstabLe_none _
  | some b₁ =>
    rw [bitInstabLe_some_iff.mp h₁]
    cases b₁
    · simp [kleeneAnd, bitInstabLe_refl]
    · cases x₂ with
      | none => exact bitInstabLe_none _
      | some b₂ =>
        rw [bitInstabLe_some_iff.mp h₂]
        exact bitInstabLe_refl _

public theorem kleeneOr_mono {x₁ y₁ x₂ y₂ : Option Bool}
    (h₁ : BitInstabLe x₁ y₁) (h₂ : BitInstabLe x₂ y₂) :
    BitInstabLe (kleeneOr x₁ x₂) (kleeneOr y₁ y₂) := by
  cases x₁ with
  | none =>
    cases x₂ with
    | none => exact bitInstabLe_none _
    | some b₂ =>
      cases b₂
      · exact bitInstabLe_none _
      · rw [bitInstabLe_some_iff.mp h₂]
        rcases y₁ with _ | (_ | _) <;> simp [kleeneOr, bitInstabLe_refl]
  | some b₁ =>
    rw [bitInstabLe_some_iff.mp h₁]
    cases b₁
    · cases x₂ with
      | none => exact bitInstabLe_none _
      | some b₂ =>
        rw [bitInstabLe_some_iff.mp h₂]
        exact bitInstabLe_refl _
    · simp [kleeneOr, bitInstabLe_refl]

public theorem kleeneNot_eq_some_iff {x : Option Bool} {b : Bool} :
    kleeneNot x = some b ↔ x = some (!b) := by
  rcases x with _ | (_ | _) <;> cases b <;> decide

public theorem kleeneAnd_eq_true_iff {x y : Option Bool} :
    kleeneAnd x y = some true ↔ x = some true ∧ y = some true := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

public theorem kleeneAnd_eq_false_iff {x y : Option Bool} :
    kleeneAnd x y = some false ↔ x = some false ∨ y = some false := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

public theorem kleeneOr_eq_true_iff {x y : Option Bool} :
    kleeneOr x y = some true ↔ x = some true ∨ y = some true := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

public theorem kleeneOr_eq_false_iff {x y : Option Bool} :
    kleeneOr x y = some false ↔ x = some false ∧ y = some false := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> decide

public theorem eval_kleene_ofBitString {n : ℕ} (F : Formula Boolean.signature n)
    (a : BitString n) :
    F.eval kleeneInterpretation (ofBitString a) = some (F.eval Boolean.interpretation a) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const c => rfl
    | not =>
      simp [Formula.eval_gate, kleeneInterpretation, Boolean.interpretation, ih 0, kleeneNot_some]
    | and =>
      simp [Formula.eval_gate, kleeneInterpretation, Boolean.interpretation, ih 0, ih 1,
        kleeneAnd_some]
    | or =>
      simp [Formula.eval_gate, kleeneInterpretation, Boolean.interpretation, ih 0, ih 1,
        kleeneOr_some]

public theorem eval_kleene_mono {n : ℕ} (F : Formula Boolean.signature n)
    {α β : TernaryString n} (h : InstabLe α β) :
    BitInstabLe (F.eval kleeneInterpretation α) (F.eval kleeneInterpretation β) := by
  induction F with
  | input i => exact h i
  | gate op args ih =>
    cases op with
    | const c => exact bitInstabLe_refl _
    | not => exact kleeneNot_mono (ih 0)
    | and => exact kleeneAnd_mono (ih 0) (ih 1)
    | or => exact kleeneOr_mono (ih 0) (ih 1)

/-! ### Hazard-free extension, implicants, and implicates -/

/-- The hazard-free extension `f̃ : {0, u, 1}^n → {0, u, 1}` of a Boolean function `f` (Eq. 1):
it outputs `some b` iff all resolutions of `α` evaluate to `b`, and `none` otherwise. -/
@[expose] public noncomputable def hazardFreeExt {n : ℕ} (f : BooleanFunction n)
    (α : TernaryString n) : Option Bool :=
  @ite _ (∀ a : BitString n, IsResolution α a → f a = true) (Classical.propDecidable _)
    (some true)
    (@ite _ (∀ a : BitString n, IsResolution α a → f a = false) (Classical.propDecidable _)
      (some false) none)

public theorem hazardFreeExt_eq_some_iff {n : ℕ} (f : BooleanFunction n)
    (α : TernaryString n) (b : Bool) :
    hazardFreeExt f α = some b ↔ ∀ a : BitString n, IsResolution α a → f a = b := by
  classical
  obtain ⟨a₀, ha₀⟩ := exists_isResolution α
  cases b with
  | true =>
    simp only [hazardFreeExt]
    split_ifs with h₁ h₂
    · exact iff_of_true rfl h₁
    · exact iff_of_false (by decide) h₁
    · exact iff_of_false (by decide) h₁
  | false =>
    simp only [hazardFreeExt]
    split_ifs with h₁ h₂
    · constructor
      · intro h; cases h
      · intro hf
        have ht := h₁ a₀ ha₀
        have hf0 := hf a₀ ha₀
        rw [ht] at hf0
        cases hf0
    · exact iff_of_true rfl h₂
    · exact iff_of_false (by decide) h₂

public theorem hazardFreeExt_eq_none_iff {n : ℕ} (f : BooleanFunction n)
    (α : TernaryString n) :
    hazardFreeExt f α = none ↔
      (∃ a : BitString n, IsResolution α a ∧ f a = true) ∧
      (∃ b : BitString n, IsResolution α b ∧ f b = false) := by
  have h1 := hazardFreeExt_eq_some_iff f α true
  have h0 := hazardFreeExt_eq_some_iff f α false
  constructor
  · intro h
    have hn1 : ¬∀ a, IsResolution α a → f a = true := fun hall => by
      have := h1.mpr hall; rw [h] at this; cases this
    have hn0 : ¬∀ a, IsResolution α a → f a = false := fun hall => by
      have := h0.mpr hall; rw [h] at this; cases this
    push Not at hn1 hn0
    obtain ⟨b, hb, hbf⟩ := hn1
    obtain ⟨a, ha, hat⟩ := hn0
    exact ⟨⟨a, ha, Bool.eq_true_of_not_eq_false hat⟩,
      ⟨b, hb, Bool.eq_false_of_not_eq_true hbf⟩⟩
  · rintro ⟨⟨a, ha, hat⟩, ⟨b, hb, hbf⟩⟩
    cases hv : hazardFreeExt f α with
    | none => rfl
    | some c =>
      have hall := (hazardFreeExt_eq_some_iff f α c).mp hv
      cases c
      · have := hall a ha; rw [hat] at this; cases this
      · have := hall b hb; rw [hbf] at this; cases this

public theorem hazardFreeExt_ofBitString {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    hazardFreeExt f (ofBitString a) = some (f a) := by
  rw [hazardFreeExt_eq_some_iff]
  intro b hb
  rw [(isResolution_ofBitString_iff a b).mp hb]

public theorem hazardFreeExt_mono {n : ℕ} (f : BooleanFunction n)
    {α β : TernaryString n} (h : InstabLe α β) :
    BitInstabLe (hazardFreeExt f α) (hazardFreeExt f β) := by
  intro b hb
  rw [hazardFreeExt_eq_some_iff] at hb ⊢
  exact fun a ha => hb a (isResolution_of_instabLe h ha)

/-- For any formula computing `f` on Boolean inputs, its Kleene evaluation always approximates
`hazardFreeExt f` (it can only be less stable, never contradict a stable value). -/
public theorem eval_kleene_instabLe_hazardFreeExt {n : ℕ} {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : F.Computes Boolean.interpretation f)
    (α : TernaryString n) :
    BitInstabLe (F.eval kleeneInterpretation α) (hazardFreeExt f α) := by
  intro b hb
  rw [hazardFreeExt_eq_some_iff]
  intro a ha
  have hle : InstabLe α (ofBitString a) := (isResolution_iff_instabLe α a).mp ha
  have hev := eval_kleene_mono F hle b hb
  rw [eval_kleene_ofBitString, hF a] at hev
  exact Option.some.inj hev

/-- An implicant of `f` is a ternary string `α` with `f̃(α) = 1`. -/
@[expose] public def IsImplicant {n : ℕ} (f : BooleanFunction n) (α : TernaryString n) : Prop :=
  hazardFreeExt f α = some true

/-- An implicate of `f` is a ternary string `β` with `f̃(β) = 0`. -/
@[expose] public def IsImplicate {n : ℕ} (f : BooleanFunction n) (β : TernaryString n) : Prop :=
  hazardFreeExt f β = some false

public theorem isImplicant_iff {n : ℕ} (f : BooleanFunction n) (α : TernaryString n) :
    IsImplicant f α ↔ hazardFreeExt f α = some true :=
  Iff.rfl

public theorem isImplicate_iff {n : ℕ} (f : BooleanFunction n) (β : TernaryString n) :
    IsImplicate f β ↔ hazardFreeExt f β = some false :=
  Iff.rfl

/-- A prime implicant is an implicant minimal with respect to the instability order. -/
@[expose] public def IsPrimeImplicant {n : ℕ} (f : BooleanFunction n)
    (α : TernaryString n) : Prop :=
  IsImplicant f α ∧ ∀ α' : TernaryString n, IsImplicant f α' → InstabLe α' α → α' = α

/-- A prime implicate is an implicate minimal with respect to the instability order. -/
@[expose] public def IsPrimeImplicate {n : ℕ} (f : BooleanFunction n)
    (β : TernaryString n) : Prop :=
  IsImplicate f β ∧ ∀ β' : TernaryString n, IsImplicate f β' → InstabLe β' β → β' = β

/-- Below every implicant there is a prime implicant. -/
public theorem exists_isPrimeImplicant_le {n : ℕ} (f : BooleanFunction n)
    {α : TernaryString n} (hα : IsImplicant f α) :
    ∃ α' : TernaryString n, IsPrimeImplicant f α' ∧ InstabLe α' α := by
  suffices ∀ k : ℕ, ∀ γ : TernaryString n, stableCount γ ≤ k → IsImplicant f γ →
      ∃ α', IsPrimeImplicant f α' ∧ InstabLe α' γ from
    this (stableCount α) α le_rfl hα
  intro k
  induction k with
  | zero =>
    intro γ hk hγ
    refine ⟨γ, ⟨hγ, fun γ' _ hle => ?_⟩, instabLe_refl γ⟩
    have hc := stableCount_le_of_instabLe hle
    exact eq_of_instabLe_of_stableCount_eq hle (by omega)
  | succ k ih =>
    intro γ hk hγ
    by_cases hmin : ∀ γ', IsImplicant f γ' → InstabLe γ' γ → γ' = γ
    · exact ⟨γ, ⟨hγ, hmin⟩, instabLe_refl γ⟩
    · push Not at hmin
      obtain ⟨γ', hγ', hle, hne⟩ := hmin
      have hlt : stableCount γ' < stableCount γ := by
        have hcle := stableCount_le_of_instabLe hle
        exact lt_of_le_of_ne hcle (fun heq => hne (eq_of_instabLe_of_stableCount_eq hle heq))
      obtain ⟨α', hα', hα'le⟩ := ih γ' (by omega) hγ'
      exact ⟨α', hα', instabLe_trans hα'le hle⟩

/-- Below every implicate there is a prime implicate. -/
public theorem exists_isPrimeImplicate_le {n : ℕ} (f : BooleanFunction n)
    {β : TernaryString n} (hβ : IsImplicate f β) :
    ∃ β' : TernaryString n, IsPrimeImplicate f β' ∧ InstabLe β' β := by
  suffices ∀ k : ℕ, ∀ γ : TernaryString n, stableCount γ ≤ k → IsImplicate f γ →
      ∃ β', IsPrimeImplicate f β' ∧ InstabLe β' γ from
    this (stableCount β) β le_rfl hβ
  intro k
  induction k with
  | zero =>
    intro γ hk hγ
    refine ⟨γ, ⟨hγ, fun γ' _ hle => ?_⟩, instabLe_refl γ⟩
    have hc := stableCount_le_of_instabLe hle
    exact eq_of_instabLe_of_stableCount_eq hle (by omega)
  | succ k ih =>
    intro γ hk hγ
    by_cases hmin : ∀ γ', IsImplicate f γ' → InstabLe γ' γ → γ' = γ
    · exact ⟨γ, ⟨hγ, hmin⟩, instabLe_refl γ⟩
    · push Not at hmin
      obtain ⟨γ', hγ', hle, hne⟩ := hmin
      have hlt : stableCount γ' < stableCount γ := by
        have hcle := stableCount_le_of_instabLe hle
        exact lt_of_le_of_ne hcle (fun heq => hne (eq_of_instabLe_of_stableCount_eq hle heq))
      obtain ⟨β', hβ', hβ'le⟩ := ih γ' (by omega) hγ'
      exact ⟨β', hβ', instabLe_trans hβ'le hle⟩

/-! ### Formula size, depth, and hazard-free complexity measures -/

/-- Number of leaves of a De Morgan formula (counting input literals and constants as leaves,
with negations free). -/
@[expose] public def deMorganLeafCount {n : ℕ} : Formula Boolean.signature n → ℕ
  | .input _ => 1
  | .gate op args =>
    match op, args with
    | .const _, _ => 1
    | .not, args => deMorganLeafCount (args 0)
    | .and, args => deMorganLeafCount (args 0) + deMorganLeafCount (args 1)
    | .or, args => deMorganLeafCount (args 0) + deMorganLeafCount (args 1)

/-- Depth of a De Morgan formula (longest root-to-leaf path of binary AND/OR gates, with
negations and constants free). -/
public abbrev deMorganDepth {n : ℕ} (F : Formula Boolean.signature n) : ℕ :=
  F.depthWith Boolean.binaryCost

/-- Number of leaves of a monotone formula (counting input leaves and constants as leaves). -/
@[expose] public def monotoneLeafCount {n : ℕ} : Formula Monotone.signature n → ℕ
  | .input _ => 1
  | .gate op args =>
    match op, args with
    | .const _, _ => 1
    | .and, args => monotoneLeafCount (args 0) + monotoneLeafCount (args 1)
    | .or, args => monotoneLeafCount (args 0) + monotoneLeafCount (args 1)

/-- Depth of a monotone formula (binary AND/OR gates on longest root-to-leaf path). -/
public abbrev monotoneDepth {n : ℕ} (F : Formula Monotone.signature n) : ℕ :=
  F.depthWith Monotone.binaryCost

@[simp] public theorem deMorganLeafCount_input {n : ℕ} (i : Fin n) :
    deMorganLeafCount (Formula.input i : Formula Boolean.signature n) = 1 := rfl

@[simp] public theorem deMorganLeafCount_const {n : ℕ} (c : Bool) :
    deMorganLeafCount (Formula.const c : Formula Boolean.signature n) = 1 := rfl

@[simp] public theorem deMorganLeafCount_not {n : ℕ} (F : Formula Boolean.signature n) :
    deMorganLeafCount F.not = deMorganLeafCount F := rfl

@[simp] public theorem deMorganLeafCount_and {n : ℕ} (F G : Formula Boolean.signature n) :
    deMorganLeafCount (F.and G) = deMorganLeafCount F + deMorganLeafCount G := rfl

@[simp] public theorem deMorganLeafCount_or {n : ℕ} (F G : Formula Boolean.signature n) :
    deMorganLeafCount (F.or G) = deMorganLeafCount F + deMorganLeafCount G := rfl

public theorem deMorganLeafCount_gate_const {n : ℕ} (c : Bool)
    (args : Fin (Boolean.signature.Arity (.const c)) → Formula Boolean.signature n) :
    deMorganLeafCount (Formula.gate (.const c) args) = 1 := rfl

public theorem deMorganLeafCount_gate_not {n : ℕ}
    (args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature n) :
    deMorganLeafCount (Formula.gate .not args) = deMorganLeafCount (args 0) := rfl

public theorem deMorganLeafCount_gate_and {n : ℕ}
    (args : Fin (Boolean.signature.Arity .and) → Formula Boolean.signature n) :
    deMorganLeafCount (Formula.gate .and args) =
      deMorganLeafCount (args 0) + deMorganLeafCount (args 1) := rfl

public theorem deMorganLeafCount_gate_or {n : ℕ}
    (args : Fin (Boolean.signature.Arity .or) → Formula Boolean.signature n) :
    deMorganLeafCount (Formula.gate .or args) =
      deMorganLeafCount (args 0) + deMorganLeafCount (args 1) := rfl

@[simp] public theorem deMorganDepth_input {n : ℕ} (i : Fin n) :
    deMorganDepth (Formula.input i : Formula Boolean.signature n) = 0 := rfl

public theorem deMorganDepth_const {n : ℕ} (c : Bool) :
    deMorganDepth (Formula.const c : Formula Boolean.signature n) = 0 := by
  simp [deMorganDepth, Formula.depthWith_const]

public theorem deMorganDepth_not {n : ℕ} (F : Formula Boolean.signature n) :
    deMorganDepth F.not = deMorganDepth F := by
  simp [deMorganDepth, Formula.depthWith_not]

public theorem deMorganDepth_and {n : ℕ} (F G : Formula Boolean.signature n) :
    deMorganDepth (F.and G) = max (deMorganDepth F) (deMorganDepth G) + 1 := by
  simp [deMorganDepth, Formula.depthWith_and]

public theorem deMorganDepth_or {n : ℕ} (F G : Formula Boolean.signature n) :
    deMorganDepth (F.or G) = max (deMorganDepth F) (deMorganDepth G) + 1 := by
  simp [deMorganDepth, Formula.depthWith_or]

public theorem deMorganDepth_gate_const {n : ℕ} (c : Bool)
    (args : Fin (Boolean.signature.Arity (.const c)) → Formula Boolean.signature n) :
    deMorganDepth (Formula.gate (Boolean.Op.const c) args) = 0 := by
  simp [deMorganDepth, Formula.depthWith_gate]

public theorem deMorganDepth_gate_not {n : ℕ}
    (args : Fin (Boolean.signature.Arity .not) → Formula Boolean.signature n) :
    deMorganDepth (Formula.gate Boolean.Op.not args) = deMorganDepth (args 0) := by
  simp [deMorganDepth, Formula.depthWith_gate]

public theorem deMorganDepth_gate_and {n : ℕ}
    (args : Fin (Boolean.signature.Arity .and) → Formula Boolean.signature n) :
    deMorganDepth (Formula.gate Boolean.Op.and args) =
      max (deMorganDepth (args 0)) (deMorganDepth (args 1)) + 1 := by
  simp only [deMorganDepth, Formula.depthWith_gate, Boolean.binaryCost_and]
  congr 1
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (max_le ?_ ?_)
  · cases j using Fin.cases with
    | zero => exact le_max_left _ _
    | succ k =>
      cases k using Fin.cases with
      | zero => exact le_max_right _ _
      | succ m => exact m.elim0
  · exact Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 1)

public theorem deMorganDepth_gate_or {n : ℕ}
    (args : Fin (Boolean.signature.Arity .or) → Formula Boolean.signature n) :
    deMorganDepth (Formula.gate Boolean.Op.or args) =
      max (deMorganDepth (args 0)) (deMorganDepth (args 1)) + 1 := by
  simp only [deMorganDepth, Formula.depthWith_gate, Boolean.binaryCost_or]
  congr 1
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (max_le ?_ ?_)
  · cases j using Fin.cases with
    | zero => exact le_max_left _ _
    | succ k =>
      cases k using Fin.cases with
      | zero => exact le_max_right _ _
      | succ m => exact m.elim0
  · exact Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 1)

public theorem deMorganLeafCount_pos {n : ℕ} (F : Formula Boolean.signature n) :
    0 < deMorganLeafCount F := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [deMorganLeafCount]
    | not => exact ih 0
    | and | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [deMorganLeafCount]
      omega

public theorem leafSize_le_deMorganLeafCount {n : ℕ} (F : Formula Boolean.signature n) :
    F.leafSize ≤ deMorganLeafCount F := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [deMorganLeafCount, Formula.leafSize]
    | not => simpa [deMorganLeafCount, Formula.leafSize, Fin.sum_univ_one] using ih 0
    | and | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [deMorganLeafCount, Formula.leafSize, Fin.sum_univ_two]
      omega

public theorem deMorganLeafCount_le_two_pow_depth {n : ℕ} (F : Formula Boolean.signature n) :
    deMorganLeafCount F ≤ 2 ^ deMorganDepth F := by
  induction F with
  | input _ => simp
  | gate op args ih =>
    cases op with
    | const _ => simp [deMorganLeafCount, deMorganDepth]
    | not =>
      have h0 := ih 0
      simpa [deMorganLeafCount, deMorganDepth, Formula.depthWith_gate,
        Finset.sup_univ_eq_ciSup] using h0
    | and | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [deMorganLeafCount, deMorganDepth, Formula.depthWith_gate,
        Boolean.binaryCost_and, Boolean.binaryCost_or, pow_succ] at h0 h1 ⊢
      set d := Finset.univ.sup fun j => (args j).depthWith Boolean.binaryCost
      have hp0 : 2 ^ (args 0).depthWith Boolean.binaryCost ≤ 2 ^ d :=
        Nat.pow_le_pow_right (by omega)
          (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 0))
      have hp1 : 2 ^ (args 1).depthWith Boolean.binaryCost ≤ 2 ^ d :=
        Nat.pow_le_pow_right (by omega)
          (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost) (Finset.mem_univ 1))
      omega

@[simp] public theorem monotoneLeafCount_input {n : ℕ} (i : Fin n) :
    monotoneLeafCount (Formula.input i : Formula Monotone.signature n) = 1 := rfl

@[simp] public theorem monotoneLeafCount_const {n : ℕ} (c : Bool) :
    monotoneLeafCount (Monotone.const c : Formula Monotone.signature n) = 1 := rfl

@[simp] public theorem monotoneLeafCount_and {n : ℕ} (F G : Formula Monotone.signature n) :
    monotoneLeafCount (Monotone.and F G) = monotoneLeafCount F + monotoneLeafCount G := rfl

@[simp] public theorem monotoneLeafCount_or {n : ℕ} (F G : Formula Monotone.signature n) :
    monotoneLeafCount (Monotone.or F G) = monotoneLeafCount F + monotoneLeafCount G := rfl

public theorem monotoneLeafCount_gate_const {n : ℕ} (c : Bool)
    (args : Fin (Monotone.signature.Arity (.const c)) → Formula Monotone.signature n) :
    monotoneLeafCount (Formula.gate (.const c) args) = 1 := rfl

public theorem monotoneLeafCount_gate_and {n : ℕ}
    (args : Fin (Monotone.signature.Arity .and) → Formula Monotone.signature n) :
    monotoneLeafCount (Formula.gate .and args) =
      monotoneLeafCount (args 0) + monotoneLeafCount (args 1) := rfl

public theorem monotoneLeafCount_gate_or {n : ℕ}
    (args : Fin (Monotone.signature.Arity .or) → Formula Monotone.signature n) :
    monotoneLeafCount (Formula.gate .or args) =
      monotoneLeafCount (args 0) + monotoneLeafCount (args 1) := rfl

/-- A formula `F` is hazard-free for `f` on a set `S ⊆ {0, u, 1}^n` if `F` computes `f` on
Boolean inputs and its Kleene evaluation agrees with `f̃` on all `α ∈ S`. -/
@[expose] public def IsHazardFreeOn {n : ℕ} (F : Formula Boolean.signature n)
    (f : BooleanFunction n) (S : Set (TernaryString n)) : Prop :=
  F.Computes Boolean.interpretation f ∧
    ∀ α ∈ S, F.eval kleeneInterpretation α = hazardFreeExt f α

/-- A formula `F` is hazard-free for `f` if its Kleene evaluation agrees with `f̃` everywhere. -/
@[expose] public def IsHazardFree {n : ℕ} (F : Formula Boolean.signature n)
    (f : BooleanFunction n) : Prop :=
  F.Computes kleeneInterpretation (hazardFreeExt f)

public theorem isHazardFree_iff_isHazardFreeOn_univ {n : ℕ}
    (F : Formula Boolean.signature n) (f : BooleanFunction n) :
    IsHazardFree F f ↔ IsHazardFreeOn F f Set.univ := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun α _ => h α⟩
    have ha := h (ofBitString a)
    rw [eval_kleene_ofBitString, hazardFreeExt_ofBitString] at ha
    exact Option.some.inj ha
  · intro h α
    exact h.2 α trivial

public theorem isHazardFree_iff_implicants_implicates {n : ℕ}
    (F : Formula Boolean.signature n) (f : BooleanFunction n) :
    IsHazardFree F f ↔
      (∀ α, IsImplicant f α → F.eval kleeneInterpretation α = some true) ∧
      (∀ β, IsImplicate f β → F.eval kleeneInterpretation β = some false) := by
  constructor
  · intro h
    exact ⟨fun α hα => (h α).trans hα, fun β hβ => (h β).trans hβ⟩
  · rintro ⟨h1, h0⟩ α
    have hcomp : F.Computes Boolean.interpretation f := by
      intro a
      cases hfa : f a with
      | true =>
        have h := h1 (ofBitString a) (by rw [IsImplicant, hazardFreeExt_ofBitString, hfa])
        rw [eval_kleene_ofBitString] at h
        exact Option.some.inj h
      | false =>
        have h := h0 (ofBitString a) (by rw [IsImplicate, hazardFreeExt_ofBitString, hfa])
        rw [eval_kleene_ofBitString] at h
        exact Option.some.inj h
    cases hval : hazardFreeExt f α with
    | some b =>
      cases b
      · exact h0 α hval
      · exact h1 α hval
    | none =>
      cases hF : F.eval kleeneInterpretation α with
      | none => rfl
      | some c =>
        have := eval_kleene_instabLe_hazardFreeExt hcomp α c hF
        rw [hval] at this
        cases this

/-- Minimum De Morgan formula depth `depth(f)` (in `ℕ∞`). -/
@[expose] public noncomputable def deMorganFormulaDepth {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // F.Computes Boolean.interpretation f},
    (deMorganDepth F.1 : ℕ∞)

public theorem deMorganFormulaDepth_le {n : ℕ} {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : F.Computes Boolean.interpretation f) :
    deMorganFormulaDepth f ≤ deMorganDepth F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_deMorganFormulaDepth_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ deMorganFormulaDepth f ↔
      ∀ F : Formula Boolean.signature n, F.Computes Boolean.interpretation f →
        k ≤ deMorganDepth F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum De Morgan formula leaf size `size(f)` (in `ℕ∞`). -/
@[expose] public noncomputable def deMorganFormulaSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // F.Computes Boolean.interpretation f},
    (deMorganLeafCount F.1 : ℕ∞)

public theorem deMorganFormulaSize_le {n : ℕ} {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : F.Computes Boolean.interpretation f) :
    deMorganFormulaSize f ≤ deMorganLeafCount F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_deMorganFormulaSize_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ deMorganFormulaSize f ↔
      ∀ F : Formula Boolean.signature n, F.Computes Boolean.interpretation f →
        k ≤ deMorganLeafCount F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum monotone formula leaf size `size⁺(f)` (in `ℕ∞`). -/
@[expose] public noncomputable def monotoneFormulaSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Monotone.signature n // F.Computes Monotone.interpretation f},
    (monotoneLeafCount F.1 : ℕ∞)

public theorem monotoneFormulaSize_le {n : ℕ} {f : BooleanFunction n}
    {F : Formula Monotone.signature n} (hF : F.Computes Monotone.interpretation f) :
    monotoneFormulaSize f ≤ monotoneLeafCount F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_monotoneFormulaSize_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ monotoneFormulaSize f ↔
      ∀ F : Formula Monotone.signature n, F.Computes Monotone.interpretation f →
        k ≤ monotoneLeafCount F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum depth of a formula hazard-free on `S` (in `ℕ∞`). -/
@[expose] public noncomputable def limitedHazardFreeDepth {n : ℕ} (f : BooleanFunction n)
    (S : Set (TernaryString n)) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // IsHazardFreeOn F f S},
    (deMorganDepth F.1 : ℕ∞)

public theorem limitedHazardFreeDepth_le {n : ℕ} {f : BooleanFunction n}
    {S : Set (TernaryString n)} {F : Formula Boolean.signature n}
    (hF : IsHazardFreeOn F f S) :
    limitedHazardFreeDepth f S ≤ deMorganDepth F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_limitedHazardFreeDepth_iff {n : ℕ} {f : BooleanFunction n}
    {S : Set (TernaryString n)} {k : ℕ∞} :
    k ≤ limitedHazardFreeDepth f S ↔
      ∀ F : Formula Boolean.signature n, IsHazardFreeOn F f S → k ≤ deMorganDepth F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum leaf size of a formula hazard-free on `S` (in `ℕ∞`). -/
@[expose] public noncomputable def limitedHazardFreeSize {n : ℕ} (f : BooleanFunction n)
    (S : Set (TernaryString n)) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // IsHazardFreeOn F f S},
    (deMorganLeafCount F.1 : ℕ∞)

public theorem limitedHazardFreeSize_le {n : ℕ} {f : BooleanFunction n}
    {S : Set (TernaryString n)} {F : Formula Boolean.signature n}
    (hF : IsHazardFreeOn F f S) :
    limitedHazardFreeSize f S ≤ deMorganLeafCount F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_limitedHazardFreeSize_iff {n : ℕ} {f : BooleanFunction n}
    {S : Set (TernaryString n)} {k : ℕ∞} :
    k ≤ limitedHazardFreeSize f S ↔
      ∀ F : Formula Boolean.signature n, IsHazardFreeOn F f S → k ≤ deMorganLeafCount F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum hazard-free De Morgan formula depth `depthᵘ(f)` (in `ℕ∞`). -/
@[expose] public noncomputable def hazardFreeDepth {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // IsHazardFree F f}, (deMorganDepth F.1 : ℕ∞)

public theorem hazardFreeDepth_le {n : ℕ} {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : IsHazardFree F f) :
    hazardFreeDepth f ≤ deMorganDepth F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_hazardFreeDepth_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ hazardFreeDepth f ↔
      ∀ F : Formula Boolean.signature n, IsHazardFree F f → k ≤ deMorganDepth F :=
  ENat.le_iInf_subtype_natCast_iff

/-- Minimum hazard-free De Morgan formula leaf size `sizeᵘ(f)` (in `ℕ∞`). -/
@[expose] public noncomputable def hazardFreeSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Boolean.signature n // IsHazardFree F f}, (deMorganLeafCount F.1 : ℕ∞)

public theorem hazardFreeSize_le {n : ℕ} {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : IsHazardFree F f) :
    hazardFreeSize f ≤ deMorganLeafCount F :=
  ENat.iInf_subtype_natCast_le hF

public theorem le_hazardFreeSize_iff {n : ℕ} {f : BooleanFunction n} {k : ℕ∞} :
    k ≤ hazardFreeSize f ↔
      ∀ F : Formula Boolean.signature n, IsHazardFree F f → k ≤ deMorganLeafCount F :=
  ENat.le_iInf_subtype_natCast_iff

public theorem limitedHazardFreeDepth_univ {n : ℕ} (f : BooleanFunction n) :
    limitedHazardFreeDepth f Set.univ = hazardFreeDepth f := by
  refine le_antisymm ?_ ?_
  · exact le_hazardFreeDepth_iff.mpr fun _ hF =>
      limitedHazardFreeDepth_le ((isHazardFree_iff_isHazardFreeOn_univ _ f).mp hF)
  · exact le_limitedHazardFreeDepth_iff.mpr fun _ hF =>
      hazardFreeDepth_le ((isHazardFree_iff_isHazardFreeOn_univ _ f).mpr hF)

public theorem limitedHazardFreeSize_univ {n : ℕ} (f : BooleanFunction n) :
    limitedHazardFreeSize f Set.univ = hazardFreeSize f := by
  refine le_antisymm ?_ ?_
  · exact le_hazardFreeSize_iff.mpr fun _ hF =>
      limitedHazardFreeSize_le ((isHazardFree_iff_isHazardFreeOn_univ _ f).mp hF)
  · exact le_limitedHazardFreeSize_iff.mpr fun _ hF =>
      hazardFreeSize_le ((isHazardFree_iff_isHazardFreeOn_univ _ f).mpr hF)

/-! ### Communication protocol leaf complexity (`monorect`) and Proposition 16 -/

/-- Minimum number of monochromatic rectangles (leaves) in a deterministic communication protocol
solving relation `R` on `A × B`, or `⊤` if no protocol solves it (`monorect(K)`). -/
@[expose] public noncomputable def emonorect {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ p : {p : Protocol X Y Z // p.Solves R A B}, (p.1.leafCount : ℕ∞)

/-- Minimum number of leaves in a deterministic protocol computing a function `f : X → Y → Z`. -/
@[expose] public noncomputable def emonorectFun {X Y Z : Type*} (f : X → Y → Z) : ℕ∞ :=
  emonorect (fun x y z => f x y = z) Set.univ Set.univ

public theorem emonorect_le_leafCount {X Y Z : Type*} {p : Protocol X Y Z}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (hp : p.Solves R A B) :
    emonorect R A B ≤ p.leafCount :=
  ENat.iInf_subtype_natCast_le hp

public theorem le_emonorect_iff {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {k : ℕ∞} :
    k ≤ emonorect R A B ↔ ∀ p : Protocol X Y Z, p.Solves R A B → k ≤ p.leafCount :=
  ENat.le_iInf_subtype_natCast_iff

public theorem emonorect_le_iff {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {k : ℕ} :
    emonorect R A B ≤ k ↔ ∃ p : Protocol X Y Z, p.Solves R A B ∧ p.leafCount ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

public theorem emonorect_mono {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A A' : Set X} {B B' : Set Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    emonorect R A' B' ≤ emonorect R A B :=
  ENat.iInf_subtype_natCast_mono fun _ hp => hp.mono hA hB

public theorem ecomplexity_comap_le {X X' Y Y' Z : Type*}
    {R : X → Y → Z → Prop} {R' : X' → Y' → Z → Prop}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (fa : X' → X) (fb : Y' → Y)
    (hA : ∀ x ∈ A', fa x ∈ A) (hB : ∀ y ∈ B', fb y ∈ B)
    (hR : ∀ x ∈ A', ∀ y ∈ B', ∀ z, R (fa x) (fb y) z → R' x y z) :
    Protocol.ecomplexity R' A' B' ≤ Protocol.ecomplexity R A B := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  have hp' : (p.comap fa fb).Solves R' A' B' := fun x hx y hy =>
    hR x hx y hy _ (by simpa using hp (fa x) (hA x hx) (fb y) (hB y hy))
  exact (Protocol.ecomplexity_le_depth hp').trans (by simp)

public theorem emonorect_comap_le {X X' Y Y' Z : Type*}
    {R : X → Y → Z → Prop} {R' : X' → Y' → Z → Prop}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (fa : X' → X) (fb : Y' → Y)
    (hA : ∀ x ∈ A', fa x ∈ A) (hB : ∀ y ∈ B', fb y ∈ B)
    (hR : ∀ x ∈ A', ∀ y ∈ B', ∀ z, R (fa x) (fb y) z → R' x y z) :
    emonorect R' A' B' ≤ emonorect R A B := by
  refine le_emonorect_iff.mpr fun p hp => ?_
  have hp' : (p.comap fa fb).Solves R' A' B' := fun x hx y hy =>
    hR x hx y hy _ (by simpa using hp (fa x) (hA x hx) (fb y) (hB y hy))
  exact (emonorect_le_leafCount hp').trans (by simp)

/-- **Proposition 16 (Duplicate columns)**: duplicating the columns of a communication matrix
`(A A)` leaves both `CC` and `monorect` unchanged. -/
public theorem prop16_duplicate_cols {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) :
    Protocol.ecomplexity (fun x (y : Y ⊕ Y) z => R x (Sum.elim id id y) z)
      A (Sum.inl '' B ∪ Sum.inr '' B) = Protocol.ecomplexity R A B ∧
    emonorect (fun x (y : Y ⊕ Y) z => R x (Sum.elim id id y) z)
      A (Sum.inl '' B ∪ Sum.inr '' B) = emonorect R A B := by
  constructor
  · refine le_antisymm ?_ ?_
    · exact ecomplexity_comap_le id (Sum.elim id id) (fun _ h => h)
        (fun y hy => by rcases hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ <;> exact hy')
        (fun _ _ _ _ _ h => h)
    · exact ecomplexity_comap_le id Sum.inl (fun _ h => h)
        (fun y hy => Or.inl ⟨y, hy, rfl⟩) (fun _ _ _ _ _ h => h)
  · refine le_antisymm ?_ ?_
    · exact emonorect_comap_le id (Sum.elim id id) (fun _ h => h)
        (fun y hy => by rcases hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ <;> exact hy')
        (fun _ _ _ _ _ h => h)
    · exact emonorect_comap_le id Sum.inl (fun _ h => h)
        (fun y hy => Or.inl ⟨y, hy, rfl⟩) (fun _ _ _ _ _ h => h)

/-- **Proposition 16 (Duplicate 2×2 blocks)**: duplicating both rows and columns of a
communication matrix `((A, A), (A, A))` leaves both `CC` and `monorect` unchanged. -/
public theorem prop16_duplicate_blocks {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) :
    Protocol.ecomplexity
      (fun (x : X ⊕ X) (y : Y ⊕ Y) z => R (Sum.elim id id x) (Sum.elim id id y) z)
      (Sum.inl '' A ∪ Sum.inr '' A) (Sum.inl '' B ∪ Sum.inr '' B) =
      Protocol.ecomplexity R A B ∧
    emonorect
      (fun (x : X ⊕ X) (y : Y ⊕ Y) z => R (Sum.elim id id x) (Sum.elim id id y) z)
      (Sum.inl '' A ∪ Sum.inr '' A) (Sum.inl '' B ∪ Sum.inr '' B) =
      emonorect R A B := by
  constructor
  · refine le_antisymm ?_ ?_
    · exact ecomplexity_comap_le (Sum.elim id id) (Sum.elim id id)
        (fun x hx => by rcases hx with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩ <;> exact hx')
        (fun y hy => by rcases hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ <;> exact hy')
        (fun _ _ _ _ _ h => h)
    · exact ecomplexity_comap_le Sum.inl Sum.inl
        (fun x hx => Or.inl ⟨x, hx, rfl⟩)
        (fun y hy => Or.inl ⟨y, hy, rfl⟩) (fun _ _ _ _ _ h => h)
  · refine le_antisymm ?_ ?_
    · exact emonorect_comap_le (Sum.elim id id) (Sum.elim id id)
        (fun x hx => by rcases hx with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩ <;> exact hx')
        (fun y hy => by rcases hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ <;> exact hy')
        (fun _ _ _ _ _ h => h)
    · exact emonorect_comap_le Sum.inl Sum.inl
        (fun x hx => Or.inl ⟨x, hx, rfl⟩)
        (fun y hy => Or.inl ⟨y, hy, rfl⟩) (fun _ _ _ _ _ h => h)

end Papers.lipics_itcs_2023_74

end
