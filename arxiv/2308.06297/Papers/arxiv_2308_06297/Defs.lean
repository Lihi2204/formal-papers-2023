module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Continuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Cardinality

/-!
# Core Definitions for the 28-Block Classification of $F(\mathbb{R}, \mathbb{R})$

This module defines the four-class cardinality taxonomy for subsets of $\mathbb{R}$, the classical
function spaces $F(\mathbb{R}, \mathbb{R})$, $C(\mathbb{R}, \mathbb{R})$, and
$D(\mathbb{R}, \mathbb{R})$, the continuity and differentiability loci $C_f$ and $D_f$, the 28
partition blocks $[f_1], \dots, [f_{28}]$ of Table 1 (internally labeled `Table2` in `main.tex`),
and the connectedness relation $f_1 \overset{\mathrm{conn}}{\sim} f_2$.

## Main declarations

* `Papers.arxiv_2308_06297.SetCardClass`, `Papers.arxiv_2308_06297.cardClass`: four-class
  cardinality classification of subsets of $\mathbb{R}$ (`empty`, `nonemptyFinite`, `denumerable`,
  `uncountable`).
* `Papers.arxiv_2308_06297.realFuncSpace`, `Papers.arxiv_2308_06297.contFuncSpace`,
  `Papers.arxiv_2308_06297.diffFuncSpace`, `Papers.arxiv_2308_06297.contFuncSubmodule`,
  `Papers.arxiv_2308_06297.diffFuncSubmodule`: the function spaces $F(\mathbb{R}, \mathbb{R})$,
  $C(\mathbb{R}, \mathbb{R})$, and $D(\mathbb{R}, \mathbb{R})$ and their $\mathbb{R}$-subspace
  structures.
* `Papers.arxiv_2308_06297.continuitySet`, `Papers.arxiv_2308_06297.differentiabilitySet`:
  sets $C_f$ and $D_f$ of continuity and differentiability points of
  $f : \mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_2308_06297.blockContSpec`, `Papers.arxiv_2308_06297.blockDiffSpec`,
  `Papers.arxiv_2308_06297.funcBlock`, `Papers.arxiv_2308_06297.funcBlockOf`:
  the 28 partition blocks of $F(\mathbb{R}, \mathbb{R})$.
* `Papers.arxiv_2308_06297.ConnectedTo`: the connectedness relation
  $f_1 \overset{\mathrm{conn}}{\sim} f_2$.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - Proposition 2.1, Remark 2.2: `SetCardClass`, `cardClass`.
  - Definition 2.6, Remark 2.7: `realFuncSpace`, `contFuncSpace`,
    `diffFuncSpace`, `contFuncSubmodule`, `diffFuncSubmodule`.
  - Theorem 3.1, Table 1 (internally labeled `Table2`): `continuitySet`, `differentiabilitySet`,
    `blockContSpec`, `blockDiffSpec`, `funcBlock`, `funcBlockOf`.
  - Definition 3.10: `ConnectedTo`.

## Formalization notes

None in the core definitions of this module; see `README.md#formalization-notes` for
discrepancies in specific representative formulas and Theorem 3.12(v).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_06297

/-! ### Four-class cardinality classification of subsets of $\mathbb{R}$ -/

/-- The four cardinality classes of subsets of $\mathbb{R}$ in Proposition 2.1 and Remark 2.2:
empty ($0$), non-empty finite ($n \in \mathbb{N}_+$), denumerable ($\aleph_0$), and uncountable
($\mathfrak{c}$). -/
inductive SetCardClass : Type
  | empty
  | nonemptyFinite
  | denumerable
  | uncountable
  deriving DecidableEq, Repr

/-- Numeric rank of a `SetCardClass` (`0, 1, 2, 3`), inducing its linear order. -/
def SetCardClass.toNat : SetCardClass → ℕ
  | .empty => 0
  | .nonemptyFinite => 1
  | .denumerable => 2
  | .uncountable => 3

instance : LinearOrder SetCardClass :=
  LinearOrder.lift' SetCardClass.toNat fun a b h ↦ by
    cases a <;> cases b <;> simp_all [SetCardClass.toNat]

@[simp]
lemma setCardClass_le_iff (a b : SetCardClass) : a ≤ b ↔ a.toNat ≤ b.toNat :=
  Iff.rfl

@[simp]
lemma setCardClass_lt_iff (a b : SetCardClass) : a < b ↔ a.toNat < b.toNat :=
  Iff.rfl

/-- Classify a subset `A : Set ℝ` into one of the four cardinality classes. -/
noncomputable def cardClass (A : Set ℝ) : SetCardClass :=
  by
    classical
    exact if A = ∅ then .empty
      else if A.Finite then .nonemptyFinite
      else if A.Countable then .denumerable
      else .uncountable

/-- Characterization of `cardClass A = .empty`. -/
@[simp]
theorem cardClass_eq_empty_iff (A : Set ℝ) : cardClass A = .empty ↔ A = ∅ := by
  classical
  simp only [cardClass]
  split_ifs <;> simp_all

/-- Characterization of `cardClass A = .nonemptyFinite`. -/
@[simp]
theorem cardClass_eq_nonemptyFinite_iff (A : Set ℝ) :
    cardClass A = .nonemptyFinite ↔ A.Nonempty ∧ A.Finite := by
  classical
  simp only [cardClass, Set.nonempty_iff_ne_empty]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Characterization of `cardClass A = .denumerable`. -/
@[simp]
theorem cardClass_eq_denumerable_iff (A : Set ℝ) :
    cardClass A = .denumerable ↔ A.Countable ∧ A.Infinite := by
  classical
  simp only [cardClass, Set.Infinite]
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp [h2]
  · simp [h2, h3]
  · simp [h3]

/-- Characterization of `cardClass A = .uncountable`. -/
@[simp]
theorem cardClass_eq_uncountable_iff (A : Set ℝ) :
    cardClass A = .uncountable ↔ ¬ A.Countable := by
  classical
  simp only [cardClass]
  split_ifs with h1 h2 h3
  · subst h1; simp
  · simp [h2.countable]
  · simp [h3]
  · simp [h3]

/-- Monotonicity of `cardClass` under subset inclusion. -/
theorem cardClass_mono {A B : Set ℝ} (h : A ⊆ B) : cardClass A ≤ cardClass B := by
  rw [setCardClass_le_iff]
  rcases eq_or_ne A ∅ with rfl | hA0
  · have h0 : cardClass ∅ = .empty := (cardClass_eq_empty_iff ∅).mpr rfl
    simp [h0, SetCardClass.toNat]
  · have hB0 : B ≠ ∅ := fun hB ↦ hA0 (Set.eq_empty_of_subset h hB)
    by_cases hBf : B.Finite
    · have hAf : A.Finite := hBf.subset h
      have hAc : cardClass A = .nonemptyFinite :=
        (cardClass_eq_nonemptyFinite_iff A).mpr ⟨Set.nonempty_iff_ne_empty.mpr hA0, hAf⟩
      have hBc : cardClass B = .nonemptyFinite :=
        (cardClass_eq_nonemptyFinite_iff B).mpr ⟨Set.nonempty_iff_ne_empty.mpr hB0, hBf⟩
      simp [hAc, hBc]
    · by_cases hBc : B.Countable
      · have hAc : A.Countable := hBc.mono h
        have hBden : cardClass B = .denumerable :=
          (cardClass_eq_denumerable_iff B).mpr ⟨hBc, hBf⟩
        rw [hBden, SetCardClass.toNat]
        by_cases hAf : A.Finite
        · have hAfin : cardClass A = .nonemptyFinite :=
            (cardClass_eq_nonemptyFinite_iff A).mpr ⟨Set.nonempty_iff_ne_empty.mpr hA0, hAf⟩
          simp [hAfin, SetCardClass.toNat]
        · have hAden : cardClass A = .denumerable :=
            (cardClass_eq_denumerable_iff A).mpr ⟨hAc, hAf⟩
          simp [hAden, SetCardClass.toNat]
      · have hBunc : cardClass B = .uncountable :=
          (cardClass_eq_uncountable_iff B).mpr hBc
        rw [hBunc, SetCardClass.toNat]
        cases cardClass A <;> simp [SetCardClass.toNat]

/-- Every subset `A : Set ℝ` or its complement `Aᶜ` is uncountable. -/
theorem cardClass_or_compl_uncountable (A : Set ℝ) :
    cardClass A = .uncountable ∨ cardClass Aᶜ = .uncountable := by
  by_cases hA : A.Countable
  · right
    rw [cardClass_eq_uncountable_iff]
    intro hAc
    have huniv : (A ∪ Aᶜ).Countable := hA.union hAc
    rw [Set.union_compl_self] at huniv
    exact Set.not_countable_univ huniv
  · exact Or.inl ((cardClass_eq_uncountable_iff A).mpr hA)

/-! ### Function spaces and continuity / differentiability loci -/

/-- The space $F(\mathbb{R}, \mathbb{R})$ of all real-valued functions on $\mathbb{R}$
(Definition 2.6(i)). -/
def realFuncSpace : Set (ℝ → ℝ) := Set.univ

/-- The space $C(\mathbb{R}, \mathbb{R})$ of everywhere continuous real-valued functions on
$\mathbb{R}$ (Definition 2.6(ii)). -/
def contFuncSpace : Set (ℝ → ℝ) := {f | Continuous f}

/-- The space $D(\mathbb{R}, \mathbb{R})$ of everywhere differentiable real-valued functions on
$\mathbb{R}$ (Definition 2.6(iii)). -/
def diffFuncSpace : Set (ℝ → ℝ) := {f | Differentiable ℝ f}

@[simp]
lemma mem_realFuncSpace_iff {f : ℝ → ℝ} : f ∈ realFuncSpace ↔ True :=
  iff_true_intro trivial

@[simp]
lemma mem_contFuncSpace_iff {f : ℝ → ℝ} : f ∈ contFuncSpace ↔ Continuous f :=
  Iff.rfl

@[simp]
lemma mem_diffFuncSpace_iff {f : ℝ → ℝ} : f ∈ diffFuncSpace ↔ Differentiable ℝ f :=
  Iff.rfl

/-- `contFuncSpace` as an $\mathbb{R}$-linear subspace of $\mathbb{R} \to \mathbb{R}$. -/
def contFuncSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := contFuncSpace
  zero_mem' := continuous_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- `diffFuncSpace` as an $\mathbb{R}$-linear subspace of $\mathbb{R} \to \mathbb{R}$. -/
def diffFuncSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := diffFuncSpace
  zero_mem' := differentiable_zero
  add_mem' hf hg x := DifferentiableAt.add (hf x) (hg x)
  smul_mem' c _ hf x := DifferentiableAt.const_smul (hf x) c

/-- The set $C_f = \{x \in \mathbb{R} \mid \text{ContinuousAt } f\ x\}$ of continuity points of
`f`. -/
def continuitySet (f : ℝ → ℝ) : Set ℝ := {x | ContinuousAt f x}

/-- The set $D_f = \{x \in \mathbb{R} \mid \text{DifferentiableAt } \mathbb{R}\ f\ x\}$ of
differentiability points of `f`. -/
def differentiabilitySet (f : ℝ → ℝ) : Set ℝ := {x | DifferentiableAt ℝ f x}

@[simp]
lemma mem_continuitySet_iff {f : ℝ → ℝ} {x : ℝ} : x ∈ continuitySet f ↔ ContinuousAt f x :=
  Iff.rfl

@[simp]
lemma mem_differentiabilitySet_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ differentiabilitySet f ↔ DifferentiableAt ℝ f x :=
  Iff.rfl

/-- Every differentiability point of `f` is a continuity point of `f` ($D_f \subseteq C_f$). -/
theorem differentiabilitySet_subset_continuitySet (f : ℝ → ℝ) :
    differentiabilitySet f ⊆ continuitySet f :=
  fun _ hx ↦ hx.continuousAt

/-! ### The 28 partition blocks of $F(\mathbb{R}, \mathbb{R})$ (Table 2) -/

/-- The target `(cardClass C_f, cardClass C_fᶜ)` pair for block `i : Fin 28` in Table 2. -/
@[expose] def blockContSpec (i : Fin 28) : SetCardClass × SetCardClass :=
  match i.val with
  | 0 => (.empty, .uncountable)
  | 1 | 2 => (.nonemptyFinite, .uncountable)
  | 3 | 4 | 5 => (.denumerable, .uncountable)
  | 6 | 7 | 8 | 9 => (.uncountable, .uncountable)
  | 10 | 11 | 12 | 13 | 14 => (.uncountable, .denumerable)
  | 15 | 16 | 17 | 18 | 19 | 20 => (.uncountable, .nonemptyFinite)
  | _ => (.uncountable, .empty)

/-- The target `(cardClass D_f, cardClass D_fᶜ)` pair for block `i : Fin 28` in Table 2. -/
@[expose] def blockDiffSpec (i : Fin 28) : SetCardClass × SetCardClass :=
  match i.val with
  | 0 | 1 | 3 | 6 | 10 | 15 | 21 => (.empty, .uncountable)
  | 2 | 4 | 7 | 11 | 16 | 22 => (.nonemptyFinite, .uncountable)
  | 5 | 8 | 12 | 17 | 23 => (.denumerable, .uncountable)
  | 9 | 13 | 18 | 24 => (.uncountable, .uncountable)
  | 14 | 19 | 25 => (.uncountable, .denumerable)
  | 20 | 26 => (.uncountable, .nonemptyFinite)
  | _ => (.uncountable, .empty)

/-- The $i$-th block $[f_{i+1}]$ ($i \in \{0, \dots, 27\}$) in the 28-block partition of
$F(\mathbb{R}, \mathbb{R})$ (Theorem 3.1 and Table 2). -/
def funcBlock (i : Fin 28) : Set (ℝ → ℝ) :=
  {f | cardClass (continuitySet f) = (blockContSpec i).1 ∧
       cardClass (continuitySet f)ᶜ = (blockContSpec i).2 ∧
       cardClass (differentiabilitySet f) = (blockDiffSpec i).1 ∧
       cardClass (differentiabilitySet f)ᶜ = (blockDiffSpec i).2}

/-- The equivalence class $[f_0]$ of functions sharing the same continuity and differentiability
cardinality profile as `f₀` (Definition 3.10). -/
def funcBlockOf (f₀ : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {f | cardClass (continuitySet f) = cardClass (continuitySet f₀) ∧
       cardClass (continuitySet f)ᶜ = cardClass (continuitySet f₀)ᶜ ∧
       cardClass (differentiabilitySet f) = cardClass (differentiabilitySet f₀) ∧
       cardClass (differentiabilitySet f)ᶜ = cardClass (differentiabilitySet f₀)ᶜ}

@[simp]
lemma mem_funcBlock_iff {i : Fin 28} {f : ℝ → ℝ} :
    f ∈ funcBlock i ↔
      cardClass (continuitySet f) = (blockContSpec i).1 ∧
      cardClass (continuitySet f)ᶜ = (blockContSpec i).2 ∧
      cardClass (differentiabilitySet f) = (blockDiffSpec i).1 ∧
      cardClass (differentiabilitySet f)ᶜ = (blockDiffSpec i).2 :=
  Iff.rfl

@[simp]
lemma mem_funcBlockOf_iff {f₀ f : ℝ → ℝ} :
    f ∈ funcBlockOf f₀ ↔
      cardClass (continuitySet f) = cardClass (continuitySet f₀) ∧
      cardClass (continuitySet f)ᶜ = cardClass (continuitySet f₀)ᶜ ∧
      cardClass (differentiabilitySet f) = cardClass (differentiabilitySet f₀) ∧
      cardClass (differentiabilitySet f)ᶜ = cardClass (differentiabilitySet f₀)ᶜ :=
  Iff.rfl

lemma funcBlock_eq_funcBlockOf {i : Fin 28} {f₀ : ℝ → ℝ} (hf₀ : f₀ ∈ funcBlock i) :
    funcBlock i = funcBlockOf f₀ := by
  ext f
  simp only [mem_funcBlock_iff, mem_funcBlockOf_iff] at hf₀ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hf₀
  rw [h1, h2, h3, h4]

/-! ### Connectedness relation on $F(\mathbb{R}, \mathbb{R})$ (Definition 3.10) -/

/-- `f₁` is *connected* to `f₂` ($f_1 \overset{\mathrm{conn}}{\sim} f_2$) if there exists
`g : ℝ → ℝ` such that the pointwise product `x ↦ f₁ x * g x` belongs to `[f₂]`. -/
def ConnectedTo (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (fun x ↦ f₁ x * g x) ∈ funcBlockOf f₂

/-- Notation $f_1 \overset{\mathrm{conn}}{\sim} f_2$ for `ConnectedTo f₁ f₂`. -/
scoped infixl:50 " ~ᶜᵒⁿⁿ " => ConnectedTo

theorem connectedTo_def (f₁ f₂ : ℝ → ℝ) :
    ConnectedTo f₁ f₂ ↔ ∃ g : ℝ → ℝ, (fun x ↦ f₁ x * g x) ∈ funcBlockOf f₂ :=
  Iff.rfl

@[simp]
theorem connectedTo_iff (f₁ f₂ : ℝ → ℝ) :
    (f₁ ~ᶜᵒⁿⁿ f₂) ↔ ∃ g : ℝ → ℝ, (fun x ↦ f₁ x * g x) ∈ funcBlockOf f₂ :=
  Iff.rfl

end Papers.arxiv_2308_06297
