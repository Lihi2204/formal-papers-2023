module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic with
   unsharp implication and negation", arXiv:2301.02205, https://arxiv.org/abs/2301.02205.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2301_02205.Defs

/-!
# Unsharp Negation, Sharp Elements, and Axiomatic Characterization

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *The logic with unsharp
implication and negation* (`arXiv:2301.02205v1`), under standard Lean axioms.

Given a meet-semilattice `S` with bottom `⊥` satisfying the Ascending Chain Condition
(`WellFoundedGT S`), the unsharp negation operator `a^0 = Max {x ∈ S | a ⊓ x = ⊥}` (`unsharpNeg`)
assigns to each `a : S` a nonempty antichain of maximal elements orthogonal to `a`. We prove all
eight parts of the fundamental theorem on `unsharpNeg`, the repaired cofinal inequality
`x^0 ∧ y^0 ≤₁ (x ⊓ y)^0` (together with a concrete modular-lattice refutation of strong subset
inequality), the inline example of a singleton `a^0` that fails to be a complement, the
sharpness classification for Boolean algebras, height-2 modular lattices `ModularM I` (`[Nontrivial
I]`), and arbitrary direct products `B × (∀ j : J, ModularM (I j))` (together with the `n = 1`
counterexample `ModularM Unit`), and the four-axiom characterization of `unsharpNeg`.

## Main declarations

- Fundamental properties of unsharp negation (`main.tex:111-147`):
  - `Papers.arxiv_2301_02205.isAntichain_unsharpNeg`,
  - `Papers.arxiv_2301_02205.isCofinalFor_doubleUnsharpNeg`,
  - `Papers.arxiv_2301_02205.unsharpNeg_antitone_cofinal`,
  - `Papers.arxiv_2301_02205.unsharpNeg_bot`,
  - `Papers.arxiv_2301_02205.singleton_setInf_unsharpNeg`,
  - `Papers.arxiv_2301_02205.unsharpNeg_bot_eq_singleton_top`,
  - `Papers.arxiv_2301_02205.unsharpNeg_top_eq_singleton_bot`,
  - `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpNeg_bot`,
  - `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpNeg_inf`.
- Repaired cofinality law `x^0 ∧ y^0 ≤₁ (x ⊓ y)^0` and non-complement singleton witness
  (`main.tex:149, 250`):
  - `Papers.arxiv_2301_02205.isCofinalFor_setInf_unsharpNeg`,
  - `Papers.arxiv_2301_02205.not_setStrongLe_modularM_fin_three`,
  - `Papers.arxiv_2301_02205.unsharpNeg_withTop_boolProd_inl`,
  - `Papers.arxiv_2301_02205.not_isCompl_withTop_boolProd`.
- Sharpness on Boolean algebras, height-2 modular lattices `ModularM I`, and products
  (`main.tex:252-260`):
  - `Papers.arxiv_2301_02205.unsharpNeg_booleanAlgebra`,
  - `Papers.arxiv_2301_02205.isSharp_booleanAlgebra`,
  - `Papers.arxiv_2301_02205.not_isSharp_modularM_unit`,
  - `Papers.arxiv_2301_02205.not_isSharp_bool_prod_modularM_unit`,
  -  `Papers.arxiv_2301_02205.isSharp_modularM`, `Papers.arxiv_2301_02205.isSharp_prod`,
  `Papers.arxiv_2301_02205.isSharp_pi`,
  `Papers.arxiv_2301_02205.isSharp_boolean_prod_pi_modularM`.
- Axiomatic characterization of unsharp negation (`main.tex:317-349`):
  - `Papers.arxiv_2301_02205.eq_unsharpNeg_iff`,
  - `Papers.arxiv_2301_02205.eq_unsharpNeg_iff_eq_singleton_bot`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 98–350 (Section 3).

## Formalization Notes

- Line 149 claims $x^0 \wedge y^0 \le (x \wedge y)^0$ under strong subset inequality
  (`Order.SetStrongLe`) rather than cofinal inequality (`IsCofinalFor`, $\le_1$); refuted on
  `ModularM (Fin 3)` (`not_setStrongLe_modularM_fin_three`) and Figure 1 (`ExamplesNegation.lean`),
  and proved under `IsCofinalFor` (`isCofinalFor_setInf_unsharpNeg`).
- Lines 252–260 state that every element of a bounded modular lattice $\mathbf{M}_n$ of length $2$
  with $n$ atoms (and products with a Boolean algebra) is sharp for every cardinal $n$; refuted at
  $n = 1$ on `ModularM Unit` (`not_isSharp_modularM_unit`,
  `not_isSharp_bool_prod_modularM_unit`), and repaired for $n \ge 2$ (`[Nontrivial I]`,
  `isSharp_boolean_prod_pi_modularM`).
-/

public section

namespace Papers.arxiv_2301_02205

open PaperLib

/-! ### Fundamental Properties of Unsharp Negation -/

section UnsharpNegationProperties

variable {S : Type*} [SemilatticeInf S] [OrderBot S]

/-- For every element `a` in a meet-semilattice with bottom, `a^0` is an antichain. -/
theorem isAntichain_unsharpNeg (a : S) : IsAntichain (· ≤ ·) (unsharpNeg a) := by
  rw [unsharpNeg_def]
  exact Order.isAntichain_maximalElements {x : S | a ⊓ x = ⊥}

/-- Under the Ascending Chain Condition, `a ≤₁ a^{00}` for every `a : S`. -/
theorem isCofinalFor_doubleUnsharpNeg [WellFoundedGT S] (a : S) :
    IsCofinalFor ({a} : Set S) (setUnsharpNeg (unsharpNeg a)) := by
  rw [isCofinalFor_singleton_left_iff, setUnsharpNeg_def]
  apply Order.exists_le_mem_maximalElements_of_wellFoundedGT
  change setInf (unsharpNeg a) {a} = {⊥}
  rw [setInf_singleton_eq_singleton_bot_iff]
  refine ⟨unsharpNeg_nonempty a, fun x hx ↦ ?_⟩
  rw [inf_comm]
  exact inf_eq_bot_of_mem_unsharpNeg hx

/-- Cofinal antitonicity of unsharp negation: under the Ascending Chain Condition, `a ≤ b`
implies `b^0 ≤₁ a^0`. -/
theorem unsharpNeg_antitone_cofinal [WellFoundedGT S] {a b : S} (hab : a ≤ b) :
    IsCofinalFor (unsharpNeg b) (unsharpNeg a) := by
  have hsub : unsharpNeg b ⊆ {x : S | a ⊓ x = ⊥} := fun x hx ↦
    le_bot_iff.mp ((inf_le_inf_right x hab).trans (le_of_eq (inf_eq_bot_of_mem_unsharpNeg hx)))
  rw [unsharpNeg_def a]
  exact isCofinalFor_maximalElements_of_subset hsub

/-- Unsharp negation of bottom equals the set of all maximal elements: `⊥^0 = Max S`. -/
@[simp]
theorem unsharpNeg_bot : unsharpNeg (⊥ : S) = Order.maxElements S := by
  have huniv : {x : S | (⊥ : S) ⊓ x = ⊥} = Set.univ := by
    ext x
    simp only [bot_inf_eq, Set.mem_ofPred_eq, Set.mem_univ]
  rw [unsharpNeg_def, huniv, ← Order.maxElements_eq_maximalElements_univ]

/-- Under the Ascending Chain Condition, `{a} ∧ a^0 = {⊥}` for every `a : S`. -/
theorem singleton_setInf_unsharpNeg [WellFoundedGT S] (a : S) :
    setInf ({a} : Set S) (unsharpNeg a) = {⊥} := by
  rw [singleton_setInf_eq_singleton_bot_iff]
  exact ⟨unsharpNeg_nonempty a, fun _ hx ↦ inf_eq_bot_of_mem_unsharpNeg hx⟩

/-- In a bounded meet-semilattice, `⊥^0 = {⊤}`. -/
theorem unsharpNeg_bot_eq_singleton_top [OrderTop S] : unsharpNeg (⊥ : S) = {⊤} := by
  rw [unsharpNeg_bot, maxElements_eq_singleton_top]

/-- In a bounded meet-semilattice, `⊤^0 = {⊥}`. -/
@[simp]
theorem unsharpNeg_top_eq_singleton_bot [OrderTop S] : unsharpNeg (⊤ : S) = {⊥} := by
  ext x
  simp only [mem_unsharpNeg_iff, top_inf_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun _ hy _ ↦ hy.trans hx.symm⟩⟩

/-- Under the Ascending Chain Condition, `{a} ∧ ⊥^0 ≈₁ {a}` for every `a : S`. -/
theorem cofinalEquiv_setInf_unsharpNeg_bot [WellFoundedGT S] (a : S) :
    Order.CofinalEquiv (setInf ({a} : Set S) (unsharpNeg ⊥)) {a} := by
  rw [Order.cofinalEquiv_def]
  refine ⟨isCofinalFor_setInf_left {a} (unsharpNeg ⊥), ?_⟩
  rw [isCofinalFor_singleton_left_iff, unsharpNeg_bot]
  obtain ⟨m, hm, ham⟩ := exists_le_mem_maxElements a
  exact ⟨a ⊓ m, mem_setInf_singleton_left.mpr ⟨m, hm, rfl⟩, le_inf le_rfl ham⟩

/-- Under the Ascending Chain Condition, `{a} ∧ (a ⊓ b)^0 ≈₁ {a} ∧ b^0` for all `a, b : S`. -/
theorem cofinalEquiv_setInf_unsharpNeg_inf [WellFoundedGT S] (a b : S) :
    Order.CofinalEquiv (setInf ({a} : Set S) (unsharpNeg (a ⊓ b)))
      (setInf ({a} : Set S) (unsharpNeg b)) := by
  rw [Order.cofinalEquiv_def]
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases mem_setInf_singleton_left.mp hw with ⟨z, hz, rfl⟩
    have h1 : (a ⊓ b) ⊓ z = ⊥ := inf_eq_bot_of_mem_unsharpNeg hz
    have h2 : b ⊓ (a ⊓ z) = ⊥ := by
      rw [inf_comm a b, inf_assoc] at h1
      exact h1
    obtain ⟨m, hm, hzm⟩ := exists_le_mem_unsharpNeg h2
    exact ⟨a ⊓ m, mem_setInf_singleton_left.mpr ⟨m, hm, rfl⟩, le_inf inf_le_left hzm⟩
  · exact isCofinalFor_setInf ((isPreorder_isCofinalFor S).1 {a})
      (unsharpNeg_antitone_cofinal inf_le_right)

/-- Repaired post-theorem corollary: under the Ascending Chain Condition,
`x^0 ∧ y^0 ≤₁ (x ⊓ y)^0` for all `x, y : S`. -/
theorem isCofinalFor_setInf_unsharpNeg [WellFoundedGT S] (x y : S) :
    IsCofinalFor (setInf (unsharpNeg x) (unsharpNeg y)) (unsharpNeg (x ⊓ y)) := by
  intro w hw
  rcases mem_setInf_iff.mp hw with ⟨u, hu, v, _, rfl⟩
  obtain ⟨m, hm, hum⟩ := unsharpNeg_antitone_cofinal (inf_le_left (a := x) (b := y)) hu
  exact ⟨m, hm, inf_le_left.trans hum⟩

end UnsharpNegationProperties

/-! ### Singleton Negation That Is Not a Complement -/

section NonComplementWitness

/-- Explicit order relation on `WithTop (Bool × Bool)` is decidable. -/
local instance instDecidableLEWithTopBoolProd : DecidableLE (WithTop (Bool × Bool)) :=
  inferInstance

/-- In the 5-element bounded lattice `WithTop (Bool × Bool)` obtained by adjoining a new greatest
element `⊤` above the 4-element Boolean algebra `Bool × Bool`, the unsharp negation of the atom
`↑(true, false)` is the singleton `{↑(false, true)}`. -/
theorem unsharpNeg_withTop_boolProd_inl :
    unsharpNeg ((↑(true, false) : WithTop (Bool × Bool))) = {↑(false, true)} := by
  ext x
  rw [mem_unsharpNeg_iff, Set.mem_singleton_iff]
  have h10_01 : (↑(true, false) : WithTop (Bool × Bool)) ⊓ ↑(false, true) = ⊥ := by
    rw [← WithTop.coe_inf]
    rfl
  constructor
  · rintro ⟨hx, hmax⟩
    cases x using WithTop.recTopCoe with
    | top =>
      rw [inf_top_eq] at hx
      cases hx
    | coe p =>
      rcases p with ⟨b₁, b₂⟩
      have hbot : (true, false) ⊓ (b₁, b₂) = (false, false) := by
        rw [← WithTop.coe_inf] at hx
        exact WithTop.coe_injective hx
      cases b₁ <;> cases b₂
      · have hle : (↑(false, false) : WithTop (Bool × Bool)) ≤ ↑(false, true) := by decide
        exact (hmax (↑(false, true)) h10_01 hle).symm
      · rfl
      · simp at hbot
      · simp at hbot
  · rintro rfl
    refine ⟨h10_01, fun y hy hle ↦ ?_⟩
    cases y using WithTop.recTopCoe with
    | top =>
      rw [inf_top_eq] at hy
      cases hy
    | coe p =>
      rcases p with ⟨c₁, c₂⟩
      have hbot : (true, false) ⊓ (c₁, c₂) = (false, false) := by
        rw [← WithTop.coe_inf] at hy
        exact WithTop.coe_injective hy
      have hc : c₁ = false := by
        cases c₁ <;> cases c₂ <;> simp_all
      subst hc
      have hle' : (false, true) ≤ (false, c₂) := WithTop.coe_le_coe.mp hle
      cases c₂
      · exact absurd hle' (by decide)
      · rfl

/-- In `WithTop (Bool × Bool)`, `↑(true, false)` and `↑(false, true)` have join strictly below `⊤`,
so `a^0` is a singleton without being a complement of `a`. -/
theorem not_isCompl_withTop_boolProd :
    (↑(true, false) : WithTop (Bool × Bool)) ⊔ ↑(false, true) ≠ ⊤ ∧
      ¬ IsCompl (↑(true, false) : WithTop (Bool × Bool)) ↑(false, true) := by
  have hsup : (↑(true, false) : WithTop (Bool × Bool)) ⊔ ↑(false, true) = ↑(true, true) := by
    rw [← WithTop.coe_sup]
    rfl
  refine ⟨?_, fun hc ↦ ?_⟩
  · rw [hsup]
    exact WithTop.coe_ne_top
  · exact WithTop.coe_ne_top (hsup.symm.trans hc.codisjoint.eq_top)

end NonComplementWitness

/-! ### Sharp Elements in Boolean Algebras, `ModularM`, and Direct Products -/

section SharpClassification

/-- In a Boolean algebra `B`, the unsharp negation of `a : B` is the singleton `{aᶜ}`. -/
@[simp]
theorem unsharpNeg_booleanAlgebra {B : Type*} [BooleanAlgebra B] (a : B) :
    unsharpNeg a = {aᶜ} := by
  ext x
  rw [mem_unsharpNeg_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    have hle : x ≤ aᶜ := (disjoint_iff.mpr (inf_comm x a ▸ hx)).le_compl_right
    exact (hmax aᶜ inf_compl_eq_bot hle).symm
  · rintro rfl
    refine ⟨inf_compl_eq_bot, fun y hy hle ↦ ?_⟩
    exact le_antisymm ((disjoint_iff.mpr (inf_comm y a ▸ hy)).le_compl_right) hle

/-- Every element of a Boolean algebra is sharp. -/
theorem isSharp_booleanAlgebra {B : Type*} [BooleanAlgebra B] (a : B) : IsSharp a := by
  rw [isSharp_iff, ← setUnsharpNeg_singleton, setUnsharpNeg_singleton,
    unsharpNeg_booleanAlgebra, setUnsharpNeg_singleton, unsharpNeg_booleanAlgebra, compl_compl]

/-- Every height-2 modular lattice `ModularM I` satisfies the Ascending Chain Condition. -/
theorem wellFoundedGT_modularM (I : Type*) : WellFoundedGT (ModularM I) :=
  ⟨fun x ↦ by
    have htop : Acc (fun a b : ModularM I ↦ b < a) ModularM.top :=
      ⟨ModularM.top, fun _ h ↦ absurd h not_top_lt⟩
    have hatom : ∀ i : I, Acc (fun a b : ModularM I ↦ b < a) (ModularM.atom i) := by
      intro i
      refine ⟨ModularM.atom i, fun y hy ↦ ?_⟩
      rcases y with _ | j | _
      · exact absurd hy.le (by simp [ModularM.le_def])
      · exact absurd hy.le (by simp [ModularM.le_def, hy.ne])
      · exact htop
    rcases x with _ | i | _
    · refine ⟨ModularM.bot, fun y hy ↦ ?_⟩
      rcases y with _ | j | _
      · exact absurd hy (lt_irrefl _)
      · exact hatom j
      · exact htop
    · exact hatom i
    · exact htop⟩

/-- In `ModularM I`, `ModularM.bot^0 = {⊤}`. -/
@[simp]
theorem unsharpNeg_modularM_bot (I : Type*) :
    unsharpNeg (ModularM.bot : ModularM I) = {⊤} :=
  unsharpNeg_bot_eq_singleton_top

/-- In `ModularM I`, `ModularM.top^0 = {⊥}`. -/
@[simp]
theorem unsharpNeg_modularM_top (I : Type*) :
    unsharpNeg (ModularM.top : ModularM I) = {⊥} :=
  unsharpNeg_top_eq_singleton_bot

/-- For the 1-atom bounded modular lattice `ModularM Unit` of length 2, `atom ()` is the unique
atom, its unsharp negation is `{⊥}`, its double unsharp negation is `{⊤}`, and it is not sharp. -/
theorem not_isSharp_modularM_unit :
    ((⊥ : ModularM Unit) < .atom () ∧ (.atom () : ModularM Unit) < ⊤) ∧
      ({x : ModularM Unit | IsAtom x} = {.atom ()}) ∧
      unsharpNeg (ModularM.atom ()) = {⊥} ∧
      setUnsharpNeg (unsharpNeg (ModularM.atom ())) = {⊤} ∧
      ¬ IsSharp (ModularM.atom ()) := by
  have hlt1 : (⊥ : ModularM Unit) < .atom () := by
    rw [ModularM.bot_eq, lt_iff_le_and_ne, ModularM.le_def]
    exact ⟨Or.inl rfl, fun h ↦ by cases h⟩
  have hlt2 : (.atom () : ModularM Unit) < ⊤ := by
    rw [ModularM.top_eq, lt_iff_le_and_ne, ModularM.le_def]
    exact ⟨Or.inr (Or.inl rfl), fun h ↦ by cases h⟩
  have hatoms : {x : ModularM Unit | IsAtom x} = {.atom ()} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsAtom]
    constructor
    · rintro ⟨hxbot, hx⟩
      rcases x with _ | ⟨⟩ | _
      · exact absurd rfl hxbot
      · rfl
      · have heq := hx (.atom ()) hlt2
        rw [ModularM.bot_eq] at heq
        cases heq
    · rintro rfl
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rw [ModularM.bot_eq]
        intro h
        cases h
      rcases b with _ | ⟨⟩ | _
      · rfl
      · exact absurd hb (lt_irrefl _)
      · exact absurd hb.le (by simp [ModularM.le_def])
  have hneg : unsharpNeg (ModularM.atom ()) = {⊥} := by
    ext x
    rw [mem_unsharpNeg_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, _⟩
      rcases x with _ | ⟨⟩ | _
      · rfl
      · rw [inf_idem, ModularM.bot_eq] at hx
        cases hx
      · rw [ModularM.inf_top, ModularM.bot_eq] at hx
        cases hx
    · rintro rfl
      refine ⟨inf_bot_eq _, fun y hy _ ↦ ?_⟩
      rcases y with _ | ⟨⟩ | _
      · rfl
      · rw [inf_idem, ModularM.bot_eq] at hy
        cases hy
      · rw [ModularM.inf_top, ModularM.bot_eq] at hy
        cases hy
  have hdbl : setUnsharpNeg (unsharpNeg (ModularM.atom ())) = {⊤} := by
    rw [hneg, setUnsharpNeg_singleton, unsharpNeg_bot_eq_singleton_top]
  refine ⟨⟨hlt1, hlt2⟩, hatoms, hneg, hdbl, ?_⟩
  rw [isSharp_iff, hdbl, Set.singleton_eq_singleton_iff, ModularM.top_eq]
  intro h
  cases h

/-- In `ModularM I` with `[Nontrivial I]`, the unsharp negation of `atom i` is
`{atom j | j ≠ i}`. -/
theorem unsharpNeg_modularM_atom {I : Type*} [Nontrivial I] (i : I) :
    unsharpNeg (ModularM.atom i) = {x : ModularM I | ∃ j : I, j ≠ i ∧ x = .atom j} := by
  ext x
  rw [mem_unsharpNeg_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    rcases x with _ | j | _
    · obtain ⟨j, hj⟩ := exists_ne i
      have hjbot : ModularM.atom i ⊓ .atom j = ⊥ := ModularM.atom_inf_atom_of_ne hj.symm
      have heq := hmax (.atom j) hjbot bot_le
      cases heq
    · refine ⟨j, ?_, rfl⟩
      rintro rfl
      rw [inf_idem, ModularM.bot_eq] at hx
      cases hx
    · rw [ModularM.inf_top, ModularM.bot_eq] at hx
      cases hx
  · rintro ⟨j, hji, rfl⟩
    refine ⟨ModularM.atom_inf_atom_of_ne hji.symm, fun y hy hle ↦ ?_⟩
    rcases y with _ | k | _
    · rw [ModularM.le_def] at hle
      rcases hle with h | h | h <;> cases h
    · rw [ModularM.le_def] at hle
      rcases hle with h | h | h
      · cases h
      · cases h
      · exact h.symm
    · rw [ModularM.inf_top, ModularM.bot_eq] at hy
      cases hy

/-- Every element of `ModularM I` is sharp whenever `I` has at least two elements (`n ≥ 2`). -/
theorem isSharp_modularM {I : Type*} [Nontrivial I] (x : ModularM I) : IsSharp x := by
  rw [isSharp_iff]
  rcases x with _ | i | _
  · change setUnsharpNeg (unsharpNeg (⊥ : ModularM I)) = {⊥}
    rw [unsharpNeg_bot_eq_singleton_top, setUnsharpNeg_singleton, unsharpNeg_top_eq_singleton_bot]
  · rw [unsharpNeg_modularM_atom]
    ext y
    rw [mem_setUnsharpNeg_iff, Set.mem_singleton_iff]
    have hne : ({x : ModularM I | ∃ j : I, j ≠ i ∧ x = .atom j}).Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨.atom j, j, hj, rfl⟩
    rw [setInf_singleton_eq_singleton_bot_iff]
    constructor
    · rintro ⟨⟨_, hy⟩, hmax⟩
      rcases y with _ | k | _
      · have hij : ∀ a ∈ ({x : ModularM I | ∃ j : I, j ≠ i ∧ x = .atom j}),
            a ⊓ ModularM.atom i = ⊥ := by
          rintro _ ⟨m, hm, rfl⟩
          exact ModularM.atom_inf_atom_of_ne hm
        have hboti : setInf {x : ModularM I | ∃ j : I, j ≠ i ∧ x = .atom j} {.atom i} = {⊥} :=
          setInf_singleton_eq_singleton_bot_iff.mpr ⟨hne, hij⟩
        have heq := hmax (.atom i) hboti bot_le
        cases heq
      · by_contra hki
        have hkne : k ≠ i := fun h ↦ hki (h ▸ rfl)
        have hkmem : ModularM.atom k ∈ ({x : ModularM I | ∃ j : I, j ≠ i ∧ x = .atom j}) :=
          ⟨k, hkne, rfl⟩
        have hkk := hy (.atom k) hkmem
        rw [inf_idem, ModularM.bot_eq] at hkk
        cases hkk
      · obtain ⟨j, hj⟩ := exists_ne i
        have htop := hy (.atom j) ⟨j, hj, rfl⟩
        rw [ModularM.inf_top, ModularM.bot_eq] at htop
        cases htop
    · rintro rfl
      refine ⟨⟨hne, ?_⟩, fun z hz hle ↦ ?_⟩
      · rintro _ ⟨m, hm, rfl⟩
        exact ModularM.atom_inf_atom_of_ne hm
      · rcases setInf_singleton_eq_singleton_bot_iff.mp hz with ⟨_, hzb⟩
        rcases z with _ | k | _
        · rw [ModularM.le_def] at hle
          rcases hle with h | h | h <;> cases h
        · rw [ModularM.le_def] at hle
          rcases hle with h | h | h
          · cases h
          · cases h
          · exact h.symm
        · obtain ⟨j, hj⟩ := exists_ne i
          have htop := hzb (.atom j) ⟨j, hj, rfl⟩
          rw [ModularM.inf_top, ModularM.bot_eq] at htop
          cases htop
  · change setUnsharpNeg (unsharpNeg (⊤ : ModularM I)) = {⊤}
    rw [unsharpNeg_top_eq_singleton_bot, setUnsharpNeg_singleton, unsharpNeg_bot_eq_singleton_top]

/-- Refutation of strong subset inequality `x^0 ∧ y^0 ≤ (x ⊓ y)^0` on `ModularM (Fin 3)` for
`x = y = atom 0`. -/
theorem not_setStrongLe_modularM_fin_three :
    ¬ Order.SetStrongLe
        (setInf (unsharpNeg (ModularM.atom (0 : Fin 3))) (unsharpNeg (ModularM.atom 0)))
        (unsharpNeg (ModularM.atom 0 ⊓ ModularM.atom 0)) := by
  rw [inf_idem, unsharpNeg_modularM_atom]
  intro h
  have h1 : (ModularM.atom (1 : Fin 3)) ∈
      {x : ModularM (Fin 3) | ∃ j : Fin 3, j ≠ 0 ∧ x = .atom j} :=
    ⟨1, by decide, rfl⟩
  have h2 : (ModularM.atom (2 : Fin 3)) ∈
      {x : ModularM (Fin 3) | ∃ j : Fin 3, j ≠ 0 ∧ x = .atom j} :=
    ⟨2, by decide, rfl⟩
  have h1_le_2 : ModularM.atom (1 : Fin 3) ≤ ModularM.atom 2 := by
    have := h (mem_setInf_iff.mpr ⟨_, h1, _, h1, rfl⟩) h2
    rwa [inf_idem] at this
  rw [ModularM.le_def] at h1_le_2
  rcases h1_le_2 with hbot | htop | heq
  · cases hbot
  · cases htop
  · exact absurd (ModularM.atom.inj heq) (by decide)

section ProductSharpness

/-- For a binary product `S × T`, `unsharpNeg (a, b) = (unsharpNeg a) ×ˢ (unsharpNeg b)`. -/
theorem unsharpNeg_prod {S T : Type*} [SemilatticeInf S] [OrderBot S]
    [SemilatticeInf T] [OrderBot T] (a : S) (b : T) :
    unsharpNeg (a, b) = unsharpNeg a ×ˢ unsharpNeg b := by
  ext ⟨x, y⟩
  rw [mem_unsharpNeg_iff, Set.mem_prod, mem_unsharpNeg_iff, mem_unsharpNeg_iff]
  have heq : ∀ u₁ u₂ : S, ∀ v₁ v₂ : T, (u₁, v₁) ⊓ (u₂, v₂) = (⊥ : S × T) ↔
      u₁ ⊓ u₂ = ⊥ ∧ v₁ ⊓ v₂ = ⊥ := fun u₁ u₂ v₁ v₂ ↦ by
    change (u₁ ⊓ u₂, v₁ ⊓ v₂) = (⊥, ⊥) ↔ _
    exact Prod.ext_iff
  simp only [heq, Prod.le_def, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hax, hby⟩, hmax⟩
    refine ⟨⟨hax, fun x' hax' hxx' ↦ ?_⟩, ⟨hby, fun y' hby' hyy' ↦ ?_⟩⟩
    · exact (hmax (x', y) ⟨hax', hby⟩ ⟨hxx', le_rfl⟩).1
    · exact (hmax (x, y') ⟨hax, hby'⟩ ⟨le_rfl, hyy'⟩).2
  · rintro ⟨⟨hax, hx⟩, ⟨hby, hy⟩⟩
    refine ⟨⟨hax, hby⟩, fun ⟨x', y'⟩ ⟨hax', hby'⟩ ⟨hxx', hyy'⟩ ↦ ?_⟩
    exact ⟨hx x' hax' hxx', hy y' hby' hyy'⟩

/-- Double unsharp negation commutes with binary products when component negations are nonempty. -/
theorem setUnsharpNeg_prod {S T : Type*} [SemilatticeInf S] [OrderBot S]
    [SemilatticeInf T] [OrderBot T] {A : Set S} {B : Set T}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    setUnsharpNeg (A ×ˢ B) = setUnsharpNeg A ×ˢ setUnsharpNeg B := by
  rw [setUnsharpNeg_eq_of_nonempty (hA.prod hB), setUnsharpNeg_eq_of_nonempty hA,
    setUnsharpNeg_eq_of_nonempty hB]
  ext ⟨x, y⟩
  have heq : ∀ u₁ u₂ : S, ∀ v₁ v₂ : T, (u₁, v₁) ⊓ (u₂, v₂) = (⊥ : S × T) ↔
      u₁ ⊓ u₂ = ⊥ ∧ v₁ ⊓ v₂ = ⊥ := fun u₁ u₂ v₁ v₂ ↦ by
    change (u₁ ⊓ u₂, v₁ ⊓ v₂) = (⊥, ⊥) ↔ _
    exact Prod.ext_iff
  simp only [Order.mem_maximalElements_iff, Set.mem_ofPred_eq, Set.mem_prod, Prod.forall,
    heq, Prod.le_def, Prod.ext_iff]
  constructor
  · rintro ⟨hxy, hmax⟩
    refine ⟨⟨fun a ha ↦ ?_, fun x' hx' hxx' ↦ ?_⟩, ⟨fun b hb ↦ ?_, fun y' hy' hyy' ↦ ?_⟩⟩
    · obtain ⟨b₀, hb₀⟩ := hB
      exact (hxy a b₀ ⟨ha, hb₀⟩).1
    · refine (hmax x' y (fun a b ⟨ha, hb⟩ ↦ ⟨hx' a ha, (hxy a b ⟨ha, hb⟩).2⟩) ⟨hxx', le_rfl⟩).1
    · obtain ⟨a₀, ha₀⟩ := hA
      exact (hxy a₀ b ⟨ha₀, hb⟩).2
    · refine (hmax x y' (fun a b ⟨ha, hb⟩ ↦ ⟨(hxy a b ⟨ha, hb⟩).1, hy' b hb⟩) ⟨le_rfl, hyy'⟩).2
  · rintro ⟨⟨hxA, hxmax⟩, ⟨hyB, hymax⟩⟩
    refine ⟨fun a b ⟨ha, hb⟩ ↦ ⟨hxA a ha, hyB b hb⟩, fun x' y' hxy' ⟨hxx', hyy'⟩ ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ := hB
    obtain ⟨a₀, ha₀⟩ := hA
    exact ⟨hxmax x' (fun a ha ↦ (hxy' a b₀ ⟨ha, hb₀⟩).1) hxx',
      hymax y' (fun b hb ↦ (hxy' a₀ b ⟨ha₀, hb⟩).2) hyy'⟩

private lemma nonempty_unsharpNeg_of_isSharp {S : Type*} [SemilatticeInf S] [OrderBot S]
    {a : S} (ha : IsSharp a) : (unsharpNeg a).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hmem : a ∈ setUnsharpNeg (∅ : Set S) := by
    rw [isSharp_iff, h] at ha
    rw [ha]
    exact Set.mem_singleton a
  rw [mem_setUnsharpNeg_iff, setInf_empty_left] at hmem
  exact Set.singleton_ne_empty ⊥ hmem.1.symm

/-- Sharpness is preserved by binary products. -/
theorem isSharp_prod {S T : Type*} [SemilatticeInf S] [OrderBot S]
    [SemilatticeInf T] [OrderBot T] {a : S} {b : T}
    (ha : IsSharp a) (hb : IsSharp b) : IsSharp (a, b) := by
  have hna : (unsharpNeg a).Nonempty := nonempty_unsharpNeg_of_isSharp ha
  have hnb : (unsharpNeg b).Nonempty := nonempty_unsharpNeg_of_isSharp hb
  rw [isSharp_iff, unsharpNeg_prod a b, setUnsharpNeg_prod hna hnb]
  rw [isSharp_iff] at ha hb
  rw [ha, hb, Set.singleton_prod_singleton]

/-- In `Bool × ModularM Unit`, the element `(false, atom ())` is not sharp, refuting sharpness of
products with `M₁`. -/
theorem not_isSharp_bool_prod_modularM_unit :
    ¬ IsSharp ((false, ModularM.atom ()) : Bool × ModularM Unit) := by
  have hb : (unsharpNeg false).Nonempty := ⟨true, by rw [unsharpNeg_booleanAlgebra]; rfl⟩
  have hm : (unsharpNeg (ModularM.atom ())).Nonempty :=
    ⟨⊥, by rw [not_isSharp_modularM_unit.2.2.1]; rfl⟩
  rw [isSharp_iff, unsharpNeg_prod false (ModularM.atom ()), setUnsharpNeg_prod hb hm,
    unsharpNeg_booleanAlgebra, setUnsharpNeg_singleton, unsharpNeg_booleanAlgebra,
    not_isSharp_modularM_unit.2.2.2.1, Set.singleton_prod_singleton]
  intro h
  have hmem : (false, (⊤ : ModularM Unit)) ∈ ({(false, ModularM.atom ())} : Set _) := by
    rw [← h]
    exact Set.mem_singleton _
  rw [Set.mem_singleton_iff, Prod.ext_iff, ModularM.top_eq] at hmem
  cases hmem.2

private lemma setUnsharpNeg_pi {J : Type*} {S : J → Type*}
    [∀ j, SemilatticeInf (S j)] [∀ j, OrderBot (S j)]
    {A : ∀ j, Set (S j)} (hA : ∀ j, (A j).Nonempty) :
    setUnsharpNeg (Set.pi Set.univ A) = Set.pi Set.univ (fun j ↦ setUnsharpNeg (A j)) := by
  classical
  have hAne : (Set.pi Set.univ A).Nonempty :=
    ⟨fun j ↦ Classical.choose (hA j), fun j _ ↦ Classical.choose_spec (hA j)⟩
  rw [setUnsharpNeg_eq_of_nonempty hAne]
  ext x
  simp only [Order.mem_maximalElements_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_true_left, setUnsharpNeg_eq_of_nonempty (hA _)]
  constructor
  · rintro ⟨hx, hmax⟩ j
    refine ⟨fun a ha ↦ ?_, fun y hy hxy ↦ ?_⟩
    · let g : ∀ k, S k := fun k ↦ if h : k = j then h ▸ a else Classical.choose (hA k)
      have hg : ∀ k, g k ∈ A k := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [g] using ha
        · simpa [g, hkj] using Classical.choose_spec (hA k)
      have hgx := congrFun (hx g hg) j
      simpa [g] using hgx
    · let x' : ∀ k, S k := Function.update x j y
      have hx' : ∀ g, (∀ k, g k ∈ A k) → g ⊓ x' = ⊥ := by
        intro g hg
        funext k
        by_cases hkj : k = j
        · subst hkj
          simpa [x'] using hy (g k) (hg k)
        · simpa [x', hkj] using congrFun (hx g hg) k
      have hle : x ≤ x' := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simpa [x'] using hxy
        · simp [x', hkj]
      have heq := congrFun (hmax x' hx' hle) j
      simpa [x'] using heq
  · intro hx
    refine ⟨fun g hg ↦ funext fun j ↦ (hx j).1 (g j) (hg j), fun z hz hxz ↦ funext fun j ↦ ?_⟩
    refine (hx j).2 (z j) (fun a ha ↦ ?_) (hxz j)
    let g : ∀ k, S k := fun k ↦ if h : k = j then h ▸ a else Classical.choose (hA k)
    have hg : ∀ k, g k ∈ A k := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa [g] using ha
      · simpa [g, hkj] using Classical.choose_spec (hA k)
    simpa [g] using congrFun (hz g hg) j

/-- In an arbitrary indexed product `∀ j, S j`,
`unsharpNeg f = Set.pi Set.univ (fun j ↦ unsharpNeg (f j))`. -/
theorem unsharpNeg_pi {J : Type*} {S : J → Type*}
    [∀ j, SemilatticeInf (S j)] [∀ j, OrderBot (S j)] (f : ∀ j, S j) :
    unsharpNeg f = Set.pi Set.univ (fun j ↦ unsharpNeg (f j)) := by
  have h1 : unsharpNeg f = setUnsharpNeg ({f} : Set (∀ j, S j)) :=
    (setUnsharpNeg_singleton f).symm
  have hpi : ({f} : Set (∀ j, S j)) = Set.pi Set.univ (fun j ↦ {f j}) := by
    ext g
    simp [funext_iff]
  rw [h1, hpi, setUnsharpNeg_pi (fun j ↦ Set.singleton_nonempty (f j))]
  simp only [setUnsharpNeg_singleton]

/-- Sharpness is preserved by arbitrary indexed products. -/
theorem isSharp_pi {J : Type*} {S : J → Type*}
    [∀ j, SemilatticeInf (S j)] [∀ j, OrderBot (S j)] {f : ∀ j, S j}
    (hf : ∀ j, IsSharp (f j)) : IsSharp f := by
  have hne : ∀ j, (unsharpNeg (f j)).Nonempty := fun j ↦ nonempty_unsharpNeg_of_isSharp (hf j)
  rw [isSharp_iff, unsharpNeg_pi f, setUnsharpNeg_pi hne]
  ext g
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_singleton_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hj := hf j
  rw [isSharp_iff] at hj
  rw [hj, Set.mem_singleton_iff]

/-- Repaired sharpness theorem for arbitrary direct products of a Boolean algebra and a family of
height-2 modular lattices `ModularM (I j)` with at least two atoms (`[∀ j, Nontrivial (I j)]`). -/
theorem isSharp_boolean_prod_pi_modularM {B : Type*} [BooleanAlgebra B]
    {J : Type*} {I : J → Type*} [∀ j, Nontrivial (I j)]
    (z : B × (∀ j : J, ModularM (I j))) : IsSharp z :=
  isSharp_prod (isSharp_booleanAlgebra z.1) (isSharp_pi fun j ↦ isSharp_modularM (z.2 j))

end ProductSharpness

end SharpClassification

/-! ### Axiomatic Characterization of Unsharp Negation -/

section AxiomaticCharacterization

variable {S : Type*} [SemilatticeInf S] [OrderBot S]

/-- Under the Ascending Chain Condition, a unary operator `op : S → Set S` coincides with
`unsharpNeg` if and only if it satisfies `(P1)`–`(P4)` (antichain values, `⊥`-neutrality,
complementarity `{x} ∧ op x ≈₁ {⊥}`, and `{x} ∧ op (x ⊓ y) ≈₁ {x} ∧ op y`). -/
theorem eq_unsharpNeg_iff [WellFoundedGT S] {op : S → Set S} :
    (∀ x : S, op x = unsharpNeg x) ↔
      (∀ x : S, IsAntichain (· ≤ ·) (op x)) ∧
        (∀ x : S, Order.CofinalEquiv (setInf ({x} : Set S) (op ⊥)) {x}) ∧
        (∀ x : S, Order.CofinalEquiv (setInf ({x} : Set S) (op x)) {⊥}) ∧
        (∀ x y : S, Order.CofinalEquiv
          (setInf ({x} : Set S) (op (x ⊓ y))) (setInf ({x} : Set S) (op y))) := by
  constructor
  · intro hop
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hop x]; exact isAntichain_unsharpNeg x
    · rw [hop ⊥]; exact cofinalEquiv_setInf_unsharpNeg_bot x
    · rw [hop x, singleton_setInf_unsharpNeg x]
    · rw [hop (x ⊓ y), hop y]; exact cofinalEquiv_setInf_unsharpNeg_inf x y
  · rintro ⟨hP1, hP2, hP3, hP4⟩ x
    have hiff : ∀ y : S, x ⊓ y = ⊥ ↔ IsCofinalFor ({y} : Set S) (op x) := by
      intro y
      constructor
      · intro hxy
        have h1 : IsCofinalFor ({y} : Set S) (setInf ({y} : Set S) (op ⊥)) := (hP2 y).2
        have h2 : setInf ({y} : Set S) (op ⊥) = setInf ({y} : Set S) (op (y ⊓ x)) := by
          rw [inf_comm, hxy]
        have h3 : IsCofinalFor (setInf ({y} : Set S) (op (y ⊓ x))) (setInf ({y} : Set S) (op x)) :=
          (hP4 y x).1
        have h4 : IsCofinalFor (setInf ({y} : Set S) (op x)) (op x) :=
          isCofinalFor_setInf_right {y} (op x)
        have htrans := (isPreorder_isCofinalFor S).2
        exact htrans h1 (h2 ▸ htrans h3 h4)
      · intro hy
        have h1 : IsCofinalFor (setInf ({x} : Set S) {y}) (setInf ({x} : Set S) (op x)) :=
          isCofinalFor_setInf ((isPreorder_isCofinalFor S).1 {x}) hy
        have h2 : IsCofinalFor (setInf ({x} : Set S) (op x)) {⊥} := (hP3 x).1
        have h3 : IsCofinalFor ({x ⊓ y} : Set S) {⊥} := by
          rw [← setInf_singleton_singleton x y]
          exact (isPreorder_isCofinalFor S).2 h1 h2
        rw [isCofinalFor_singleton_left_iff] at h3
        obtain ⟨_, hmem, hle⟩ := h3
        rw [Set.mem_singleton_iff.mp hmem] at hle
        exact le_bot_iff.mp hle
    have hset : {y : S | x ⊓ y = ⊥} = {y : S | IsCofinalFor ({y} : Set S) (op x)} := by
      ext y
      exact hiff y
    rw [unsharpNeg_def, hset, maximalElements_isCofinalFor_eq_of_isAntichain (hP1 x)]

/-- Equivalent axiomatic characterization of `unsharpNeg` using the exact equality form
`{x} ∧ op x = {⊥}` for `(P3)`. -/
theorem eq_unsharpNeg_iff_eq_singleton_bot [WellFoundedGT S] {op : S → Set S} :
    (∀ x : S, op x = unsharpNeg x) ↔
      (∀ x : S, IsAntichain (· ≤ ·) (op x)) ∧
        (∀ x : S, Order.CofinalEquiv (setInf ({x} : Set S) (op ⊥)) {x}) ∧
        (∀ x : S, setInf ({x} : Set S) (op x) = {⊥}) ∧
        (∀ x y : S, Order.CofinalEquiv
          (setInf ({x} : Set S) (op (x ⊓ y))) (setInf ({x} : Set S) (op y))) := by
  simp only [eq_unsharpNeg_iff, cofinalEquiv_singleton_bot_iff]

end AxiomaticCharacterization

end Papers.arxiv_2301_02205
