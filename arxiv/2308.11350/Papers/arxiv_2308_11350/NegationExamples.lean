module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The
   intuitionistic-like logic based on a poset", arXiv:2308.11350,
   https://arxiv.org/abs/2308.11350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Preorder.Finite
public import Papers.arxiv_2308_11350.Implication

/-!
# Finite Poset Examples for Negation and Counterexamples for Statement Discrepancies

This module formalizes Examples 3.2 (Fig. 1) and 3.3 (Fig. 2) from Ivan Chajda and Helmut Länger,
*"The intuitionistic-like logic based on a poset"* (`arXiv:2308.11350v1`), together with formal
counterexamples on those posets for the three statement discrepancies in Sections 3 and 4
documented in `README.md#formalization-notes`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.Fig1Poset`: the 8-element non-lattice bounded poset of Fig. 1,
  with complete verification of its $x^0$ and $x^{00}$ tables, $x^{00} = \{x\}$ for $x \ne e$,
  $e^{00} = \{1\} \ne \{e\}$, and $e^{000} = e^0$.
- `Papers.arxiv_2308_11350.Fig2Poset`: the 8-element non-lattice bounded poset of Fig. 2,
  with complete verification of its $x^0$ and $x^{00}$ tables and $c \le f$ with
  $f^0 \le_1 c^0$ yet $f^0 \not\le c^0$.
- `Papers.arxiv_2308_11350.not_elemNeg_anti_setLE`: disproof of $a \le b \implies b^0 \le a^0$
  (Theorem 3.1(iv)) on `Fig2Poset`.
- `Papers.arxiv_2308_11350.Fig1Poset.rawNegOperatorConditions_const_bot`,
  `Papers.arxiv_2308_11350.not_eq_elemNeg_of_rawNegOperatorConditions`: disproof of
  $(2) \Rightarrow (1)$ in Theorem 3.4 without $0^0 = \{1\}$ on `Fig1Poset`.
- `Papers.arxiv_2308_11350.not_setImp_singleton_top_eq_self`: disproof of $\{1\} \to A = A$ for
  arbitrary nonempty $A \subseteq P$ (Theorem 4.1(vii)) on `Fig1Poset`.

## Source correspondence

- `main.tex` (Example 3.2, Fig. 1, lines 152–205): `Fig1Poset`,
  `Fig1Poset.elemNeg_table`, `Fig1Poset.doubleNeg_table`, `Fig1Poset.doubleNeg_summary`.
- `main.tex` (Example 3.3, Fig. 2, lines 207–260): `Fig2Poset`,
  `Fig2Poset.elemNeg_table`, `Fig2Poset.doubleNeg_table`, `Fig2Poset.antitone_counterexample`.

## Formalization Notes

- Disproves the strong-order element clause $a \le b \implies b^0 \le a^0$ of Theorem 3.1(iv)
  (`main.tex:121`) via `Fig2Poset` (`not_elemNeg_anti_setLE`).
- Disproves $(2) \Rightarrow (1)$ of Theorem 3.4 (`main.tex:264-275`) when the boundary condition
  $0^0 = \{1\}$ (used on `main.tex:284`) is omitted (`not_eq_elemNeg_of_rawNegOperatorConditions`).
- Disproves $\{1\} \to A = A$ for arbitrary nonempty $A \subseteq P$ in Theorem 4.1(vii)
  (`main.tex:351`) via $A = \{a, d\}$ in `Fig1Poset` (`not_setImp_singleton_top_eq_self`).
-/

public section

namespace Papers.arxiv_2308_11350

/-- Eight-element bounded poset $\{0, a, b, c, d, e, f, 1\}$ with atoms $a, b, c$, coatoms
$d, e, f$, and covering relations $a < d, e$, $b < d, e, f$, $c < e, f$. -/
inductive Fig1Poset : Type
  | zero | a | b | c | d | e | f | one
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFig1Poset

namespace Fig1Poset

/-- Finite enumeration of `Fig1Poset`. -/
@[nolint defsWithUnderscore]
instance instFintype : Fintype Fig1Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .one}
  complete x := by cases x <;> decide

/-- Boolean decision procedure for the partial order on `Fig1Poset`. -/
@[nolint defsWithUnderscore]
def leBool : Fig1Poset → Fig1Poset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e | .b, .f => true
  | .c, .c | .c, .e | .c, .f => true
  | .d, .d => true
  | .e, .e => true
  | .f, .f => true
  | _, _ => false

/-- Partial order structure on `Fig1Poset`. -/
@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder Fig1Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool] <;> cases z <;> simp_all
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool]

/-- Decidable order relation on `Fig1Poset`. -/
@[nolint defsWithUnderscore]
instance instDecidableLE : DecidableRel ((· ≤ ·) : Fig1Poset → Fig1Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded poset structure on `Fig1Poset` with bottom `zero` and top `one`. -/
@[nolint defsWithUnderscore]
instance instBoundedOrder : BoundedOrder Fig1Poset where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

/-- `Fig1Poset` is not a meet-semilattice: `d` and `e` have incomparable maximal lower bounds `a`
and `b`, hence no greatest lower bound. -/
theorem not_exists_isGLB_d_e : ¬ ∃ m : Fig1Poset, IsGLB {.d, .e} m := by
  rintro ⟨m, hm⟩
  have ham : .a ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hbm : .b ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hmd : m ≤ .d := hm.1 (by simp)
  have hme : m ≤ .e := hm.1 (by simp)
  cases m <;> revert ham hbm hmd hme <;> decide

lemma bot_eq_zero : (⊥ : Fig1Poset) = .zero := by rfl

lemma top_eq_one : (⊤ : Fig1Poset) = .one := by rfl

private lemma elemNeg_eq_of_forall {x : Fig1Poset} {S : Set Fig1Poset}
    (h : ∀ z : Fig1Poset,
      ((∀ w : Fig1Poset, (w ≤ x ∧ w ≤ z) ↔ w = .zero) ∧
        ∀ y : Fig1Poset, (∀ w : Fig1Poset, (w ≤ x ∧ w ≤ y) ↔ w = .zero) → z ≤ y → z = y) ↔
        z ∈ S) :
    elemNeg x = S := by
  ext z
  rw [mem_elemNeg_iff]
  have h1 : ∀ u : Fig1Poset,
      lowerCone x u = {⊥} ↔ ∀ w : Fig1Poset, (w ≤ x ∧ w ≤ u) ↔ w = .zero := by
    intro u
    simp only [Set.ext_iff, mem_lowerCone_iff, Set.mem_singleton_iff, bot_eq_zero]
  simpa only [h1] using h z

private lemma setNeg_eq_of_forall {A S : Set Fig1Poset}
    (h : ∀ z : Fig1Poset,
      ((∀ y ∈ A, ∀ w : Fig1Poset, (w ≤ z ∧ w ≤ y) ↔ w = .zero) ∧
        ∀ u : Fig1Poset, (∀ y ∈ A, ∀ w : Fig1Poset, (w ≤ u ∧ w ≤ y) ↔ w = .zero) →
          z ≤ u → z = u) ↔
        z ∈ S) :
    setNeg A = S := by
  ext z
  rw [mem_setNeg_iff]
  have h1 : ∀ u : Fig1Poset,
      (∀ y ∈ A, lowerCone u y = {⊥}) ↔
        ∀ y ∈ A, ∀ w : Fig1Poset, (w ≤ u ∧ w ≤ y) ↔ w = .zero := by
    intro u
    simp only [Set.ext_iff, mem_lowerCone_iff, Set.mem_singleton_iff, bot_eq_zero]
  simpa only [h1] using h z

/-- Complete evaluation table of the unsharp negation $x^0$ on `Fig1Poset`. -/
theorem elemNeg_table :
    elemNeg Fig1Poset.zero = {.one} ∧
    elemNeg Fig1Poset.a = {.f} ∧
    elemNeg Fig1Poset.b = {.a, .c} ∧
    elemNeg Fig1Poset.c = {.d} ∧
    elemNeg Fig1Poset.d = {.c} ∧
    elemNeg Fig1Poset.e = {.zero} ∧
    elemNeg Fig1Poset.f = {.a} ∧
    elemNeg Fig1Poset.one = {.zero} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply elemNeg_eq_of_forall
    intro z
    cases z <;> decide

/-- Complete evaluation table of the double unsharp negation $x^{00}$ on `Fig1Poset`. -/
theorem doubleNeg_table :
    setNeg (elemNeg Fig1Poset.zero) = {.zero} ∧
    setNeg (elemNeg Fig1Poset.a) = {.a} ∧
    setNeg (elemNeg Fig1Poset.b) = {.b} ∧
    setNeg (elemNeg Fig1Poset.c) = {.c} ∧
    setNeg (elemNeg Fig1Poset.d) = {.d} ∧
    setNeg (elemNeg Fig1Poset.e) = {.one} ∧
    setNeg (elemNeg Fig1Poset.f) = {.f} ∧
    setNeg (elemNeg Fig1Poset.one) = {.one} := by
  rcases elemNeg_table with ⟨h0, ha, hb, hc, hd, he, hf, h1⟩
  rw [h0, ha, hb, hc, hd, he, hf, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply setNeg_eq_of_forall
    intro z
    cases z <;> decide

/-- In `Fig1Poset`, $x^{00} = \{x\}$ for all $x \ne e$, whereas $e^{00} = \{1\} \ne \{e\}$ and
$e^{000} = e^0$. -/
theorem doubleNeg_summary :
    (∀ x : Fig1Poset, x ≠ .e → setNeg (elemNeg x) = {x}) ∧
    setNeg (elemNeg Fig1Poset.e) = {.one} ∧
    setNeg (elemNeg Fig1Poset.e) ≠ {.e} ∧
    setNeg (setNeg (elemNeg Fig1Poset.e)) = elemNeg Fig1Poset.e := by
  rcases elemNeg_table with ⟨_, _, _, _, _, he, _, _⟩
  rcases doubleNeg_table with ⟨h00, haa, hbb, hcc, hdd, hee, hff, h11⟩
  refine ⟨fun x hx ↦ ?_, hee, ?_, ?_⟩
  · cases x <;> simp_all
  · rw [hee]
    intro h
    cases Set.singleton_eq_singleton_iff.mp h
  · rw [hee, setNeg_singleton, he]
    exact elemNeg_top

/-- On `Fig1Poset`, the constant unary operator sending every element to `{⊥}` satisfies all three
conditions (P1), (P2), and (P3) (`RawNegOperatorConditions`), yet sends `⊥` to `{⊥} ≠ {⊤}`. -/
theorem rawNegOperatorConditions_const_bot :
    RawNegOperatorConditions (fun _ : Fig1Poset ↦ ({⊥} : Set Fig1Poset)) where
  isAntichain_neg _ := IsAntichain.singleton
  lowerCone_eq_singleton_bot x y hy := by
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact lowerCone_bot_right x
  setLowerCone_setEq1 x y := by
    have hlift :
        liftNeg (fun _ : Fig1Poset ↦ ({⊥} : Set Fig1Poset)) (lowerCone x y) = {⊥} := by
      have hset :
          {z : Fig1Poset |
            ∀ w ∈ lowerCone x y, setLE1 ({z} : Set Fig1Poset) ({⊥} : Set Fig1Poset)} = {⊥} := by
        ext z
        simp only [Set.mem_ofPred_eq, setLE1_singleton_singleton_iff, le_bot_iff,
          Set.mem_singleton_iff]
        exact ⟨fun hz ↦ hz ⊥ (bot_mem_lowerCone x y), fun hz _ _ ↦ hz⟩
      rw [liftNeg_def, hset, maxSet_singleton_bot]
    rw [hlift]
    exact setEq1_equivalence.refl _

end Fig1Poset

/-- Eight-element bounded poset $\{0, a, b, c, d, e, f, 1\}$ with $b, c, d < f < 1$ and maximal
chains $0 < a < 1$ and $0 < e < 1$. -/
inductive Fig2Poset : Type
  | zero | a | b | c | d | e | f | one
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFig2Poset

namespace Fig2Poset

/-- Finite enumeration of `Fig2Poset`. -/
@[nolint defsWithUnderscore]
instance instFintype : Fintype Fig2Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .one}
  complete x := by cases x <;> decide

/-- Boolean decision procedure for the partial order on `Fig2Poset`. -/
@[nolint defsWithUnderscore]
def leBool : Fig2Poset → Fig2Poset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a => true
  | .b, .b | .b, .f => true
  | .c, .c | .c, .f => true
  | .d, .d | .d, .f => true
  | .e, .e => true
  | .f, .f => true
  | _, _ => false

/-- Partial order structure on `Fig2Poset`. -/
@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder Fig2Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool] <;> cases z <;> simp_all
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool]

/-- Decidable order relation on `Fig2Poset`. -/
@[nolint defsWithUnderscore]
instance instDecidableLE : DecidableRel ((· ≤ ·) : Fig2Poset → Fig2Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded poset structure on `Fig2Poset` with bottom `zero` and top `one`. -/
@[nolint defsWithUnderscore]
instance instBoundedOrder : BoundedOrder Fig2Poset where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

private lemma bot_eq_zero : (⊥ : Fig2Poset) = .zero := rfl

private lemma elemNeg_eq_of_forall {x : Fig2Poset} {S : Set Fig2Poset}
    (h : ∀ z : Fig2Poset,
      ((∀ w : Fig2Poset, (w ≤ x ∧ w ≤ z) ↔ w = .zero) ∧
        ∀ y : Fig2Poset, (∀ w : Fig2Poset, (w ≤ x ∧ w ≤ y) ↔ w = .zero) → z ≤ y → z = y) ↔
        z ∈ S) :
    elemNeg x = S := by
  ext z
  rw [mem_elemNeg_iff]
  have h1 : ∀ u : Fig2Poset,
      lowerCone x u = {⊥} ↔ ∀ w : Fig2Poset, (w ≤ x ∧ w ≤ u) ↔ w = .zero := by
    intro u
    simp only [Set.ext_iff, mem_lowerCone_iff, Set.mem_singleton_iff, bot_eq_zero]
  simpa only [h1] using h z

private lemma setNeg_eq_of_forall {A S : Set Fig2Poset}
    (h : ∀ z : Fig2Poset,
      ((∀ y ∈ A, ∀ w : Fig2Poset, (w ≤ z ∧ w ≤ y) ↔ w = .zero) ∧
        ∀ u : Fig2Poset, (∀ y ∈ A, ∀ w : Fig2Poset, (w ≤ u ∧ w ≤ y) ↔ w = .zero) →
          z ≤ u → z = u) ↔
        z ∈ S) :
    setNeg A = S := by
  ext z
  rw [mem_setNeg_iff]
  have h1 : ∀ u : Fig2Poset,
      (∀ y ∈ A, lowerCone u y = {⊥}) ↔
        ∀ y ∈ A, ∀ w : Fig2Poset, (w ≤ u ∧ w ≤ y) ↔ w = .zero := by
    intro u
    simp only [Set.ext_iff, mem_lowerCone_iff, Set.mem_singleton_iff, bot_eq_zero]
  simpa only [h1] using h z

/-- Complete evaluation table of the unsharp negation $x^0$ on `Fig2Poset`. -/
theorem elemNeg_table :
    elemNeg Fig2Poset.zero = {.one} ∧
    elemNeg Fig2Poset.a = {.e, .f} ∧
    elemNeg Fig2Poset.b = {.a, .c, .d, .e} ∧
    elemNeg Fig2Poset.c = {.a, .b, .d, .e} ∧
    elemNeg Fig2Poset.d = {.a, .b, .c, .e} ∧
    elemNeg Fig2Poset.e = {.a, .f} ∧
    elemNeg Fig2Poset.f = {.a, .e} ∧
    elemNeg Fig2Poset.one = {.zero} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply elemNeg_eq_of_forall
    intro z
    cases z <;> decide

/-- Complete evaluation table of the double unsharp negation $x^{00}$ on `Fig2Poset`. -/
theorem doubleNeg_table :
    setNeg (elemNeg Fig2Poset.zero) = {.zero} ∧
    setNeg (elemNeg Fig2Poset.a) = {.a} ∧
    setNeg (elemNeg Fig2Poset.b) = {.b} ∧
    setNeg (elemNeg Fig2Poset.c) = {.c} ∧
    setNeg (elemNeg Fig2Poset.d) = {.d} ∧
    setNeg (elemNeg Fig2Poset.e) = {.e} ∧
    setNeg (elemNeg Fig2Poset.f) = {.f} ∧
    setNeg (elemNeg Fig2Poset.one) = {.one} := by
  rcases elemNeg_table with ⟨h0, ha, hb, hc, hd, he, hf, h1⟩
  rw [h0, ha, hb, hc, hd, he, hf, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply setNeg_eq_of_forall
    intro z
    cases z <;> decide

/-- In `Fig2Poset`, $c \le f$ and $f^0 \le_1 c^0$, whereas $f^0 = \{a, e\} \not\le
\{a, b, d, e\} = c^0$. -/
theorem antitone_counterexample :
    Fig2Poset.c ≤ Fig2Poset.f ∧
    setLE1 (elemNeg Fig2Poset.f) (elemNeg Fig2Poset.c) ∧
    ¬ setLE (elemNeg Fig2Poset.f) (elemNeg Fig2Poset.c) := by
  rcases elemNeg_table with ⟨_, _, _, hc, _, _, hf, _⟩
  refine ⟨by decide, ?_, ?_⟩
  · rw [hf, hc, setLE1_def]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨.a, Or.inl rfl, le_rfl⟩
    · exact ⟨.e, Or.inr (Or.inr (Or.inr rfl)), le_rfl⟩
  · rw [hf, hc, setLE_def]
    intro h
    have hab : Fig2Poset.a ≤ Fig2Poset.b := h .a (by simp) .b (by simp)
    revert hab
    decide

end Fig2Poset

/-- Counterexample showing that $a \le b$ does not imply the strong subset order $b^0 \le a^0$ on
bounded posets satisfying the ascending chain condition. -/
theorem not_elemNeg_anti_setLE :
    ¬ ∀ (P : Type) [PartialOrder P] [BoundedOrder P] [WellFoundedGT P] (a b : P),
      a ≤ b → setLE (elemNeg b) (elemNeg a) := by
  intro h
  rcases Fig2Poset.antitone_counterexample with ⟨hcf, _, hnot⟩
  exact hnot (h Fig2Poset Fig2Poset.c Fig2Poset.f hcf)

/-- Counterexample showing that conditions (P1), (P2), and (P3) alone (`RawNegOperatorConditions`,
without $\bot^0 = \{\top\}$) do not imply that a nonempty-subset-valued operator coincides with
`elemNeg` on bounded posets satisfying the ascending chain condition. -/
theorem not_eq_elemNeg_of_rawNegOperatorConditions :
    ¬ ∀ (P : Type) [PartialOrder P] [BoundedOrder P] [WellFoundedGT P] (neg : P → Set P),
      (∀ x : P, (neg x).Nonempty) →
        RawNegOperatorConditions neg → (∀ x : P, neg x = elemNeg x) := by
  intro h
  have heq := h Fig1Poset (fun _ ↦ ({⊥} : Set Fig1Poset))
    (fun _ ↦ Set.singleton_nonempty ⊥) Fig1Poset.rawNegOperatorConditions_const_bot ⊥
  rw [elemNeg_bot, Fig1Poset.bot_eq_zero, Fig1Poset.top_eq_one] at heq
  have hzero_eq_one : (Fig1Poset.zero : Fig1Poset) = Fig1Poset.one :=
    Set.singleton_eq_singleton_iff.mp heq
  cases hzero_eq_one

/-- Counterexample showing that $\{\top\} \to A = A$ fails for non-antichain nonempty subsets
$A \subseteq P$ of a bounded poset satisfying the ascending chain condition. -/
theorem not_setImp_singleton_top_eq_self :
    ¬ ∀ (P : Type) [PartialOrder P] [BoundedOrder P] [WellFoundedGT P] (A : Set P),
      A.Nonempty → setImp ({⊤} : Set P) A = A := by
  intro h
  let A : Set Fig1Poset := {.a, .d}
  have hA : A.Nonempty := ⟨.a, by simp [A]⟩
  have himp : setImp ({⊤} : Set Fig1Poset) A = A := h Fig1Poset A hA
  have hnot_anti : ¬ IsAntichain (· ≤ ·) A := by
    intro hanti
    exact hanti (x := .a) (by simp [A]) (y := .d) (by simp [A]) (by decide) (by decide)
  exact hnot_anti (setImp_singleton_top_eq_self_iff_isAntichain.mp himp)

end Papers.arxiv_2308_11350
