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

public import Papers.arxiv_2308_11350.Defs

/-!
# Unsharp Negation Derived in Bounded Posets with ACC

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *"The intuitionistic-like
logic based on a poset"* (`arXiv:2308.11350v1`), defining the unsharp negation operator $a^0$ on
elements and $A^0$ on subsets of a poset with $0$ satisfying the ascending chain condition,
proving its algebraic and order-theoretic laws, and characterizing it in the
language of posets with lower cones under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.elemNeg`: unsharp negation
  $a^0 = \mathrm{Max}\{x \in P \mid L(a, x) = \{0\}\}$ of an element $a \in P$.
- `Papers.arxiv_2308_11350.setNeg`: unsharp negation
  $A^0 = \mathrm{Max}\{x \in P \mid \forall y \in A,\, L(x, y) = \{0\}\}$ of a subset
  $A \subseteq P$.
- `Papers.arxiv_2308_11350.isAntichain_setNeg`,
  `Papers.arxiv_2308_11350.elemNeg_bot`, `Papers.arxiv_2308_11350.elemNeg_top`,
  `Papers.arxiv_2308_11350.lowerCone_eq_singleton_bot_of_mem_setNeg`,
  `Papers.arxiv_2308_11350.setNeg_anti_setLE1`, `Papers.arxiv_2308_11350.elemNeg_anti_setLE1`,
  `Papers.arxiv_2308_11350.setNeg_eq_of_setEq1`, `Papers.arxiv_2308_11350.setLE1_setNeg_setNeg`,
  `Papers.arxiv_2308_11350.setNeg_setNeg_setNeg`,
  `Papers.arxiv_2308_11350.setLowerCone_setNeg_lowerCone_setEq1`: all parts of Theorem 3.1.
- `Papers.arxiv_2308_11350.liftNeg`, `Papers.arxiv_2308_11350.RawNegOperatorConditions`,
  `Papers.arxiv_2308_11350.NegOperatorConditions`,
  `Papers.arxiv_2308_11350.eq_elemNeg_iff_negOperatorConditions`: canonical subset extension of a
  unary operator and characterization of unsharp negation (Theorem 3.4).

## Source correspondence

- `main.tex` (Section 3, lines 101–113): definitions of $a^0$
  (`elemNeg`) and $A^0$ (`setNeg`), nonemptiness (`elemNeg_nonempty`, `setNeg_nonempty`), and
  agreement with the pseudocomplement $a^*$ (`elemNeg_eq_singleton_of_isPseudocomplement`).
- `main.tex` (Theorem 3.1, lines 115–150):
  - (i) `isAntichain_setNeg`, `isAntichain_elemNeg`;
  - (ii) `elemNeg_bot`, `elemNeg_top`;
  - (iii) `lowerCone_eq_singleton_bot_of_mem_setNeg`, `lowerCone_eq_singleton_bot_of_mem_elemNeg`;
  - (iv) `setNeg_anti_setLE1`, `elemNeg_anti_setLE1`;
  - (v) `setNeg_eq_of_setEq1`, `elemNeg_eq_of_setEq1`, `setNeg_eq_singleton_of_setEq1`,
    `elemNeg_eq_singleton_of_setEq1`;
  - (vi) `setLE1_setNeg_setNeg`, `setLE1_singleton_setNeg_elemNeg`, `setNeg_setNeg_setNeg`,
    `setNeg_setNeg_elemNeg`;
  - (vii) `setLowerCone_setNeg_lowerCone_setEq1`.
- `main.tex` (Theorem 3.4, lines 264–295):
  `NegOperatorConditions`, `eq_elemNeg_iff_negOperatorConditions`, `SetNegOperatorConditions`,
  `eq_elemNeg_of_setNegOperatorConditions`, and `setNegOperatorConditions_setNeg`.

## Formalization Notes

- In Theorem 3.1(iv) (`main.tex:121`), the specialization to
  elements writes "$a \le b$ implies $b^0 \le a^0$" rather than "$a \le b$ implies
  $b^0 \le_1 a^0$" (as noted on line 207 and witnessed in Example 3.3). Here `elemNeg_anti_setLE1`
  proves `a ≤ b → setLE1 (elemNeg b) (elemNeg a)`, and `NegationExamples.lean` disproves the raw
  strong-order claim.
- In Theorem 3.4 (`main.tex:264-275`), the proof of $(2) \Rightarrow
  (1)$ on line 284 writes $L(y, 1) = \Lambda(y, (L(x, y))^0)$ when $L(x, y) = 0$, implicitly using
  the boundary condition $0^0 = 1$, which is not implied by (P1)–(P3) alone (for instance, the
  constant operator $A^0 = \{0\}$ satisfies (P1)–(P3) on every bounded poset with $0 < 1$). Here
  `NegOperatorConditions` and `SetNegOperatorConditions` include $0^0 = \{1\}$, and
  `NegationExamples.lean` formalizes the counterexample on `Fig1Poset` without $0^0 = \{1\}$.
-/

public section

namespace Papers.arxiv_2308_11350

section OrderBot

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- The unsharp negation $a^0 := \mathrm{Max}\{x \in P \mid L(a, x) = \{\bot\}\}$ of an element
$a \in P$. -/
@[nolint defsWithUnderscore]
def elemNeg (a : P) : Set P :=
  maxSet {x : P | lowerCone a x = {⊥}}

lemma elemNeg_def (a : P) : elemNeg a = maxSet {x : P | lowerCone a x = {⊥}} := by rfl

lemma mem_elemNeg_iff {a x : P} :
    x ∈ elemNeg a ↔
      lowerCone a x = {⊥} ∧ ∀ ⦃z : P⦄, lowerCone a z = {⊥} → x ≤ z → x = z := by
  rw [elemNeg_def, mem_maxSet_iff]
  simp only [Set.mem_ofPred_eq]

/-- The unsharp negation $A^0 := \mathrm{Max}\{x \in P \mid \forall y \in A,\,
L(x, y) = \{\bot\}\}$ of a subset $A \subseteq P$. -/
@[nolint defsWithUnderscore]
def setNeg (A : Set P) : Set P :=
  maxSet {x : P | ∀ y ∈ A, lowerCone x y = {⊥}}

lemma setNeg_def (A : Set P) :
    setNeg A = maxSet {x : P | ∀ y ∈ A, lowerCone x y = {⊥}} := by rfl

lemma mem_setNeg_iff {A : Set P} {x : P} :
    x ∈ setNeg A ↔
      (∀ y ∈ A, lowerCone x y = {⊥}) ∧
        ∀ ⦃z : P⦄, (∀ y ∈ A, lowerCone z y = {⊥}) → x ≤ z → x = z := by
  rw [setNeg_def, mem_maxSet_iff]
  simp only [Set.mem_ofPred_eq]

/-- Subset negation on a singleton `{a}` coincides with element negation `elemNeg a`. -/
@[simp]
theorem setNeg_singleton (a : P) : setNeg ({a} : Set P) = elemNeg a := by
  have hset : {x : P | ∀ y ∈ ({a} : Set P), lowerCone x y = {⊥}} =
      {x : P | lowerCone a x = {⊥}} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    rw [lowerCone_comm]
  rw [setNeg_def, elemNeg_def, hset]

/-- Under the ascending chain condition, `elemNeg a` is nonempty for every $a \in P$. -/
theorem elemNeg_nonempty [WellFoundedGT P] (a : P) : (elemNeg a).Nonempty :=
  maxSet_nonempty ⟨⊥, lowerCone_bot_right a⟩

/-- Under the ascending chain condition, `setNeg A` is nonempty for every subset $A \subseteq P$.
-/
theorem setNeg_nonempty [WellFoundedGT P] (A : Set P) : (setNeg A).Nonempty :=
  maxSet_nonempty ⟨⊥, fun y _ ↦ lowerCone_bot_left y⟩

/-- If $c$ is the pseudocomplement of $a$, then $a^0 = \{c\}$. -/
theorem elemNeg_eq_singleton_of_isPseudocomplement {a c : P} (hc : IsPseudocomplement a c) :
    elemNeg a = {c} := by
  have hc' : IsGreatest {x : P | setLE (lowerCone a x) {⊥}} c :=
    (isRelPseudocomplement_def a ⊥ c).mp ((isPseudocomplement_def a c).mp hc)
  ext x
  rw [mem_elemNeg_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    have hxc : x ≤ c := hc'.2 (setLE_singleton_right_iff.mpr fun z hz ↦ by
      rw [hx, Set.mem_singleton_iff] at hz
      exact hz.le)
    exact hmax (lowerCone_eq_singleton_bot_of_isPseudocomplement hc) hxc
  · intro hxc_eq
    subst hxc_eq
    refine ⟨lowerCone_eq_singleton_bot_of_isPseudocomplement hc, fun z hz hcz ↦ ?_⟩
    have hzc : z ≤ x := hc'.2 (setLE_singleton_right_iff.mpr fun w hw ↦ by
      rw [hz, Set.mem_singleton_iff] at hw
      exact hw.le)
    exact le_antisymm hcz hzc

/-- Under the ascending chain condition, $L(a, x) = \{\bot\}$ if and only if $\{x\} \le_1 a^0$. -/
theorem lowerCone_eq_singleton_bot_iff_setLE1_elemNeg [WellFoundedGT P] {a x : P} :
    lowerCone a x = {⊥} ↔ setLE1 ({x} : Set P) (elemNeg a) := by
  constructor
  · intro hx
    have hx_mem : x ∈ {z : P | lowerCone a z = {⊥}} := hx
    obtain ⟨m, hm, hxm⟩ := exists_le_mem_maxSet hx_mem
    exact setLE1_singleton_left_iff.mpr ⟨m, hm, hxm⟩
  · intro h
    obtain ⟨m, hm, hxm⟩ := setLE1_singleton_left_iff.mp h
    have hbot : lowerCone a m = {⊥} := (mem_elemNeg_iff.mp hm).1
    ext z
    simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hza, hzx⟩
      have hzm : z ∈ lowerCone a m := mem_lowerCone_iff.mpr ⟨hza, hzx.trans hxm⟩
      rwa [hbot, Set.mem_singleton_iff] at hzm
    · rintro rfl
      exact ⟨bot_le, bot_le⟩

/-- For every subset $A \subseteq P$, its unsharp negation $A^0$ is an antichain. -/
theorem isAntichain_setNeg (A : Set P) : IsAntichain (· ≤ ·) (setNeg A) :=
  isAntichain_maxSet _

/-- For every element $a \in P$, its unsharp negation $a^0$ is an antichain. -/
theorem isAntichain_elemNeg (a : P) : IsAntichain (· ≤ ·) (elemNeg a) :=
  isAntichain_maxSet _

/-- For every $x \in A$ and $y \in A^0$, the lower cone $L(x, y)$ equals $\{\bot\}$. -/
theorem lowerCone_eq_singleton_bot_of_mem_setNeg {A : Set P} {x y : P}
    (hx : x ∈ A) (hy : y ∈ setNeg A) :
    lowerCone x y = {⊥} := by
  rw [lowerCone_comm]
  exact (mem_setNeg_iff.mp hy).1 x hx

/-- For every $y \in a^0$, the lower cone $L(a, y)$ equals $\{\bot\}$. -/
theorem lowerCone_eq_singleton_bot_of_mem_elemNeg {a y : P} (hy : y ∈ elemNeg a) :
    lowerCone a y = {⊥} :=
  (mem_elemNeg_iff.mp hy).1

/-- Under the ascending chain condition, $A \le_1 B$ implies $B^0 \le_1 A^0$. -/
theorem setNeg_anti_setLE1 [WellFoundedGT P] {A B : Set P} (hAB : setLE1 A B) :
    setLE1 (setNeg B) (setNeg A) := by
  refine subset_setLE1_maxSet fun x hx y hy ↦ ?_
  have hx' := (mem_setNeg_iff.mp hx).1
  obtain ⟨z, hz, hyz⟩ := (setLE1_def A B).mp hAB y hy
  ext w
  simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwx, hwy⟩
    have hwz : w ∈ lowerCone x z := mem_lowerCone_iff.mpr ⟨hwx, hwy.trans hyz⟩
    rwa [hx' z hz, Set.mem_singleton_iff] at hwz
  · rintro rfl
    exact ⟨bot_le, bot_le⟩

/-- Under the ascending chain condition, $a \le b$ implies $b^0 \le_1 a^0$. -/
theorem elemNeg_anti_setLE1 [WellFoundedGT P] {a b : P} (hab : a ≤ b) :
    setLE1 (elemNeg b) (elemNeg a) := by
  rw [← setNeg_singleton a, ← setNeg_singleton b]
  exact setNeg_anti_setLE1 (setLE1_singleton_singleton_iff.mpr hab)

/-- Mutual domination $A^0 =_1 B^0$ between subset negations implies $A^0 = B^0$. -/
theorem setNeg_eq_of_setEq1 {A B : Set P} (h : setEq1 (setNeg A) (setNeg B)) :
    setNeg A = setNeg B :=
  eq_of_isAntichain_of_setEq1 (isAntichain_setNeg A) (isAntichain_setNeg B) h

/-- Mutual domination $a^0 =_1 b^0$ between element negations implies $a^0 = b^0$. -/
theorem elemNeg_eq_of_setEq1 {a b : P} (h : setEq1 (elemNeg a) (elemNeg b)) :
    elemNeg a = elemNeg b :=
  eq_of_isAntichain_of_setEq1 (isAntichain_elemNeg a) (isAntichain_elemNeg b) h

/-- Mutual domination $A^0 =_1 \{b\}$ implies $A^0 = \{b\}$. -/
theorem setNeg_eq_singleton_of_setEq1 {A : Set P} {b : P} (h : setEq1 (setNeg A) {b}) :
    setNeg A = {b} :=
  eq_of_isAntichain_of_setEq1 (isAntichain_setNeg A) IsAntichain.singleton h

/-- Mutual domination $a^0 =_1 \{b\}$ implies $a^0 = \{b\}$. -/
theorem elemNeg_eq_singleton_of_setEq1 {a b : P} (h : setEq1 (elemNeg a) {b}) :
    elemNeg a = {b} :=
  eq_of_isAntichain_of_setEq1 (isAntichain_elemNeg a) IsAntichain.singleton h

/-- Under the ascending chain condition, every subset $A \subseteq P$ satisfies $A \le_1 A^{00}$.
-/
theorem setLE1_setNeg_setNeg [WellFoundedGT P] (A : Set P) :
    setLE1 A (setNeg (setNeg A)) :=
  subset_setLE1_maxSet fun _ hx _ hy ↦ lowerCone_eq_singleton_bot_of_mem_setNeg hx hy

/-- Under the ascending chain condition, every element $a \in P$ satisfies $\{a\} \le_1 a^{00}$. -/
theorem setLE1_singleton_setNeg_elemNeg [WellFoundedGT P] (a : P) :
    setLE1 ({a} : Set P) (setNeg (elemNeg a)) := by
  simpa using setLE1_setNeg_setNeg ({a} : Set P)

/-- Under the ascending chain condition, triple subset negation satisfies $A^{000} = A^0$. -/
theorem setNeg_setNeg_setNeg [WellFoundedGT P] (A : Set P) :
    setNeg (setNeg (setNeg A)) = setNeg A := by
  apply setNeg_eq_of_setEq1
  exact (setEq1_def _ _).mpr
    ⟨setNeg_anti_setLE1 (setLE1_setNeg_setNeg A), setLE1_setNeg_setNeg (setNeg A)⟩

/-- Under the ascending chain condition, triple element negation satisfies $a^{000} = a^0$. -/
theorem setNeg_setNeg_elemNeg [WellFoundedGT P] (a : P) :
    setNeg (setNeg (elemNeg a)) = elemNeg a := by
  simpa using setNeg_setNeg_setNeg ({a} : Set P)

/-- Under the ascending chain condition, $\Lambda(\{a\}, (L(a, b))^0) =_1 \Lambda(\{a\}, b^0)$ for
all $a, b \in P$. -/
theorem setLowerCone_setNeg_lowerCone_setEq1 [WellFoundedGT P] (a b : P) :
    setEq1 (setLowerCone ({a} : Set P) (setNeg (lowerCone a b)))
      (setLowerCone ({a} : Set P) (elemNeg b)) := by
  rw [setEq1_def]
  constructor
  · rw [setLE1_def]
    intro y hy
    obtain ⟨a', ha', x, hx, hya, hyx⟩ := mem_setLowerCone_iff.mp hy
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    have hby : lowerCone b y = {⊥} := by
      ext c
      simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hcb, hcy⟩
        have hcab : c ∈ lowerCone a' b := mem_lowerCone_iff.mpr ⟨hcy.trans hya, hcb⟩
        have hxc : lowerCone x c = {⊥} := (mem_setNeg_iff.mp hx).1 c hcab
        have hcx : c ∈ lowerCone x c := mem_lowerCone_iff.mpr ⟨hcy.trans hyx, le_rfl⟩
        rwa [hxc, Set.mem_singleton_iff] at hcx
      · rintro rfl
        exact ⟨bot_le, bot_le⟩
    obtain ⟨z, hz, hyz⟩ :=
      setLE1_singleton_left_iff.mp (lowerCone_eq_singleton_bot_iff_setLE1_elemNeg.mp hby)
    exact ⟨y, mem_setLowerCone_iff.mpr ⟨a', Set.mem_singleton a', z, hz, hya, hyz⟩, le_rfl⟩
  · have hsub : setLE1 (lowerCone a b) ({b} : Set P) := by
      rw [setLE1_def]
      intro x hx
      exact ⟨b, Set.mem_singleton b, (mem_lowerCone_iff.mp hx).2⟩
    have hneg : setLE1 (elemNeg b) (setNeg (lowerCone a b)) := by
      rw [← setNeg_singleton b]
      exact setNeg_anti_setLE1 hsub
    exact setLowerCone_mono_setLE1 (setLE1_refl {a}) hneg

end OrderBot

section SubsetLift

variable {P : Type*} [PartialOrder P]

/-- Canonical extension of a unary operator `neg : P → Set P` to subsets $A \subseteq P$, sending
$A$ to $\mathrm{Max}\{x \in P \mid \forall y \in A,\, \{x\} \le_1 \mathrm{neg}(y)\}$. -/
@[nolint defsWithUnderscore]
def liftNeg (neg : P → Set P) (A : Set P) : Set P :=
  maxSet {x : P | ∀ y ∈ A, setLE1 ({x} : Set P) (neg y)}

lemma liftNeg_def (neg : P → Set P) (A : Set P) :
    liftNeg neg A = maxSet {x : P | ∀ y ∈ A, setLE1 ({x} : Set P) (neg y)} := by rfl

/-- When `neg a` is an antichain, `liftNeg neg {a}` recovers `neg a`. -/
theorem liftNeg_singleton_of_isAntichain {neg : P → Set P} {a : P}
    (ha : IsAntichain (· ≤ ·) (neg a)) :
    liftNeg neg ({a} : Set P) = neg a := by
  have hset : {x : P | ∀ y ∈ ({a} : Set P), setLE1 ({x} : Set P) (neg y)} =
      {x : P | setLE1 ({x} : Set P) (neg a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  rw [liftNeg_def, hset, maxSet_setLE1_eq_self_of_isAntichain ha]

/-- Under the ascending chain condition, the canonical subset lift of `elemNeg` coincides with
`setNeg`. -/
theorem liftNeg_elemNeg [OrderBot P] [WellFoundedGT P] (A : Set P) :
    liftNeg (elemNeg (P := P)) A = setNeg A := by
  have hset : {x : P | ∀ y ∈ A, setLE1 ({x} : Set P) (elemNeg y)} =
      {x : P | ∀ y ∈ A, lowerCone x y = {⊥}} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun y _ ↦ ?_
    rw [← lowerCone_eq_singleton_bot_iff_setLE1_elemNeg, lowerCone_comm]
  rw [liftNeg_def, setNeg_def, hset]

end SubsetLift

section BoundedOrder

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Unsharp negation of bottom is `{⊤}`: $\bot^0 = \{\top\}$. -/
@[simp]
theorem elemNeg_bot : elemNeg (⊥ : P) = {⊤} := by
  have h : {x : P | lowerCone (⊥ : P) x = {⊥}} = Set.univ := by
    ext x
    simp
  rw [elemNeg_def, h, maxSet_univ]

/-- Unsharp negation of top is `{⊥}`: $\top^0 = \{\bot\}$. -/
@[simp]
theorem elemNeg_top : elemNeg (⊤ : P) = {⊥} := by
  have h : {x : P | lowerCone (⊤ : P) x = {⊥}} = {⊥} := by
    ext x
    simp only [Set.mem_ofPred_eq, lowerCone_top_left, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx_mem : x ∈ lowerCone x x := mem_lowerCone_self_iff.mpr le_rfl
      rwa [hx, Set.mem_singleton_iff] at hx_mem
    · rintro rfl
      exact lowerCone_bot_left ⊥
  rw [elemNeg_def, h, maxSet_singleton_bot]

/-- Conditions (P1)–(P3) on a unary operator `neg : P → Set P` (without the boundary normalization
$\bot^0 = \{\top\}$), extended to subsets via `liftNeg`. -/
structure RawNegOperatorConditions (neg : P → Set P) : Prop where
  /-- Condition (P1): `neg x` is an antichain for every $x \in P$. -/
  isAntichain_neg : ∀ x : P, IsAntichain (· ≤ ·) (neg x)
  /-- Condition (P2): $L(x, y) = \{\bot\}$ for every $x \in P$ and $y \in \mathrm{neg}(x)$. -/
  lowerCone_eq_singleton_bot : ∀ x : P, ∀ y ∈ neg x, lowerCone x y = {⊥}
  /-- Condition (P3): $\Lambda(\{x\}, (L(x, y))^0) =_1 \Lambda(\{x\}, y^0)$ for all $x, y \in P$.
  -/
  setLowerCone_setEq1 : ∀ x y : P,
    setEq1 (setLowerCone ({x} : Set P) (liftNeg neg (lowerCone x y)))
      (setLowerCone ({x} : Set P) (neg y))

/-- Conditions characterizing the unsharp negation operator `elemNeg` on a bounded poset with the
ascending chain condition: boundary normalization $\bot^0 = \{\top\}$ together with conditions
(P1)–(P3). -/
structure NegOperatorConditions (neg : P → Set P) : Prop extends RawNegOperatorConditions neg where
  /-- Boundary normalization $\bot^0 = \{\top\}$. -/
  neg_bot : neg ⊥ = {⊤}

/-- Conditions (P1)–(P3) together with $\{\bot\}^0 = \{\top\}$ formulated directly for a subset
operator `op : Set P → Set P`. -/
structure SetNegOperatorConditions (op : Set P → Set P) : Prop where
  /-- Boundary normalization $\{\bot\}^0 = \{\top\}$. -/
  map_singleton_bot : op {⊥} = {⊤}
  /-- Condition (P1): `op {x}` is an antichain for every $x \in P$. -/
  isAntichain_singleton : ∀ x : P, IsAntichain (· ≤ ·) (op {x})
  /-- Condition (P2): $L(x, y) = \{\bot\}$ for every $x \in P$ and $y \in \mathrm{op}(\{x\})$. -/
  lowerCone_eq_singleton_bot : ∀ x : P, ∀ y ∈ op {x}, lowerCone x y = {⊥}
  /-- Condition (P3): $\Lambda(\{x\}, \mathrm{op}(L(x, y))) =_1
  \Lambda(\{x\}, \mathrm{op}(\{y\}))$ for all $x, y \in P$. -/
  setLowerCone_setEq1 : ∀ x y : P,
    setEq1 (setLowerCone ({x} : Set P) (op (lowerCone x y)))
      (setLowerCone ({x} : Set P) (op {y}))

/-- Every subset operator `op : Set P → Set P` satisfying `SetNegOperatorConditions op` agrees with
`elemNeg` on all singletons `{x}` ($x \in P$). -/
theorem eq_elemNeg_of_setNegOperatorConditions {op : Set P → Set P}
    (hop : SetNegOperatorConditions op) (x : P) :
    op {x} = elemNeg x := by
  have hiff : ∀ y : P, lowerCone x y = {⊥} ↔ setLE1 ({y} : Set P) (op {x}) := by
    intro y
    constructor
    · intro hxy
      have hyx : lowerCone y x = {⊥} := by rw [lowerCone_comm]; exact hxy
      have hp3_yx := ((setEq1_def _ _).mp (hop.setLowerCone_setEq1 y x)).1
      rw [hyx, hop.map_singleton_bot] at hp3_yx
      have hy_mem : y ∈ setLowerCone ({y} : Set P) ({⊤} : Set P) := by simp
      obtain ⟨z, hz, hyz⟩ := (setLE1_def _ _).mp hp3_yx y hy_mem
      obtain ⟨_, _, u, hu, _, hzu⟩ := mem_setLowerCone_iff.mp hz
      exact setLE1_singleton_left_iff.mpr ⟨u, hu, hyz.trans hzu⟩
    · intro hy
      obtain ⟨u, hu, hyu⟩ := setLE1_singleton_left_iff.mp hy
      have hxu : lowerCone x u = {⊥} := hop.lowerCone_eq_singleton_bot x u hu
      ext z
      simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzx, hzy⟩
        have hzu : z ∈ lowerCone x u := mem_lowerCone_iff.mpr ⟨hzx, hzy.trans hyu⟩
        rwa [hxu, Set.mem_singleton_iff] at hzu
      · rintro rfl
        exact ⟨bot_le, bot_le⟩
  have hset_eq : {y : P | lowerCone x y = {⊥}} = {y : P | setLE1 ({y} : Set P) (op {x})} := by
    ext y
    exact hiff y
  rw [elemNeg_def, hset_eq, maxSet_setLE1_eq_self_of_isAntichain (hop.isAntichain_singleton x)]

/-- Under the ascending chain condition, the subset negation operator `setNeg` satisfies
`SetNegOperatorConditions`. -/
theorem setNegOperatorConditions_setNeg [WellFoundedGT P] :
    SetNegOperatorConditions (setNeg (P := P)) where
  map_singleton_bot := by rw [setNeg_singleton, elemNeg_bot]
  isAntichain_singleton x := by rw [setNeg_singleton]; exact isAntichain_elemNeg x
  lowerCone_eq_singleton_bot x y hy := by
    rw [setNeg_singleton] at hy
    exact lowerCone_eq_singleton_bot_of_mem_elemNeg hy
  setLowerCone_setEq1 x y := by
    rw [setNeg_singleton]
    exact setLowerCone_setNeg_lowerCone_setEq1 x y

/-- On a bounded poset satisfying the ascending chain condition, a unary operator `neg : P → Set P`
coincides with the unsharp negation `elemNeg` if and only if it satisfies
`NegOperatorConditions neg`. -/
theorem eq_elemNeg_iff_negOperatorConditions [WellFoundedGT P] (neg : P → Set P) :
    (∀ x : P, neg x = elemNeg x) ↔ NegOperatorConditions neg := by
  constructor
  · intro h
    have hfun : neg = elemNeg := funext h
    subst hfun
    refine ⟨⟨isAntichain_elemNeg, fun x y hy ↦ lowerCone_eq_singleton_bot_of_mem_elemNeg hy,
      fun x y ↦ ?_⟩, elemNeg_bot⟩
    rw [liftNeg_elemNeg]
    exact setLowerCone_setNeg_lowerCone_setEq1 x y
  · intro hcond x
    have hop : SetNegOperatorConditions (liftNeg neg) := {
      map_singleton_bot := by
        rw [liftNeg_singleton_of_isAntichain (hcond.isAntichain_neg ⊥), hcond.neg_bot]
      isAntichain_singleton a := by
        rw [liftNeg_singleton_of_isAntichain (hcond.isAntichain_neg a)]
        exact hcond.isAntichain_neg a
      lowerCone_eq_singleton_bot a y hy := by
        rw [liftNeg_singleton_of_isAntichain (hcond.isAntichain_neg a)] at hy
        exact hcond.lowerCone_eq_singleton_bot a y hy
      setLowerCone_setEq1 a b := by
        rw [liftNeg_singleton_of_isAntichain (hcond.isAntichain_neg b)]
        exact hcond.setLowerCone_setEq1 a b
    }
    have hlift := eq_elemNeg_of_setNegOperatorConditions hop x
    rwa [liftNeg_singleton_of_isAntichain (hcond.isAntichain_neg x)] at hlift

end BoundedOrder

end Papers.arxiv_2308_11350
