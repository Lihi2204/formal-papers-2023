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

public import Papers.arxiv_2308_11350.Negation

/-!
# Unsharp Implication and Conjunction in Bounded Posets with ACC

This module formalizes Section 4 of Ivan Chajda and Helmut Länger, *"The intuitionistic-like
logic based on a poset"* (`arXiv:2308.11350v1`), defining the unsharp implication operator $\to$
and unsharp conjunction operator $\odot$ on elements and subsets of a bounded poset satisfying the
ascending chain condition, proving their adjointness, Modus Ponens, algebraic laws, and
characterizing $\to$ via conditions (R1)–(R3) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.elemImp`, `Papers.arxiv_2308_11350.setImp`: unsharp implication
  $a \to b = \mathrm{Max}\{x \in P \mid L(a, x) \le \{b\}\}$ and
  $A \to B = \mathrm{Max}\{y \in P \mid \forall x \in A,\, L(x, y) \le_1 B\}$.
- `Papers.arxiv_2308_11350.elemConj`, `Papers.arxiv_2308_11350.setConj`: unsharp conjunction
  $a \odot b = \mathrm{Max}\, L(a, b)$ and $A \odot B = \mathrm{Max}\, \Lambda(A, B)$.
- `Papers.arxiv_2308_11350.modus_ponens`: unsharp Modus Ponens
  $(x \to y) \odot \{x\} \le_1 \{y\}$.
- `Papers.arxiv_2308_11350.isAntichain_elemImp`,
  `Papers.arxiv_2308_11350.setLE1_singleton_elemImp`,
  `Papers.arxiv_2308_11350.setLE1_singleton_setImp_elemImp`,
  `Papers.arxiv_2308_11350.elemImp_mono_right_setLE1`,
  `Papers.arxiv_2308_11350.elemImp_anti_left_setLE1`,
  `Papers.arxiv_2308_11350.setLowerCone_singleton_elemImp`,
  `Papers.arxiv_2308_11350.setLowerCone_elemImp_singleton_setEq1`,
  `Papers.arxiv_2308_11350.setImp_singleton_top_eq_maxSet`,
  `Papers.arxiv_2308_11350.setImp_singleton_top_eq_self_iff_isAntichain`,
  `Papers.arxiv_2308_11350.elemImp_top_left`,
  `Papers.arxiv_2308_11350.setImp_eq_singleton_top_iff`,
  `Papers.arxiv_2308_11350.elemImp_eq_singleton_top_iff`,
  `Papers.arxiv_2308_11350.setLE_setConj_singleton_iff_setLE1_elemImp`,
  `Papers.arxiv_2308_11350.setConj_singleton_elemImp`: all ten parts of Theorem 4.1.
- `Papers.arxiv_2308_11350.ImpOperatorConditions`,
  `Papers.arxiv_2308_11350.eq_elemImp_iff_impOperatorConditions`,
  `Papers.arxiv_2308_11350.setLE_elemConj_iff_of_r2_r3`: characterization of unsharp implication
  via conditions (R1)–(R3) and derivation of adjointness (AD) from (R2) and (R3).

## Source correspondence

- `main.tex` (Section 4, lines 299–338): agreement with relative
  pseudocomplements (`elemImp_eq_singleton_of_isRelPseudocomplement`), definitions (I) and (C)
  (`elemImp`, `setImp`, `elemConj`, `setConj`), lattice specialization
  (`elemConj_eq_singleton_inf`), $a \to 0 = a^0$ (`elemImp_bot_eq_elemNeg`), adjointness (AD)
  (`setLE_elemConj_singleton_iff_setLE1_elemImp`, `setLE_setConj_singleton_iff_setLE1_elemImp`),
  commutativity and top-unit laws (`elemConj_comm`, `setConj_comm`, `elemConj_top_right`,
  `elemConj_top_left`), and Modus Ponens (`modus_ponens`).
- `main.tex` (Theorem 4.1, lines 342–376):
  - (i) `isAntichain_elemImp`, `isAntichain_setImp`;
  - (ii) `setLE1_singleton_elemImp`;
  - (iii) `setLE1_singleton_setImp_elemImp`;
  - (iv) `elemImp_mono_right_setLE1`, `elemImp_anti_left_setLE1`;
  - (v) `setLowerCone_singleton_elemImp`;
  - (vi) `setLowerCone_elemImp_singleton_setEq1`;
  - (vii) `setImp_singleton_top_eq_maxSet`, `setImp_singleton_top_eq_self_iff_isAntichain`,
    `setImp_singleton_top_of_isAntichain`, `elemImp_top_left`;
  - (viii) `setImp_eq_singleton_top_iff`, `elemImp_eq_singleton_top_iff`;
  - (ix) `setLE_setConj_singleton_iff_setLE1_elemImp`,
    `setLE_elemConj_singleton_iff_setLE1_elemImp`;
  - (x) `setConj_singleton_elemImp`.
- `main.tex` (Theorem 4.3 & note, lines 459–488):
  `ImpOperatorConditions`, `eq_elemImp_iff_impOperatorConditions`,
  `setLE_elemConj_iff_of_r2_r3`, and `setLE_elemConj_iff_of_impOperatorConditions`.

## Formalization Notes

- In Theorem 4.1(vii) (`main.tex:351`), the text writes
  "$1 \to A = A$, especially $1 \to a = a$" for an arbitrary nonempty subset $A \subseteq P$. By
  Definition (I), $\{1\} \to A = \mathrm{Max}\, A$, which equals $A$ if and only if $A$ is an
  antichain (`setImp_singleton_top_eq_self_iff_isAntichain`). Here `setImp_singleton_top_eq_maxSet`
  proves `setImp {⊤} A = maxSet A`, `setImp_singleton_top_of_isAntichain` proves
  `IsAntichain (· ≤ ·) A → setImp {⊤} A = A`, and `elemImp_top_left` proves `elemImp ⊤ a = {a}`;
  `NegationExamples.lean` exhibits a counterexample on `Fig1Poset` for non-antichain $A$.
-/

public section

namespace Papers.arxiv_2308_11350

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Unsharp implication $a \to b := \mathrm{Max}\{x \in P \mid L(a, x) \le \{b\}\}$ on elements of
$P$. -/
@[nolint defsWithUnderscore]
def elemImp (a b : P) : Set P :=
  maxSet {x : P | setLE (lowerCone a x) {b}}

lemma elemImp_def (a b : P) :
    elemImp a b = maxSet {x : P | setLE (lowerCone a x) {b}} := by rfl

lemma mem_elemImp_iff {a b x : P} :
    x ∈ elemImp a b ↔
      setLE (lowerCone a x) {b} ∧ ∀ ⦃z : P⦄, setLE (lowerCone a z) {b} → x ≤ z → x = z := by
  rw [elemImp_def, mem_maxSet_iff]
  simp only [Set.mem_ofPred_eq]

/-- If $c$ is the relative pseudocomplement of $a$ with respect to $b$, then $a \to b = \{c\}$. -/
theorem elemImp_eq_singleton_of_isRelPseudocomplement {a b c : P}
    (hc : IsRelPseudocomplement a b c) :
    elemImp a b = {c} := by
  have hc' : IsGreatest {x : P | setLE (lowerCone a x) {b}} c :=
    (isRelPseudocomplement_def a b c).mp hc
  ext x
  rw [mem_elemImp_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    exact hmax hc'.1 (hc'.2 hx)
  · rintro rfl
    exact ⟨hc'.1, fun z hz hxz ↦ le_antisymm hxz (hc'.2 hz)⟩

/-- Unsharp implication
$A \to B := \mathrm{Max}\{y \in P \mid \forall x \in A,\, L(x, y) \le_1 B\}$ on subsets of $P$. -/
@[nolint defsWithUnderscore]
def setImp (A B : Set P) : Set P :=
  maxSet {y : P | ∀ x ∈ A, setLE1 (lowerCone x y) B}

lemma setImp_def (A B : Set P) :
    setImp A B = maxSet {y : P | ∀ x ∈ A, setLE1 (lowerCone x y) B} := by rfl

lemma mem_setImp_iff {A B : Set P} {y : P} :
    y ∈ setImp A B ↔
      (∀ x ∈ A, setLE1 (lowerCone x y) B) ∧
        ∀ ⦃z : P⦄, (∀ x ∈ A, setLE1 (lowerCone x z) B) → y ≤ z → y = z := by
  rw [setImp_def, mem_maxSet_iff]
  simp only [Set.mem_ofPred_eq]

/-- Subset implication on singletons `{a}` and `{b}` agrees with `elemImp a b`. -/
@[simp]
theorem setImp_singleton_singleton (a b : P) :
    setImp ({a} : Set P) ({b} : Set P) = elemImp a b := by
  have h : {y : P | ∀ x ∈ ({a} : Set P), setLE1 (lowerCone x y) {b}} =
      {y : P | setLE (lowerCone a y) {b}} := by
    ext y
    simp
  rw [setImp_def, elemImp_def, h]

/-- Unsharp conjunction $a \odot b := \mathrm{Max}\, L(a, b)$ on elements of $P$. -/
@[nolint defsWithUnderscore]
def elemConj (a b : P) : Set P :=
  maxSet (lowerCone a b)

lemma elemConj_def (a b : P) : elemConj a b = maxSet (lowerCone a b) := by rfl

lemma mem_elemConj_iff {a b x : P} :
    x ∈ elemConj a b ↔
      (x ≤ a ∧ x ≤ b) ∧ ∀ ⦃z : P⦄, z ≤ a ∧ z ≤ b → x ≤ z → x = z := by
  rw [elemConj_def, mem_maxSet_iff]
  simp only [mem_lowerCone_iff]

/-- Unsharp conjunction $A \odot B := \mathrm{Max}\, \Lambda(A, B)$ on subsets of $P$. -/
@[nolint defsWithUnderscore]
def setConj (A B : Set P) : Set P :=
  maxSet (setLowerCone A B)

lemma setConj_def (A B : Set P) : setConj A B = maxSet (setLowerCone A B) := by rfl

/-- Subset conjunction on singletons `{a}` and `{b}` agrees with `elemConj a b`. -/
@[simp]
theorem setConj_singleton_singleton (a b : P) :
    setConj ({a} : Set P) ({b} : Set P) = elemConj a b := by
  rw [setConj_def, elemConj_def, setLowerCone_singleton_singleton]

/-- Commutativity of element conjunction: $a \odot b = b \odot a$. -/
theorem elemConj_comm (a b : P) : elemConj a b = elemConj b a := by
  rw [elemConj_def, elemConj_def, lowerCone_comm]

/-- Commutativity of subset conjunction: $A \odot B = B \odot A$. -/
theorem setConj_comm (A B : Set P) : setConj A B = setConj B A := by
  rw [setConj_def, setConj_def, setLowerCone_comm]

/-- Unsharp conjunction with `⊤` on the right is `{x}`. -/
@[simp]
theorem elemConj_top_right [OrderTop P] (x : P) : elemConj x (⊤ : P) = {x} := by
  ext z
  rw [elemConj_def, lowerCone_top_right, mem_maxSet_iff, Set.mem_singleton_iff]
  simp only [mem_lowerCone_self_iff]
  exact ⟨fun ⟨hzx, hmax⟩ ↦ hmax le_rfl hzx,
    fun h ↦ h ▸ ⟨le_rfl, fun y hyx hxy ↦ le_antisymm hxy hyx⟩⟩

/-- Unsharp conjunction with `⊤` on the left is `{x}`. -/
@[simp]
theorem elemConj_top_left [OrderTop P] (x : P) : elemConj (⊤ : P) x = {x} := by
  rw [elemConj_comm, elemConj_top_right]

/-- For all $a, b \in P$, the unsharp implication $a \to b$ is an antichain. -/
theorem isAntichain_elemImp (a b : P) : IsAntichain (· ≤ ·) (elemImp a b) :=
  isAntichain_maxSet _

/-- For all subsets $A, B \subseteq P$, the unsharp implication $A \to B$ is an antichain. -/
theorem isAntichain_setImp (A B : Set P) : IsAntichain (· ≤ ·) (setImp A B) :=
  isAntichain_maxSet _

/-- Under the ascending chain condition, $\{b\} \le_1 a \to b$ for all $a, b \in P$. -/
theorem setLE1_singleton_elemImp [WellFoundedGT P] (a b : P) :
    setLE1 ({b} : Set P) (elemImp a b) := by
  have hb : b ∈ {x : P | setLE (lowerCone a x) {b}} :=
    setLE_singleton_right_iff.mpr fun _ hx ↦ (mem_lowerCone_iff.mp hx).2
  obtain ⟨m, hm, hbm⟩ := exists_le_mem_maxSet hb
  exact setLE1_singleton_left_iff.mpr ⟨m, hm, hbm⟩

/-- Under the ascending chain condition, $\{a\} \le_1 (a \to b) \to \{b\}$ for all $a, b \in P$. -/
theorem setLE1_singleton_setImp_elemImp [WellFoundedGT P] (a b : P) :
    setLE1 ({a} : Set P) (setImp (elemImp a b) {b}) := by
  have ha : a ∈ {y : P | ∀ x ∈ elemImp a b, setLE1 (lowerCone x y) {b}} := by
    intro x hx
    rw [setLE1_singleton_right_iff, lowerCone_comm]
    exact (mem_elemImp_iff.mp hx).1
  obtain ⟨m, hm, ham⟩ := exists_le_mem_maxSet ha
  exact setLE1_singleton_left_iff.mpr ⟨m, hm, ham⟩

/-- Monotonicity of unsharp implication in the second argument: $a \le b$ implies
$c \to a \le_1 c \to b$. -/
theorem elemImp_mono_right_setLE1 [WellFoundedGT P] {a b : P} (hab : a ≤ b) (c : P) :
    setLE1 (elemImp c a) (elemImp c b) := by
  refine subset_setLE1_maxSet fun x hx ↦ ?_
  have hx' := setLE_singleton_right_iff.mp (mem_elemImp_iff.mp hx).1
  rw [Set.mem_ofPred_eq, setLE_singleton_right_iff]
  exact fun z hz ↦ (hx' z hz).trans hab

/-- Antitonicity of unsharp implication in the first argument: $a \le b$ implies
$b \to c \le_1 a \to c$. -/
theorem elemImp_anti_left_setLE1 [WellFoundedGT P] {a b : P} (hab : a ≤ b) (c : P) :
    setLE1 (elemImp b c) (elemImp a c) := by
  refine subset_setLE1_maxSet fun x hx ↦ ?_
  have hx' := setLE_singleton_right_iff.mp (mem_elemImp_iff.mp hx).1
  rw [Set.mem_ofPred_eq, setLE_singleton_right_iff]
  exact fun z hz ↦ hx' z (mem_lowerCone_iff.mpr
    ⟨(mem_lowerCone_iff.mp hz).1.trans hab, (mem_lowerCone_iff.mp hz).2⟩)

/-- Under the ascending chain condition, $\Lambda(\{a\}, a \to b) = L(a, b)$ for all $a, b \in P$.
-/
theorem setLowerCone_singleton_elemImp [WellFoundedGT P] (a b : P) :
    setLowerCone ({a} : Set P) (elemImp a b) = lowerCone a b := by
  ext c
  simp only [setLowerCone_singleton_left, Set.mem_iUnion, mem_lowerCone_iff, exists_prop]
  constructor
  · rintro ⟨d, hd, hca, hcd⟩
    refine ⟨hca, ?_⟩
    exact setLE_singleton_right_iff.mp (mem_elemImp_iff.mp hd).1 c
      (mem_lowerCone_iff.mpr ⟨hca, hcd⟩)
  · rintro ⟨hca, hcb⟩
    obtain ⟨d, hd, hbd⟩ := setLE1_singleton_left_iff.mp (setLE1_singleton_elemImp a b)
    exact ⟨d, hd, hca, hcb.trans hbd⟩

/-- Under the ascending chain condition, $\Lambda(a \to b, \{b\}) =_1 \{b\}$ for all $a, b \in P$.
-/
theorem setLowerCone_elemImp_singleton_setEq1 [WellFoundedGT P] (a b : P) :
    setEq1 (setLowerCone (elemImp a b) ({b} : Set P)) {b} := by
  rw [setEq1_def]
  constructor
  · rw [setLE1_def]
    intro z hz
    obtain ⟨_, _, b', hb', _, hzb⟩ := mem_setLowerCone_iff.mp hz
    obtain rfl := Set.mem_singleton_iff.mp hb'
    exact ⟨b', Set.mem_singleton b', hzb⟩
  · rw [setLE1_singleton_left_iff]
    obtain ⟨c, hc, hbc⟩ := setLE1_singleton_left_iff.mp (setLE1_singleton_elemImp a b)
    exact ⟨b, mem_setLowerCone_iff.mpr ⟨c, hc, b, Set.mem_singleton b, hbc, le_rfl⟩, le_rfl⟩

/-- Subset adjointness between $\odot$ and $\to$: $A \odot \{b\} \le \{c\}$ if and only if
$A \le_1 b \to c$. -/
theorem setLE_setConj_singleton_iff_setLE1_elemImp [WellFoundedGT P] (A : Set P) (b c : P) :
    setLE (setConj A {b}) {c} ↔ setLE1 A (elemImp b c) := by
  constructor
  · intro h
    rw [setLE1_def]
    intro x hx
    have hbx : x ∈ {w : P | setLE (lowerCone b w) {c}} := by
      rw [Set.mem_ofPred_eq, setLE_singleton_right_iff]
      intro z hz
      have hz' := mem_lowerCone_iff.mp hz
      have hz_mem : z ∈ setLowerCone A {b} :=
        mem_setLowerCone_iff.mpr ⟨x, hx, b, Set.mem_singleton b, hz'.2, hz'.1⟩
      obtain ⟨m, hm, hzm⟩ := exists_le_mem_maxSet hz_mem
      exact hzm.trans (setLE_singleton_right_iff.mp h m hm)
    obtain ⟨m, hm, hxm⟩ := exists_le_mem_maxSet hbx
    exact ⟨m, hm, hxm⟩
  · intro h
    rw [setLE_singleton_right_iff]
    intro m hm
    rw [setConj_def] at hm
    obtain ⟨x, hx, b', hb', hmx, hmb⟩ := mem_setLowerCone_iff.mp (maxSet_subset _ hm)
    obtain rfl := Set.mem_singleton_iff.mp hb'
    obtain ⟨y, hy, hxy⟩ := (setLE1_def _ _).mp h x hx
    exact setLE_singleton_right_iff.mp (mem_elemImp_iff.mp hy).1 m
      (mem_lowerCone_iff.mpr ⟨hmb, hmx.trans hxy⟩)

/-- Element adjointness between $\odot$ and $\to$: $x \odot y \le \{z\}$ if and only if
$\{x\} \le_1 y \to z$. -/
theorem setLE_elemConj_singleton_iff_setLE1_elemImp [WellFoundedGT P] (x y z : P) :
    setLE (elemConj x y) {z} ↔ setLE1 ({x} : Set P) (elemImp y z) := by
  simpa using setLE_setConj_singleton_iff_setLE1_elemImp ({x} : Set P) y z

/-- Unsharp Modus Ponens: $(x \to y) \odot \{x\} \le_1 \{y\}$ for all $x, y \in P$. -/
theorem modus_ponens [WellFoundedGT P] (x y : P) :
    setLE1 (setConj (elemImp x y) {x}) {y} := by
  rw [setLE1_singleton_right_iff, setLE_setConj_singleton_iff_setLE1_elemImp]
  exact setLE1_refl (elemImp x y)

/-- Under the ascending chain condition, $\{a\} \odot (a \to b) = a \odot b$ for all $a, b \in P$.
-/
theorem setConj_singleton_elemImp [WellFoundedGT P] (a b : P) :
    setConj ({a} : Set P) (elemImp a b) = elemConj a b := by
  rw [setConj_def, setLowerCone_singleton_elemImp, elemConj_def]

/-- Conditions (R1)–(R3) characterizing the unsharp implication operator on a poset satisfying the
ascending chain condition. -/
structure ImpOperatorConditions (imp : P → P → Set P) : Prop where
  /-- Condition (R1): `imp x y` is an antichain for all $x, y \in P$. -/
  isAntichain_imp : ∀ x y : P, IsAntichain (· ≤ ·) (imp x y)
  /-- Condition (R2): $L(x, z) \le \{y\}$ implies $\{z\} \le_1 \mathrm{imp}(x, y)$ for all
  $x, y, z \in P$. -/
  setLE1_of_lowerCone_le : ∀ x y z : P,
    setLE (lowerCone x z) {y} → setLE1 ({z} : Set P) (imp x y)
  /-- Condition (R3): $\Lambda(\{x\}, \mathrm{imp}(x, y)) = L(x, y)$ for all $x, y \in P$. -/
  setLowerCone_imp : ∀ x y : P,
    setLowerCone ({x} : Set P) (imp x y) = lowerCone x y

/-- On a poset satisfying the ascending chain condition, a binary operator `imp : P → P → Set P`
coincides with the unsharp implication `elemImp` if and only if it satisfies conditions (R1), (R2),
and (R3). -/
theorem eq_elemImp_iff_impOperatorConditions [WellFoundedGT P] (imp : P → P → Set P) :
    (∀ x y : P, imp x y = elemImp x y) ↔ ImpOperatorConditions imp := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun x y z hle ↦ ?_, fun x y ↦ ?_⟩
    · rw [h x y]
      exact isAntichain_elemImp x y
    · rw [h x y]
      have hle_mem : z ∈ {w : P | setLE (lowerCone x w) {y}} := hle
      obtain ⟨m, hm, hzm⟩ := exists_le_mem_maxSet hle_mem
      exact setLE1_singleton_left_iff.mpr ⟨m, hm, hzm⟩
    · rw [h x y]
      exact setLowerCone_singleton_elemImp x y
  · rintro ⟨hr1, hr2, hr3⟩ x y
    have hiff : ∀ z : P, setLE (lowerCone x z) {y} ↔ setLE1 ({z} : Set P) (imp x y) := by
      intro z
      refine ⟨hr2 x y z, fun hz ↦ ?_⟩
      obtain ⟨u, hu, hzu⟩ := setLE1_singleton_left_iff.mp hz
      rw [setLE_singleton_right_iff]
      intro w hw
      have hw' := mem_lowerCone_iff.mp hw
      have hw_mem : w ∈ setLowerCone ({x} : Set P) (imp x y) :=
        mem_setLowerCone_iff.mpr ⟨x, Set.mem_singleton x, u, hu, hw'.1, hw'.2.trans hzu⟩
      rw [hr3 x y, mem_lowerCone_iff] at hw_mem
      exact hw_mem.2
    have hset_eq :
        {z : P | setLE (lowerCone x z) {y}} = {z : P | setLE1 ({z} : Set P) (imp x y)} := by
      ext z
      exact hiff z
    rw [elemImp_def, hset_eq, maxSet_setLE1_eq_self_of_isAntichain (hr1 x y)]

/-- Conditions (R2) and (R3) alone imply adjointness $x \odot y \le \{z\} \iff
\{x\} \le_1 \mathrm{imp}(y, z)$ on any poset satisfying the ascending chain condition. -/
theorem setLE_elemConj_iff_of_r2_r3 [WellFoundedGT P] {imp : P → P → Set P}
    (hr2 : ∀ u v w : P, setLE (lowerCone u w) {v} → setLE1 ({w} : Set P) (imp u v))
    (hr3 : ∀ u v : P, setLowerCone ({u} : Set P) (imp u v) = lowerCone u v)
    (x y z : P) :
    setLE (elemConj x y) {z} ↔ setLE1 ({x} : Set P) (imp y z) := by
  constructor
  · intro h
    apply hr2 y z x
    rw [setLE_singleton_right_iff]
    intro w hw
    rw [lowerCone_comm] at hw
    obtain ⟨m, hm, hwm⟩ := exists_le_mem_maxSet hw
    rw [← elemConj_def] at hm
    exact hwm.trans (setLE_singleton_right_iff.mp h m hm)
  · intro hx
    obtain ⟨u, hu, hxu⟩ := setLE1_singleton_left_iff.mp hx
    rw [setLE_singleton_right_iff]
    intro m hm
    rw [elemConj_def] at hm
    have hm_cone := mem_lowerCone_iff.mp (maxSet_subset _ hm)
    have hm_mem : m ∈ setLowerCone ({y} : Set P) (imp y z) :=
      mem_setLowerCone_iff.mpr ⟨y, Set.mem_singleton y, u, hu, hm_cone.2, hm_cone.1.trans hxu⟩
    rw [hr3 y z, mem_lowerCone_iff] at hm_mem
    exact hm_mem.2

/-- Adjointness for any binary operator satisfying `ImpOperatorConditions`. -/
theorem setLE_elemConj_iff_of_impOperatorConditions [WellFoundedGT P] {imp : P → P → Set P}
    (hcond : ImpOperatorConditions imp) (x y z : P) :
    setLE (elemConj x y) {z} ↔ setLE1 ({x} : Set P) (imp y z) :=
  setLE_elemConj_iff_of_r2_r3 hcond.setLE1_of_lowerCone_le hcond.setLowerCone_imp x y z

end PartialOrder

section SemilatticeInf

/-- In a meet-semilattice, unsharp conjunction agrees with the meet: $a \odot b = \{a \sqcap b\}$.
-/
theorem elemConj_eq_singleton_inf {L : Type*} [SemilatticeInf L] (a b : L) :
    elemConj a b = {a ⊓ b} := by
  ext x
  rw [mem_elemConj_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hxa, hxb⟩, hmax⟩
    exact hmax ⟨inf_le_left, inf_le_right⟩ (le_inf hxa hxb)
  · rintro rfl
    exact ⟨⟨inf_le_left, inf_le_right⟩, fun y ⟨hya, hyb⟩ hle ↦ le_antisymm hle (le_inf hya hyb)⟩

end SemilatticeInf

section OrderBot

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Unsharp implication into `⊥` coincides with unsharp negation: $a \to \bot = a^0$. -/
@[simp]
theorem elemImp_bot_eq_elemNeg (a : P) : elemImp a (⊥ : P) = elemNeg a := by
  have h : {x : P | setLE (lowerCone a x) {⊥}} = {x : P | lowerCone a x = {⊥}} := by
    ext x
    simp only [Set.mem_ofPred_eq, setLE_singleton_right_iff, mem_lowerCone_iff, le_bot_iff]
    constructor
    · intro hx
      ext z
      simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ hx z hz, fun hz ↦ hz ▸ ⟨bot_le, bot_le⟩⟩
    · intro hx z hz
      have hz' : z ∈ lowerCone a x := mem_lowerCone_iff.mpr hz
      rwa [hx, Set.mem_singleton_iff] at hz'
  rw [elemImp_def, elemNeg_def, h]

/-- Under the ascending chain condition, `elemImp a b` is nonempty for all $a, b \in P$. -/
theorem elemImp_nonempty [WellFoundedGT P] (a b : P) : (elemImp a b).Nonempty := by
  refine maxSet_nonempty ⟨⊥, ?_⟩
  rw [Set.mem_ofPred_eq, lowerCone_bot_right, setLE_singleton_singleton_iff]
  exact bot_le

/-- Under the ascending chain condition, `setImp A B` is nonempty whenever `B` is nonempty. -/
theorem setImp_nonempty [WellFoundedGT P] (A : Set P) {B : Set P} (hB : B.Nonempty) :
    (setImp A B).Nonempty := by
  obtain ⟨b₀, hb₀⟩ := hB
  refine maxSet_nonempty ⟨⊥, fun x _ ↦ ?_⟩
  rw [lowerCone_bot_right, setLE1_singleton_left_iff]
  exact ⟨b₀, hb₀, bot_le⟩

/-- Under the ascending chain condition, `elemConj a b` is nonempty for all $a, b \in P$. -/
theorem elemConj_nonempty [WellFoundedGT P] (a b : P) : (elemConj a b).Nonempty :=
  maxSet_nonempty ⟨⊥, bot_mem_lowerCone a b⟩

/-- Under the ascending chain condition, `setConj A B` is nonempty whenever `A` and `B` are
nonempty. -/
theorem setConj_nonempty [WellFoundedGT P] {A B : Set P} (hA : A.Nonempty) (hB : B.Nonempty) :
    (setConj A B).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  exact maxSet_nonempty ⟨⊥, mem_setLowerCone_iff.mpr ⟨a₀, ha₀, b₀, hb₀, bot_le, bot_le⟩⟩

end OrderBot

section BoundedOrder

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- For every subset $A \subseteq P$, unsharp implication from $\{\top\}$ computes maximal
elements: $\{\top\} \to A = \mathrm{Max}\, A$. -/
theorem setImp_singleton_top_eq_maxSet (A : Set P) :
    setImp ({⊤} : Set P) A = maxSet A := by
  have h : {y : P | ∀ x ∈ ({⊤} : Set P), setLE1 (lowerCone x y) A} =
      {y : P | ∃ w ∈ A, y ≤ w} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, lowerCone_top_left, setLE1_def,
      mem_lowerCone_self_iff]
    exact ⟨fun hy ↦ hy y le_rfl, fun ⟨w, hw, hyw⟩ z hzy ↦ ⟨w, hw, hzy.trans hyw⟩⟩
  rw [setImp_def, h]
  ext z
  simp only [mem_maxSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w, hw, hzw⟩, hmax⟩
    have hw_in : ∃ u ∈ A, w ≤ u := ⟨w, hw, le_rfl⟩
    have hzw_eq : z = w := hmax hw_in hzw
    subst hzw_eq
    exact ⟨hw, fun y hy hzy ↦ hmax ⟨y, hy, le_rfl⟩ hzy⟩
  · rintro ⟨hz, hmax⟩
    refine ⟨⟨z, hz, le_rfl⟩, fun y ⟨w, hw, hyw⟩ hzy ↦ ?_⟩
    exact le_antisymm hzy (hyw.trans (hmax hw (hzy.trans hyw)).ge)

/-- A subset $A \subseteq P$ satisfies $\{\top\} \to A = A$ if and only if $A$ is an antichain. -/
theorem setImp_singleton_top_eq_self_iff_isAntichain {A : Set P} :
    setImp ({⊤} : Set P) A = A ↔ IsAntichain (· ≤ ·) A := by
  rw [setImp_singleton_top_eq_maxSet, maxSet_eq_self_iff_isAntichain]

/-- Whenever $A \subseteq P$ is an antichain, $\{\top\} \to A = A$. -/
theorem setImp_singleton_top_of_isAntichain {A : Set P} (hA : IsAntichain (· ≤ ·) A) :
    setImp ({⊤} : Set P) A = A :=
  setImp_singleton_top_eq_self_iff_isAntichain.mpr hA

/-- Unsharp implication from `⊤` into an element $a \in P$ equals `{a}`: $\top \to a = \{a\}$. -/
@[simp]
theorem elemImp_top_left (a : P) : elemImp (⊤ : P) a = {a} := by
  rw [← setImp_singleton_singleton, setImp_singleton_top_eq_maxSet, maxSet_singleton]

/-- Subset implication $A \to B$ equals $\{\top\}$ if and only if $A \le_1 B$. -/
theorem setImp_eq_singleton_top_iff (A B : Set P) :
    setImp A B = {⊤} ↔ setLE1 A B := by
  constructor
  · intro h
    have htop : (⊤ : P) ∈ setImp A B := by rw [h]; exact Set.mem_singleton ⊤
    have hcond := (mem_setImp_iff.mp htop).1
    rw [setLE1_def]
    intro x hx
    obtain ⟨b, hb, hxb⟩ := (setLE1_def _ _).mp (hcond x hx) x
      (mem_lowerCone_iff.mpr ⟨le_rfl, le_top⟩)
    exact ⟨b, hb, hxb⟩
  · intro hAB
    rw [setImp_def]
    apply maxSet_eq_singleton_top_of_mem
    intro x hx
    rw [setLE1_def]
    intro z hz
    obtain ⟨b, hb, hxb⟩ := (setLE1_def _ _).mp hAB x hx
    exact ⟨b, hb, (mem_lowerCone_iff.mp hz).1.trans hxb⟩

/-- Element implication $a \to b$ equals $\{\top\}$ if and only if $a \le b$. -/
theorem elemImp_eq_singleton_top_iff (a b : P) :
    elemImp a b = {⊤} ↔ a ≤ b := by
  rw [← setImp_singleton_singleton, setImp_eq_singleton_top_iff, setLE1_singleton_singleton_iff]

end BoundedOrder

end Papers.arxiv_2308_11350
