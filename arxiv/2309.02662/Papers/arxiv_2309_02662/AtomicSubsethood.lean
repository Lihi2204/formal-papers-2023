module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liquan Zhao, Yiyu Yao, "Subsethood Measures
   of Spatial Granules", arXiv:2309.02662 (v1), https://arxiv.org/abs/2309.02662. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_02662.SpatialGranules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subsethood Measures of Two Atomic Granules (`Papers.arxiv_2309_02662.AtomicSubsethood`)

Formalizes Subsection III-A of Zhao and Yao, *Subsethood Measures
of Spatial Granules* (`arXiv:2309.02662v1`):

- **Normalized subsethood and supsethood boundary axioms** (`AtomicAxiomA1`, `AtomicAxiomA2`,
  `IsNormalizedAtomicSubsethood`, `AtomicAxiomA1'`, `AtomicAxiomA2'`): Definition 3.1 and lines
  204–210.
- **Monotonically increasing and decreasing subsethood axioms** (`AtomicAxiomA3`–`AtomicAxiomA12`,
  `IsMonotoneIncreasingAtomicSubsethood`, `AtomicAxiomM1`–`AtomicAxiomM4`,
  `AtomicAxiomA3'`, `AtomicAxiomA4'`, `IsMonotoneDecreasingAtomicSubsethood`): Definition 3.2,
  Yao and Deng's `(M1)`–`(M4)`, extended axioms `(A5)`–`(A12)`, Definition 3.3, and the
  implications showing `(A3)` implies `(A5)`, `(A7)`, `(A9)`, `(A11)` and `(A4)` implies `(A6)`,
  `(A8)`, `(A10)`, `(A12)`.
- **The five concrete subsethood measures $sh_1, \dots, sh_5$ and supsethood measures
  $sh'_1, \dots, sh'_5$** (`sh1`–`sh5`, `atomicSubsethood`, `sh1'`–`sh5'`, `atomicSupsethood`):
  range bounds $0 \le sh_i(b, a) \le 1$, lower bound $1 / |X| \le sh_i(b, a)$ whenever
  $sh_i(b, a) > 0$, boundary condition `(A1)` ($sh_i(b, a) = 1 \iff a \subseteq b$ for all
  $i = 1, \dots, 5$) and `(A1')` ($sh'_i(b, a) = 0 \iff a \subseteq b$), boundary condition
  `(A2)` for $sh_2$ ($sh_2(b, a) = 0 \iff a \cap b = \emptyset$) and `(A2')` for $sh'_2$, and
  the monotonicity laws satisfied by each $sh_i$ and $sh'_i$.

## Main declarations

- `Papers.arxiv_2309_02662.IsNormalizedAtomicSubsethood`: Definition 3.1 (`(A1)` and `(A2)`).
- `Papers.arxiv_2309_02662.IsMonotoneIncreasingAtomicSubsethood`: Definition 3.2 (`(A3)` and
  `(A4)`).
- `Papers.arxiv_2309_02662.IsMonotoneDecreasingAtomicSubsethood`: Definition 3.3 (`(A3')` and
  `(A4')`).
- `Papers.arxiv_2309_02662.sh1`, `sh2`, `sh3`, `sh4`, `sh5`, `atomicSubsethood`: the five
  subsethood measures of two atomic granules.
- `Papers.arxiv_2309_02662.sh1'`, `sh2'`, `sh3'`, `sh4'`, `sh5'`, `atomicSupsethood`: the five
  supsethood measures $sh'_i = 1 - sh_i$.
- `Papers.arxiv_2309_02662.atomicSubsethood_eq_one_iff`: `(A1)`
  $sh_i(b, a) = 1 \iff a \subseteq b$ for all $i = 1, \dots, 5$.
- `Papers.arxiv_2309_02662.sh2_isNormalizedAtomicSubsethood`,
  `not_atomicAxiomA2_of_ne_one`: among $sh_1, \dots, sh_5$, only $sh_2 = sh_\cap$ satisfies both
  `(A1)` and `(A2)` on $|X| \ge 2$.
- `Papers.arxiv_2309_02662.not_sh2_axiomA4`, `not_sh5_axiomA3`: counterexamples showing
  `(A3)` and `(A4)` are logically independent (`sh2` satisfies `(A3)` but not `(A4)`; `sh5`
  satisfies `(A4)` but not `(A3)`).

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  Subsection III-A (lines 128–211), `\label{def_subsethood-atoms}` (Definition 3.1),
  Definition 3.2 (lines 152–158), `(M1)`–`(M4)` (lines 160–166), `(A5)`–`(A12)` (lines 170–182),
  $sh_1, \dots, sh_5$ (lines 185–193), Definition 3.3 and $sh'_1, \dots, sh'_5$ (lines 195–210).

## Formalization Notes

See `README.md#formalization-notes` Item 2 for the prose claim `(A3) ⇔ (A4)` on line 168
(`not_sh2_axiomA4`, `not_sh5_axiomA3`).
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-! ### Definition 3.1–3.3: Axioms for Subsethood and Supsethood of Atomic Granules -/

/-- Axiom (A1) for atomic granules: $sh(b, a) = 1 \iff a \subseteq b$. -/
def AtomicAxiomA1 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b : Finset X, a.Nonempty → b.Nonempty → (sh b a = 1 ↔ a ⊆ b)

/-- Axiom (A2) for atomic granules: $sh(b, a) = 0 \iff a \cap b = \emptyset$. -/
def AtomicAxiomA2 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b : Finset X, a.Nonempty → b.Nonempty → (sh b a = 0 ↔ Disjoint a b)

/-- A function $sh : \sigma(X) \times \sigma(X) \to [0, 1]$ is a normalized measure of subsethood on
atomic granules if its values lie in $[0, 1]$ and it satisfies (A1) and (A2). -/
def IsNormalizedAtomicSubsethood (sh : Finset X → Finset X → ℝ) : Prop :=
  (∀ a b : Finset X, a.Nonempty → b.Nonempty → 0 ≤ sh b a ∧ sh b a ≤ 1) ∧
    AtomicAxiomA1 sh ∧ AtomicAxiomA2 sh

/-- Axiom (A3) for atomic granules: $b \subseteq c \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomA3 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → sh b a ≤ sh c a

/-- Axiom (A4) for atomic granules: $b \subseteq c \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomA4 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → sh a c ≤ sh a b

/-- A measure of subsethood $sh$ on atomic granules is monotonically increasing if it satisfies
(A3) and (A4). -/
def IsMonotoneIncreasingAtomicSubsethood (sh : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA3 sh ∧ AtomicAxiomA4 sh

/-- Yao and Deng's monotone property (M1): $b \subseteq c \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomM1 (sh : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA3 sh

/-- Yao and Deng's monotone property (M2) / Axiom (A6):
$b \subseteq c \wedge (b \cap a = c \cap a) \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomA6 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → (∀ x ∈ c, x ∈ a → x ∈ b) → sh a c ≤ sh a b

/-- Yao and Deng's monotone property (M2), identical to `AtomicAxiomA6`. -/
def AtomicAxiomM2 (sh : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA6 sh

/-- Yao and Deng's monotone property (M3): $b \subseteq c \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomM3 (sh : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA4 sh

/-- Axiom (A5): $b \subseteq c \wedge (b \cap a = c \cap a) \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomA5 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → (∀ x ∈ c, x ∈ a → x ∈ b) → sh b a ≤ sh c a

/-- Axiom (A7): $b \subseteq c \wedge (b \cup a = c \cup a) \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomA7 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → (∀ x ∈ c, x ∈ b ∨ x ∈ a) → sh b a ≤ sh c a

/-- Axiom (A8): $b \subseteq c \wedge (b \cup a = c \cup a) \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomA8 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → (∀ x ∈ c, x ∈ b ∨ x ∈ a) → sh a c ≤ sh a b

/-- Axiom (A9): $a \subseteq b \subseteq c \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomA9 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, a ⊆ b → b ⊆ c → sh b a ≤ sh c a

/-- Axiom (A10) / Yao and Deng's (M4):
$a \subseteq b \subseteq c \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomA10 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, a ⊆ b → b ⊆ c → sh a c ≤ sh a b

/-- Yao and Deng's monotone property (M4), identical to `AtomicAxiomA10`. -/
def AtomicAxiomM4 (sh : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA10 sh

/-- Axiom (A11): $b \subseteq c \subseteq a \implies sh(b, a) \le sh(c, a)$. -/
def AtomicAxiomA11 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → c ⊆ a → sh b a ≤ sh c a

/-- Axiom (A12): $b \subseteq c \subseteq a \implies sh(a, c) \le sh(a, b)$. -/
def AtomicAxiomA12 (sh : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → c ⊆ a → sh a c ≤ sh a b

/-- Axiom (A3) implies its weaker specializations (A5), (A7), (A9), and (A11). -/
theorem AtomicAxiomA3.imp_A5_A7_A9_A11 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA3 sh) :
    AtomicAxiomA5 sh ∧ AtomicAxiomA7 sh ∧ AtomicAxiomA9 sh ∧ AtomicAxiomA11 sh :=
  ⟨fun a b c hbc _ ↦ h a b c hbc,
   fun a b c hbc _ ↦ h a b c hbc,
   fun a b c _ hbc ↦ h a b c hbc,
   fun a b c hbc _ ↦ h a b c hbc⟩

/-- Axiom (A4) implies its weaker specializations (A6), (A8), (A10), and (A12). -/
theorem AtomicAxiomA4.imp_A6_A8_A10_A12 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA4 sh) :
    AtomicAxiomA6 sh ∧ AtomicAxiomA8 sh ∧ AtomicAxiomA10 sh ∧ AtomicAxiomA12 sh :=
  ⟨fun a b c hbc _ ↦ h a b c hbc,
   fun a b c hbc _ ↦ h a b c hbc,
   fun a b c _ hbc ↦ h a b c hbc,
   fun a b c hbc _ ↦ h a b c hbc⟩

/-- Axiom (A5) implies (A9) and Axiom (A6) implies (A10) because $a \subseteq b \subseteq c$
implies $b \cap a = a = c \cap a$. -/
theorem AtomicAxiomA5.imp_A9 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA5 sh) :
    AtomicAxiomA9 sh :=
  fun a b c hab hbc ↦ h a b c hbc (fun _ _ hxa ↦ hab hxa)

theorem AtomicAxiomA6.imp_A10 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA6 sh) :
    AtomicAxiomA10 sh :=
  fun a b c hab hbc ↦ h a b c hbc (fun _ _ hxa ↦ hab hxa)

/-- Axiom (A7) implies (A11) and Axiom (A8) implies (A12) because $b \subseteq c \subseteq a$
implies $b \cup a = a = c \cup a$. -/
theorem AtomicAxiomA7.imp_A11 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA7 sh) :
    AtomicAxiomA11 sh :=
  fun a b c hbc hca ↦ h a b c hbc (fun _ hxc ↦ Or.inr (hca hxc))

theorem AtomicAxiomA8.imp_A12 {sh : Finset X → Finset X → ℝ} (h : AtomicAxiomA8 sh) :
    AtomicAxiomA12 sh :=
  fun a b c hbc hca ↦ h a b c hbc (fun _ hxc ↦ Or.inr (hca hxc))

/-- Axiom (A1$'$) for atomic supsethood: $sh'(b, a) = 0 \iff a \subseteq b$. -/
def AtomicAxiomA1' (sh' : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b : Finset X, a.Nonempty → b.Nonempty → (sh' b a = 0 ↔ a ⊆ b)

/-- Axiom (A2$'$) for atomic supsethood: $sh'(b, a) = 1 \iff a \cap b = \emptyset$. -/
def AtomicAxiomA2' (sh' : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b : Finset X, a.Nonempty → b.Nonempty → (sh' b a = 1 ↔ Disjoint a b)

/-- Axiom (A3$'$) for atomic supsethood: $b \subseteq c \implies sh'(c, a) \le sh'(b, a)$. -/
def AtomicAxiomA3' (sh' : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → sh' c a ≤ sh' b a

/-- Axiom (A4$'$) for atomic supsethood: $b \subseteq c \implies sh'(a, b) \le sh'(a, c)$. -/
def AtomicAxiomA4' (sh' : Finset X → Finset X → ℝ) : Prop :=
  ∀ a b c : Finset X, b ⊆ c → sh' a b ≤ sh' a c

/-- A measure $sh'$ on atomic granules is monotonically decreasing if it satisfies (A3$'$) and
(A4$'$). -/
def IsMonotoneDecreasingAtomicSubsethood (sh' : Finset X → Finset X → ℝ) : Prop :=
  AtomicAxiomA3' sh' ∧ AtomicAxiomA4' sh'

/-! ### The Five Subsethood Measures $sh_1, \dots, sh_5$ and Supsethood Measures -/

/-- The first subsethood measure $sh_1(b, a) = sh_l(b, a) = \frac{|a^c \cup b|}{|X|}$. -/
noncomputable def sh1 [Fintype X] (b a : Finset X) : ℝ := by
  classical
  exact ((aᶜ ∪ b).card : ℝ) / (Fintype.card X : ℝ)

/-- The second subsethood measure $sh_2(b, a) = sh_\cap(b, a) = \frac{|a \cap b|}{|a|}$, guarded to
$1$ on $a = \emptyset$. -/
noncomputable def sh2 (b a : Finset X) : ℝ := by
  classical
  exact if a = ∅ then 1 else ((a ∩ b).card : ℝ) / (a.card : ℝ)

/-- The third subsethood measure $sh_3(b, a) = sh_\cup(b, a) = \frac{|b|}{|a \cup b|}$, guarded to
$1$ on $a \cup b = \emptyset$. -/
noncomputable def sh3 (b a : Finset X) : ℝ := by
  classical
  exact if a ∪ b = ∅ then 1 else (b.card : ℝ) / ((a ∪ b).card : ℝ)

/-- The fourth subsethood measure $sh_4(b, a) = sh^c_\cup(b, a) = \frac{|a^c|}{|a^c \cup b^c|}$,
guarded to $1$ on $a^c \cup b^c = \emptyset$ (i.e. $a = b = X$). -/
noncomputable def sh4 [Fintype X] (b a : Finset X) : ℝ := by
  classical
  exact if aᶜ ∪ bᶜ = ∅ then 1 else (aᶜ.card : ℝ) / ((aᶜ ∪ bᶜ).card : ℝ)

/-- The fifth subsethood measure $sh_5(b, a) = sh^c_\cap(b, a) = \frac{|a^c \cap b^c|}{|b^c|}$,
guarded to $1$ on $b^c = \emptyset$ (i.e. $b = X$). -/
noncomputable def sh5 [Fintype X] (b a : Finset X) : ℝ := by
  classical
  exact if bᶜ = ∅ then 1 else ((aᶜ ∩ bᶜ).card : ℝ) / (bᶜ.card : ℝ)

/-- Indexed family $sh_i(b, a)$ ($i \in \{1, \dots, 5\}$, indexed by `Fin 5`) of the five
atomic subsethood measures. -/
noncomputable def atomicSubsethood [Fintype X] (i : Fin 5) (b a : Finset X) : ℝ :=
  match i with
  | ⟨0, _⟩ => sh1 b a
  | ⟨1, _⟩ => sh2 b a
  | ⟨2, _⟩ => sh3 b a
  | ⟨3, _⟩ => sh4 b a
  | ⟨4, _⟩ => sh5 b a

/-- The five supsethood (monotonically decreasing subsethood) measures
$sh'_i(b, a) = 1 - sh_i(b, a)$ ($i \in \{1, \dots, 5\}$). -/
noncomputable def atomicSupsethood [Fintype X] (i : Fin 5) (b a : Finset X) : ℝ :=
  1 - atomicSubsethood i b a

lemma atomicSupsethood_def [Fintype X] (i : Fin 5) (b a : Finset X) :
    atomicSupsethood i b a = 1 - atomicSubsethood i b a := rfl

/-- Supsethood measure $sh'_1(b, a) = 1 - sh_1(b, a)$. -/
noncomputable def sh1' [Fintype X] (b a : Finset X) : ℝ := 1 - sh1 b a

/-- Supsethood measure $sh'_2(b, a) = 1 - sh_2(b, a)$. -/
noncomputable def sh2' (b a : Finset X) : ℝ := 1 - sh2 b a

/-- Supsethood measure $sh'_3(b, a) = 1 - sh_3(b, a)$. -/
noncomputable def sh3' (b a : Finset X) : ℝ := 1 - sh3 b a

/-- Supsethood measure $sh'_4(b, a) = 1 - sh_4(b, a)$. -/
noncomputable def sh4' [Fintype X] (b a : Finset X) : ℝ := 1 - sh4 b a

/-- Supsethood measure $sh'_5(b, a) = 1 - sh_5(b, a)$. -/
noncomputable def sh5' [Fintype X] (b a : Finset X) : ℝ := 1 - sh5 b a

@[simp]
lemma atomicSubsethood_zero [Fintype X] (b a : Finset X) :
    atomicSubsethood 0 b a = sh1 b a := rfl

@[simp]
lemma atomicSubsethood_one [Fintype X] (b a : Finset X) :
    atomicSubsethood 1 b a = sh2 b a := rfl

@[simp]
lemma atomicSubsethood_two [Fintype X] (b a : Finset X) :
    atomicSubsethood 2 b a = sh3 b a := rfl

@[simp]
lemma atomicSubsethood_three [Fintype X] (b a : Finset X) :
    atomicSubsethood 3 b a = sh4 b a := rfl

@[simp]
lemma atomicSubsethood_four [Fintype X] (b a : Finset X) :
    atomicSubsethood 4 b a = sh5 b a := rfl

lemma sh1_def [Fintype X] [DecidableEq X] (b a : Finset X) :
    sh1 b a = ((aᶜ ∪ b).card : ℝ) / (Fintype.card X : ℝ) := by
  unfold sh1
  congr!

lemma sh2_def [DecidableEq X] (b a : Finset X) :
    sh2 b a = if a = ∅ then 1 else ((a ∩ b).card : ℝ) / (a.card : ℝ) := by
  unfold sh2
  congr!

lemma sh2_of_nonempty [DecidableEq X] {b a : Finset X} (ha : a.Nonempty) :
    sh2 b a = ((a ∩ b).card : ℝ) / (a.card : ℝ) := by
  rw [sh2_def]
  split_ifs with h
  · exact (ha.ne_empty h).elim
  · rfl

lemma sh3_def [DecidableEq X] (b a : Finset X) :
    sh3 b a = if a ∪ b = ∅ then 1 else (b.card : ℝ) / ((a ∪ b).card : ℝ) := by
  unfold sh3
  congr!

lemma sh3_of_nonempty_left [DecidableEq X] {b a : Finset X} (hb : b.Nonempty) :
    sh3 b a = (b.card : ℝ) / ((a ∪ b).card : ℝ) := by
  rw [sh3_def]
  split_ifs with h
  · exact ((hb.mono Finset.subset_union_right).ne_empty h).elim
  · rfl

lemma sh3_of_nonempty_right [DecidableEq X] {b a : Finset X} (ha : a.Nonempty) :
    sh3 b a = (b.card : ℝ) / ((a ∪ b).card : ℝ) := by
  rw [sh3_def]
  split_ifs with h
  · exact ((ha.mono Finset.subset_union_left).ne_empty h).elim
  · rfl

lemma sh4_def [Fintype X] [DecidableEq X] (b a : Finset X) :
    sh4 b a = if aᶜ ∪ bᶜ = ∅ then 1 else (aᶜ.card : ℝ) / ((aᶜ ∪ bᶜ).card : ℝ) := by
  unfold sh4
  congr!

lemma sh5_def [Fintype X] [DecidableEq X] (b a : Finset X) :
    sh5 b a = if bᶜ = ∅ then 1 else ((aᶜ ∩ bᶜ).card : ℝ) / (bᶜ.card : ℝ) := by
  unfold sh5
  congr!

/-! ### Range Bounds, Positivity, and Boundary Conditions (A1), (A2), (A1$'$), (A2$'$) -/

lemma sh1_nonneg [Fintype X] (b a : Finset X) : 0 ≤ sh1 b a := by
  classical
  rw [sh1_def]
  positivity

lemma sh1_le_one [Fintype X] (b a : Finset X) : sh1 b a ≤ 1 := by
  classical
  rw [sh1_def]
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)

lemma sh2_nonneg (b a : Finset X) : 0 ≤ sh2 b a := by
  classical
  rw [sh2_def]
  split_ifs
  · exact zero_le_one
  · positivity

lemma sh2_le_one (b a : Finset X) : sh2 b a ≤ 1 := by
  classical
  rw [sh2_def]
  split_ifs with ha
  · exact le_rfl
  · have hapos : 0 < (a.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha))
    rw [div_le_one hapos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

lemma sh3_nonneg (b a : Finset X) : 0 ≤ sh3 b a := by
  classical
  rw [sh3_def]
  split_ifs
  · exact zero_le_one
  · positivity

lemma sh3_le_one (b a : Finset X) : sh3 b a ≤ 1 := by
  classical
  rw [sh3_def]
  split_ifs with hab
  · exact le_rfl
  · have hpos : 0 < ((a ∪ b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hab))
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)

lemma sh4_nonneg [Fintype X] (b a : Finset X) : 0 ≤ sh4 b a := by
  classical
  rw [sh4_def]
  split_ifs
  · exact zero_le_one
  · positivity

lemma sh4_le_one [Fintype X] (b a : Finset X) : sh4 b a ≤ 1 := by
  classical
  rw [sh4_def]
  split_ifs with hab
  · exact le_rfl
  · have hpos : 0 < ((aᶜ ∪ bᶜ).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hab))
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)

lemma sh5_nonneg [Fintype X] (b a : Finset X) : 0 ≤ sh5 b a := by
  classical
  rw [sh5_def]
  split_ifs
  · exact zero_le_one
  · positivity

lemma sh5_le_one [Fintype X] (b a : Finset X) : sh5 b a ≤ 1 := by
  classical
  rw [sh5_def]
  split_ifs with hb
  · exact le_rfl
  · have hpos : 0 < (bᶜ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb))
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

theorem atomicSubsethood_nonneg [Fintype X] (i : Fin 5) (b a : Finset X) :
    0 ≤ atomicSubsethood i b a := by
  fin_cases i
  · exact sh1_nonneg b a
  · exact sh2_nonneg b a
  · exact sh3_nonneg b a
  · exact sh4_nonneg b a
  · exact sh5_nonneg b a

theorem atomicSubsethood_le_one [Fintype X] (i : Fin 5) (b a : Finset X) :
    atomicSubsethood i b a ≤ 1 := by
  fin_cases i
  · exact sh1_le_one b a
  · exact sh2_le_one b a
  · exact sh3_le_one b a
  · exact sh4_le_one b a
  · exact sh5_le_one b a

theorem atomicSupsethood_nonneg [Fintype X] (i : Fin 5) (b a : Finset X) :
    0 ≤ atomicSupsethood i b a :=
  sub_nonneg.mpr (atomicSubsethood_le_one i b a)

theorem atomicSupsethood_le_one [Fintype X] (i : Fin 5) (b a : Finset X) :
    atomicSupsethood i b a ≤ 1 :=
  sub_le_self 1 (atomicSubsethood_nonneg i b a)

/-- Whenever $sh_i(b, a) > 0$, it is bounded below by $1 / |X|$. -/
theorem inv_card_univ_le_atomicSubsethood_of_pos [Fintype X] [Nonempty X] (i : Fin 5)
    {b a : Finset X} (hpos : 0 < atomicSubsethood i b a) :
    1 / (Fintype.card X : ℝ) ≤ atomicSubsethood i b a := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1leX : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
  have hinv_le_one : 1 / (Fintype.card X : ℝ) ≤ 1 := div_le_one_of_le₀ h1leX hXpos.le
  have hfrac : ∀ {num den : ℕ}, 0 < (num : ℝ) / (den : ℝ) → den ≤ Fintype.card X →
      1 / (Fintype.card X : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    intro num den hdiv hden
    have hnum_pos : 0 < num := by
      by_contra h0
      have hnum0 : num = 0 := Nat.eq_zero_of_not_pos h0
      simp [hnum0] at hdiv
    have hden_pos : 0 < den := by
      by_contra h0
      have hden0 : den = 0 := Nat.eq_zero_of_not_pos h0
      simp [hden0] at hdiv
    have h1num : (1 : ℝ) ≤ num := Nat.one_le_cast.mpr hnum_pos
    have hdenX : (den : ℝ) ≤ Fintype.card X := Nat.cast_le.mpr hden
    calc 1 / (Fintype.card X : ℝ)
        ≤ 1 / (den : ℝ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr hden_pos) hdenX
      _ ≤ (num : ℝ) / (den : ℝ) := by
        exact div_le_div_of_nonneg_right h1num (Nat.cast_nonneg den)
  fin_cases i
  · change 0 < sh1 b a at hpos
    change 1 / (Fintype.card X : ℝ) ≤ sh1 b a
    rw [sh1_def] at hpos ⊢
    exact hfrac hpos le_rfl
  · change 0 < sh2 b a at hpos
    change 1 / (Fintype.card X : ℝ) ≤ sh2 b a
    rw [sh2_def] at hpos ⊢
    split_ifs at hpos ⊢
    · exact hinv_le_one
    · exact hfrac hpos (Finset.card_le_univ a)
  · change 0 < sh3 b a at hpos
    change 1 / (Fintype.card X : ℝ) ≤ sh3 b a
    rw [sh3_def] at hpos ⊢
    split_ifs at hpos ⊢
    · exact hinv_le_one
    · exact hfrac hpos (Finset.card_le_univ (a ∪ b))
  · change 0 < sh4 b a at hpos
    change 1 / (Fintype.card X : ℝ) ≤ sh4 b a
    rw [sh4_def] at hpos ⊢
    split_ifs at hpos ⊢
    · exact hinv_le_one
    · exact hfrac hpos (Finset.card_le_univ (aᶜ ∪ bᶜ))
  · change 0 < sh5 b a at hpos
    change 1 / (Fintype.card X : ℝ) ≤ sh5 b a
    rw [sh5_def] at hpos ⊢
    split_ifs at hpos ⊢
    · exact hinv_le_one
    · exact hfrac hpos (Finset.card_le_univ bᶜ)

lemma sh1_pos_of_inter_nonempty [Fintype X] [DecidableEq X] {b a : Finset X}
    (h : (a ∩ b).Nonempty) : 0 < sh1 b a := by
  rcases h with ⟨x, hx⟩
  have : Nonempty X := ⟨x⟩
  rw [sh1_def]
  have hsub : a ∩ b ⊆ aᶜ ∪ b := fun y hy ↦ Finset.mem_union_right _ (Finset.mem_inter.mp hy).2
  have hpos : 0 < (aᶜ ∪ b).card := Finset.card_pos.mpr ⟨x, hsub hx⟩
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr Fintype.card_pos)

lemma sh2_pos_of_inter_nonempty [DecidableEq X] {b a : Finset X}
    (h : (a ∩ b).Nonempty) : 0 < sh2 b a := by
  have ha : a.Nonempty := h.mono Finset.inter_subset_left
  rw [sh2_of_nonempty ha]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ha))

lemma sh3_pos_of_inter_nonempty [DecidableEq X] {b a : Finset X}
    (h : (a ∩ b).Nonempty) : 0 < sh3 b a := by
  have hb : b.Nonempty := h.mono Finset.inter_subset_right
  rw [sh3_of_nonempty_left hb]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hb))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (hb.mono Finset.subset_union_right)))

theorem atomicSubsethood_pos_of_inter_nonempty_of_lt_three [Fintype X] [DecidableEq X]
    {i : Fin 5} (hi : i.val < 3) {b a : Finset X} (h : (a ∩ b).Nonempty) :
    0 < atomicSubsethood i b a := by
  fin_cases i
  · exact sh1_pos_of_inter_nonempty h
  · exact sh2_pos_of_inter_nonempty h
  · exact sh3_pos_of_inter_nonempty h
  · simp at hi
  · simp at hi

/-- Whenever $a \neq X$, $sh_4(b, a) > 0$ for every subset $b \subseteq X$. -/
lemma sh4_pos_of_ne_univ [Fintype X] {b a : Finset X} (ha : a ≠ Finset.univ) :
    0 < sh4 b a := by
  classical
  have hac : aᶜ ≠ ∅ := by
    intro h
    apply ha
    rw [← compl_compl a, h, Finset.compl_empty]
  rw [sh4_def]
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hac)))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)))

/-- For $i \in \{1, 2, 3\}$ (`i.val < 3`) on a nonempty finite universe $X$,
$sh_i(b, X) = \frac{|b|}{|X|}$. -/
theorem atomicSubsethood_univ_right_of_lt_three [Fintype X] [Nonempty X] {i : Fin 5}
    (hi : i.val < 3) (b : Finset X) :
    atomicSubsethood i b Finset.univ = (b.card : ℝ) / (Fintype.card X : ℝ) := by
  classical
  fin_cases i
  · change sh1 b Finset.univ = _
    rw [sh1_def, Finset.compl_univ, Finset.empty_union]
  · change sh2 b Finset.univ = _
    rw [sh2_of_nonempty Finset.univ_nonempty, Finset.univ_inter, Finset.card_univ]
  · change sh3 b Finset.univ = _
    rw [sh3_of_nonempty_right Finset.univ_nonempty,
      Finset.union_eq_left.mpr (Finset.subset_univ b), Finset.card_univ]
  · simp at hi
  · simp at hi

theorem sh1_eq_one_iff [Fintype X] [Nonempty X] (b a : Finset X) :
    sh1 b a = 1 ↔ a ⊆ b := by
  classical
  rw [sh1_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_inj,
    ← Finset.card_univ]
  constructor
  · intro hcard
    have huniv : aᶜ ∪ b = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro x hxa
    have hx : x ∈ aᶜ ∪ b := by rw [huniv]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hxc | hxb
    · exact (Finset.mem_compl.mp hxc hxa).elim
    · exact hxb
  · intro hab
    suffices h : aᶜ ∪ b = Finset.univ by rw [h]
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hxa : x ∈ a
    · exact Or.inr (hab hxa)
    · exact Or.inl hxa

theorem sh2_eq_one_iff (b a : Finset X) :
    sh2 b a = 1 ↔ a ⊆ b := by
  classical
  rw [sh2_def]
  split_ifs with ha
  · subst ha
    simp
  · have hane : (a.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ha))
    rw [div_eq_one_iff_eq hane, Nat.cast_inj]
    constructor
    · intro hcard
      have heq : a ∩ b = a :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge
      rw [← heq]
      exact Finset.inter_subset_right
    · intro hab
      rw [Finset.inter_eq_left.mpr hab]

theorem sh3_eq_one_iff (b a : Finset X) :
    sh3 b a = 1 ↔ a ⊆ b := by
  classical
  rw [sh3_def]
  split_ifs with hab
  · rcases Finset.union_eq_empty.mp hab with ⟨rfl, rfl⟩
    simp
  · have hne : ((a ∪ b).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hab))
    rw [div_eq_one_iff_eq hne, Nat.cast_inj]
    constructor
    · intro hcard
      have heq : b = a ∪ b :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard.ge
      rw [heq]
      exact Finset.subset_union_left
    · intro hsub
      rw [Finset.union_eq_right.mpr hsub]

theorem sh4_eq_one_iff [Fintype X] (b a : Finset X) :
    sh4 b a = 1 ↔ a ⊆ b := by
  classical
  rw [sh4_def]
  split_ifs with hab
  · rcases Finset.union_eq_empty.mp hab with ⟨hac, hbc⟩
    have ha : a = Finset.univ := by rw [← compl_compl a, hac, Finset.compl_empty]
    have hb : b = Finset.univ := by rw [← compl_compl b, hbc, Finset.compl_empty]
    simp [ha, hb]
  · have hne : ((aᶜ ∪ bᶜ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hab))
    rw [div_eq_one_iff_eq hne, Nat.cast_inj]
    constructor
    · intro hcard
      have heq : aᶜ = aᶜ ∪ bᶜ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard.ge
      have hbc : bᶜ ⊆ aᶜ := by
        rw [heq]
        exact Finset.subset_union_right
      exact Finset.compl_subset_compl.mp hbc
    · intro hsub
      have hbc : bᶜ ⊆ aᶜ := Finset.compl_subset_compl.mpr hsub
      rw [Finset.union_eq_left.mpr hbc]

theorem sh5_eq_one_iff [Fintype X] (b a : Finset X) :
    sh5 b a = 1 ↔ a ⊆ b := by
  classical
  rw [sh5_def]
  split_ifs with hbc
  · have hb : b = Finset.univ := by rw [← compl_compl b, hbc, Finset.compl_empty]
    simp [hb]
  · have hne : (bᶜ.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hbc))
    rw [div_eq_one_iff_eq hne, Nat.cast_inj]
    constructor
    · intro hcard
      have heq : aᶜ ∩ bᶜ = bᶜ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge
      have hsub : bᶜ ⊆ aᶜ := by
        rw [← heq]
        exact Finset.inter_subset_left
      exact Finset.compl_subset_compl.mp hsub
    · intro hsub
      have hbc_sub : bᶜ ⊆ aᶜ := Finset.compl_subset_compl.mpr hsub
      rw [Finset.inter_eq_right.mpr hbc_sub]

/-- All five subsethood measures $sh_i(b, a)$ ($i = 1, \dots, 5$) satisfy boundary condition (A1):
$sh_i(b, a) = 1 \iff a \subseteq b$. -/
theorem atomicSubsethood_eq_one_iff [Fintype X] [Nonempty X] (i : Fin 5) (b a : Finset X) :
    atomicSubsethood i b a = 1 ↔ a ⊆ b := by
  fin_cases i
  · exact sh1_eq_one_iff b a
  · exact sh2_eq_one_iff b a
  · exact sh3_eq_one_iff b a
  · exact sh4_eq_one_iff b a
  · exact sh5_eq_one_iff b a

theorem atomicSubsethood_axiomA1 [Fintype X] [Nonempty X] (i : Fin 5) :
    AtomicAxiomA1 (atomicSubsethood (X := X) i) :=
  fun a b _ _ ↦ atomicSubsethood_eq_one_iff i b a

/-- All five supsethood measures $sh'_i(b, a) = 1 - sh_i(b, a)$ ($i = 1, \dots, 5$) satisfy
boundary condition (A1$'$): $sh'_i(b, a) = 0 \iff a \subseteq b$. -/
theorem atomicSupsethood_eq_zero_iff [Fintype X] [Nonempty X] (i : Fin 5) (b a : Finset X) :
    atomicSupsethood i b a = 0 ↔ a ⊆ b := by
  rw [atomicSupsethood, sub_eq_zero, eq_comm, atomicSubsethood_eq_one_iff]

theorem atomicSupsethood_axiomA1' [Fintype X] [Nonempty X] (i : Fin 5) :
    AtomicAxiomA1' (atomicSupsethood (X := X) i) :=
  fun a b _ _ ↦ atomicSupsethood_eq_zero_iff i b a

/-- The measure $sh_2(b, a) = sh_\cap(b, a)$ satisfies boundary condition (A2): for nonempty $a$,
$sh_2(b, a) = 0 \iff a \cap b = \emptyset$. -/
theorem sh2_eq_zero_iff {b a : Finset X} (ha : a.Nonempty) :
    sh2 b a = 0 ↔ Disjoint a b := by
  classical
  rw [sh2_of_nonempty ha, div_eq_zero_iff]
  have hane : (a.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ha)
  simp only [hane, or_false, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

/-- The measure $sh_2 = sh_\cap$ is a normalized measure of subsethood satisfying both (A1) and
(A2). -/
theorem sh2_isNormalizedAtomicSubsethood :
    IsNormalizedAtomicSubsethood (sh2 (X := X)) :=
  ⟨fun a b _ _ ↦ ⟨sh2_nonneg b a, sh2_le_one b a⟩,
   fun a b _ _ ↦ sh2_eq_one_iff b a,
   fun _ _ ha _ ↦ sh2_eq_zero_iff ha⟩

/-- The supsethood measure $sh'_2(b, a) = 1 - sh_2(b, a)$ satisfies boundary condition (A2$'$):
$sh'_2(b, a) = 1 \iff a \cap b = \emptyset$. -/
theorem sh2'_eq_one_iff {b a : Finset X} (ha : a.Nonempty) :
    sh2' b a = 1 ↔ Disjoint a b := by
  rw [sh2', sub_eq_self, sh2_eq_zero_iff ha]

theorem sh2'_axiomA2' : AtomicAxiomA2' (sh2' (X := X)) :=
  fun _ _ ha _ ↦ sh2'_eq_one_iff ha

/-! ### Monotonicity of $sh_1, \dots, sh_5$ and $sh'_1, \dots, sh'_5$ -/

theorem sh1_axiomA3 [Fintype X] : AtomicAxiomA3 (sh1 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh1_def, sh1_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset_union_right hbc))

theorem sh1_axiomA4 [Fintype X] : AtomicAxiomA4 (sh1 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh1_def, sh1_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.union_subset_union_left (Finset.compl_subset_compl.mpr hbc)))

theorem sh1_isMonotoneIncreasing [Fintype X] :
    IsMonotoneIncreasingAtomicSubsethood (sh1 (X := X)) :=
  ⟨sh1_axiomA3, sh1_axiomA4⟩

theorem sh2_axiomA3 : AtomicAxiomA3 (sh2 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh2_def, sh2_def]
  split_ifs
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hbc))

theorem sh2_axiomA6 : AtomicAxiomA6 (sh2 (X := X)) := by
  classical
  intro a b c hbc hca
  have hca_eq_ba : c ∩ a = b ∩ a := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨hxc, hxa⟩ ↦ ⟨hca x hxc hxa, hxa⟩, fun ⟨hxb, hxa⟩ ↦ ⟨hbc hxb, hxa⟩⟩
  rw [sh2_def, sh2_def]
  split_ifs with hc hb hb
  · exact le_rfl
  · exfalso
    exact hb (Finset.subset_empty.mp (hc ▸ hbc))
  · rw [hca_eq_ba, hb, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div]
    exact zero_le_one
  · rw [hca_eq_ba]
    have hbpos : 0 < (b.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbpos
      (Nat.cast_le.mpr (Finset.card_le_card hbc))

theorem sh3_axiomA3 : AtomicAxiomA3 (sh3 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh3_def, sh3_def]
  split_ifs with hab hac hac
  · exact le_rfl
  · rcases Finset.union_eq_empty.mp hab with ⟨rfl, rfl⟩
    rw [Finset.empty_union, div_self]
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr (by simpa using hac)))
  · exfalso
    exact hab (Finset.subset_empty.mp (hac ▸ Finset.union_subset_union_right hbc))
  · have hab_pos : 0 < ((a ∪ b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hab))
    have hac_pos : 0 < ((a ∪ c).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hac))
    rw [div_le_div_iff₀ hab_pos hac_pos]
    norm_cast
    have hdiff : (a ∪ c).card - (a ∪ b).card ≤ c.card - b.card := by
      have h1 : ((a ∪ c) \ (a ∪ b)).card = (a ∪ c).card - (a ∪ b).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset_union_right hbc)]
      have h2 : (c \ b).card = c.card - b.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbc]
      rw [← h1, ← h2]
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxac, hxnab⟩
      rw [Finset.mem_union, not_or] at hxnab
      rcases Finset.mem_union.mp hxac with hxa | hxc
      · exact (hxnab.1 hxa).elim
      · exact Finset.mem_sdiff.mpr ⟨hxc, hxnab.2⟩
    have hbc_card : b.card ≤ c.card := Finset.card_le_card hbc
    have hab_card : b.card ≤ (a ∪ b).card := Finset.card_le_card Finset.subset_union_right
    have hac_card : (a ∪ b).card ≤ (a ∪ c).card :=
      Finset.card_le_card (Finset.union_subset_union_right hbc)
    zify [hbc_card, hac_card] at hdiff ⊢
    nlinarith

theorem sh3_axiomA4 : AtomicAxiomA4 (sh3 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh3_def, sh3_def]
  split_ifs with hca hba hba
  · exact le_rfl
  · exfalso
    exact hba (Finset.subset_empty.mp (hca ▸ Finset.union_subset_union_left hbc))
  · rcases Finset.union_eq_empty.mp hba with ⟨_, rfl⟩
    simp
  · have hba_pos : 0 < ((b ∪ a).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hba))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hba_pos
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset_union_left hbc)))

theorem sh3_isMonotoneIncreasing :
    IsMonotoneIncreasingAtomicSubsethood (sh3 (X := X)) :=
  ⟨sh3_axiomA3, sh3_axiomA4⟩

lemma sh4_eq_sh3_compl [Fintype X] [DecidableEq X] (b a : Finset X) :
    sh4 b a = sh3 aᶜ bᶜ := by
  rw [sh4_def, sh3_def, Finset.union_comm bᶜ aᶜ]

theorem sh4_axiomA3 [Fintype X] : AtomicAxiomA3 (sh4 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh4_eq_sh3_compl, sh4_eq_sh3_compl]
  exact sh3_axiomA4 aᶜ cᶜ bᶜ (Finset.compl_subset_compl.mpr hbc)

theorem sh4_axiomA4 [Fintype X] : AtomicAxiomA4 (sh4 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh4_eq_sh3_compl, sh4_eq_sh3_compl]
  exact sh3_axiomA3 aᶜ cᶜ bᶜ (Finset.compl_subset_compl.mpr hbc)

theorem sh4_isMonotoneIncreasing [Fintype X] :
    IsMonotoneIncreasingAtomicSubsethood (sh4 (X := X)) :=
  ⟨sh4_axiomA3, sh4_axiomA4⟩

lemma sh5_eq_sh2_compl [Fintype X] [DecidableEq X] (b a : Finset X) :
    sh5 b a = sh2 aᶜ bᶜ := by
  rw [sh5_def, sh2_def, Finset.inter_comm bᶜ aᶜ]

theorem sh5_axiomA4 [Fintype X] : AtomicAxiomA4 (sh5 (X := X)) := by
  classical
  intro a b c hbc
  rw [sh5_eq_sh2_compl, sh5_eq_sh2_compl]
  exact sh2_axiomA3 aᶜ cᶜ bᶜ (Finset.compl_subset_compl.mpr hbc)

theorem sh5_axiomA7 [Fintype X] : AtomicAxiomA7 (sh5 (X := X)) := by
  classical
  intro a b c hbc hcbua
  rw [sh5_eq_sh2_compl, sh5_eq_sh2_compl]
  apply sh2_axiomA6 aᶜ cᶜ bᶜ (Finset.compl_subset_compl.mpr hbc)
  intro x hxb hxa
  apply Finset.mem_compl.mpr
  intro hxc
  rcases hcbua x hxc with hxb' | hxa'
  · exact Finset.mem_compl.mp hxb hxb'
  · exact Finset.mem_compl.mp hxa hxa'

theorem sh5_axiomA11 [Fintype X] : AtomicAxiomA11 (sh5 (X := X)) :=
  sh5_axiomA7.imp_A11

/-- For $i \in \{1, 2, 3, 4\}$ (`i.val < 4`), $sh_i$ satisfies (A3):
$b \subseteq c \implies sh_i(b, a) \le sh_i(c, a)$. -/
theorem atomicSubsethood_mono_left_of_lt_four [Fintype X] {i : Fin 5} (hi : i.val < 4)
    {a b c : Finset X} (hbc : b ⊆ c) :
    atomicSubsethood i b a ≤ atomicSubsethood i c a := by
  fin_cases i
  · exact sh1_axiomA3 a b c hbc
  · exact sh2_axiomA3 a b c hbc
  · exact sh3_axiomA3 a b c hbc
  · exact sh4_axiomA3 a b c hbc
  · simp at hi

/-- For $i \in \{1, 3, 4, 5\}$ (`i ≠ 1`), $sh_i$ satisfies (A4):
$b \subseteq c \implies sh_i(a, c) \le sh_i(a, b)$. -/
theorem atomicSubsethood_mono_right_of_ne_one [Fintype X] {i : Fin 5} (hi : i ≠ 1)
    {a b c : Finset X} (hbc : b ⊆ c) :
    atomicSubsethood i a c ≤ atomicSubsethood i a b := by
  fin_cases i
  · exact sh1_axiomA4 a b c hbc
  · exact (hi rfl).elim
  · exact sh3_axiomA4 a b c hbc
  · exact sh4_axiomA4 a b c hbc
  · exact sh5_axiomA4 a b c hbc

theorem sh1'_isMonotoneDecreasing [Fintype X] :
    IsMonotoneDecreasingAtomicSubsethood (sh1' (X := X)) :=
  ⟨fun a b c hbc ↦ sub_le_sub_left (sh1_axiomA3 a b c hbc) 1,
   fun a b c hbc ↦ sub_le_sub_left (sh1_axiomA4 a b c hbc) 1⟩

theorem sh3'_isMonotoneDecreasing :
    IsMonotoneDecreasingAtomicSubsethood (sh3' (X := X)) :=
  ⟨fun a b c hbc ↦ sub_le_sub_left (sh3_axiomA3 a b c hbc) 1,
   fun a b c hbc ↦ sub_le_sub_left (sh3_axiomA4 a b c hbc) 1⟩

theorem sh4'_isMonotoneDecreasing [Fintype X] :
    IsMonotoneDecreasingAtomicSubsethood (sh4' (X := X)) :=
  ⟨fun a b c hbc ↦ sub_le_sub_left (sh4_axiomA3 a b c hbc) 1,
   fun a b c hbc ↦ sub_le_sub_left (sh4_axiomA4 a b c hbc) 1⟩

/-- Formalization of Section III-A (line 193): on any finite universe $X$ with $|X| \ge 2$, none
of $sh_1, sh_3, sh_4, sh_5$ satisfies boundary axiom `(A2)` ($sh(b, a) = 0 \iff a \cap b =
\emptyset$), leaving $sh_2 = sh_\cap$ as the unique measure satisfying both `(A1)` and `(A2)`. -/
theorem not_atomicAxiomA2_of_ne_one [Fintype X] (hcard : 2 ≤ Fintype.card X) {i : Fin 5}
    (hi : i ≠ 1) : ¬AtomicAxiomA2 (atomicSubsethood (X := X) i) := by
  classical
  intro hA2
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  have hdisj : Disjoint ({x} : Finset X) {y} := Finset.disjoint_singleton.mpr hxy
  fin_cases i
  · have h0 : sh1 ({y} : Finset X) {x} = 0 :=
      (hA2 {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)).mpr hdisj
    rw [sh1_def] at h0
    have hpos : 0 < ((({x} : Finset X)ᶜ ∪ {y}).card : ℝ) / (Fintype.card X : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, Finset.mem_union_right _
        (Finset.mem_singleton_self y)⟩)) (Nat.cast_pos.mpr (by omega))
    exact hpos.ne' h0
  · exact hi rfl
  · have h0 : sh3 ({y} : Finset X) {x} = 0 :=
      (hA2 {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)).mpr hdisj
    rw [sh3_of_nonempty_left (Finset.singleton_nonempty y)] at h0
    have hpos : 0 < (({y} : Finset X).card : ℝ) / ((({x} : Finset X) ∪ {y}).card : ℝ) :=
      div_pos (by simp) (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_union_left _
        (Finset.mem_singleton_self x)⟩))
    exact hpos.ne' h0
  · have h0 : sh4 ({y} : Finset X) {x} = 0 :=
      (hA2 {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)).mpr hdisj
    have hpos : 0 < sh4 ({y} : Finset X) {x} := sh4_pos_of_ne_univ fun huniv ↦ by
      have hy : y ∈ ({x} : Finset X) := by rw [huniv]; exact Finset.mem_univ y
      exact hxy (Finset.mem_singleton.mp hy).symm
    exact hpos.ne' h0
  · have hne_univ : (Finset.univ : Finset X).Nonempty := ⟨x, Finset.mem_univ x⟩
    have hbc_ne : ({x} : Finset X)ᶜ ≠ ∅ := by
      intro h
      have hy : y ∈ ({x} : Finset X)ᶜ := Finset.mem_compl.mpr (by simp [hxy.symm])
      rw [h] at hy
      exact Finset.notMem_empty y hy
    have hsh5_zero : sh5 ({x} : Finset X) Finset.univ = 0 := by
      rw [sh5_def, Finset.compl_univ, Finset.empty_inter]
      simp [hbc_ne]
    have hdisj_ux : Disjoint (Finset.univ : Finset X) {x} :=
      (hA2 Finset.univ {x} hne_univ (Finset.singleton_nonempty x)).mp hsh5_zero
    exact Finset.disjoint_left.mp hdisj_ux (Finset.mem_univ x) (Finset.mem_singleton_self x)

/-- Counterexample showing $sh_2$ satisfies `(A3)` (`sh2_axiomA3`) but fails `(A4)` on `Fin 2`,
refuting the prose claim `(A3) ⇒ (A4)` on line 168 of `arXiv:2309.02662v1`. -/
theorem not_sh2_axiomA4 : ¬AtomicAxiomA4 (sh2 (X := Fin 2)) := by
  intro hA4
  have hle := hA4 ({1} : Finset (Fin 2)) {0} {0, 1} (by decide)
  rw [sh2_of_nonempty (by decide), sh2_of_nonempty (by decide)] at hle
  have h1 : (({0, 1} : Finset (Fin 2)) ∩ {1}).card = 1 := by decide
  have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have h3 : (({0} : Finset (Fin 2)) ∩ {1}).card = 0 := by decide
  have h4 : ({0} : Finset (Fin 2)).card = 1 := by decide
  rw [h1, h2, h3, h4] at hle
  norm_num at hle

/-- Counterexample showing $sh_5$ satisfies `(A4)` (`sh5_axiomA4`) but fails `(A3)` on `Fin 3`,
refuting the prose claim `(A4) ⇒ (A3)` on line 168 of `arXiv:2309.02662v1`. -/
theorem not_sh5_axiomA3 : ¬AtomicAxiomA3 (sh5 (X := Fin 3)) := by
  intro hA3
  have hle := hA3 ({0} : Finset (Fin 3)) {1} {1, 2} (by decide)
  rw [sh5_def, sh5_def] at hle
  have hb : (({1} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
  have hc : (({1, 2} : Finset (Fin 3))ᶜ) ≠ ∅ := by decide
  have h1 : (({0} : Finset (Fin 3))ᶜ ∩ ({1} : Finset (Fin 3))ᶜ).card = 1 := by decide
  have h2 : (({1} : Finset (Fin 3))ᶜ).card = 2 := by decide
  have h3 : (({0} : Finset (Fin 3))ᶜ ∩ ({1, 2} : Finset (Fin 3))ᶜ).card = 0 := by decide
  have h4 : (({1, 2} : Finset (Fin 3))ᶜ).card = 1 := by decide
  simp only [hb, hc, ↓reduceIte, h1, h2, h3, h4] at hle
  norm_num at hle

end Papers.arxiv_2309_02662
