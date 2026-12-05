module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quotient
   quantum-Wajsberg algebras", arXiv:2304.01845, https://arxiv.org/abs/2304.01845. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_01845/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Lattice.Bounded

import Mathlib.Tactic.TFAE

/-!
# Deductive Systems in Quantum-Wajsberg Algebras

Formalization of Section 3 of Lavinia Corina Ciungu, "Quotient quantum-Wajsberg algebras"
(`arXiv:2304.01845`), covering dual-perspective elements, q-filters, p-filters, q-deductive
systems, p-deductive systems, deductive systems, generated q-deductive systems, maximal and
strongly maximal q-deductive systems, commutative q-deductive systems, and the six-element
orthomodular quantum-Wajsberg algebra witness.

## Main declarations

- `DualPerspective`, `dualPerspective_refl`, `dualPerspective_symm`,
  `eq_zero_of_dualPerspective_zero`, `eq_one_of_dualPerspective_one`,
  `dualPerspective_of_imp_eq_one`, `dualPerspective_bCompl_iff`, `dualPerspective_cap_comm`,
  `dualPerspective_cup_comm`: dual-perspective relation $\sim$ and its properties.
- `IsQFilter`, `IsPFilter`, `IsQDeductive`, `DSq`, `IsPDeductive`, `DSp`,
  `isQDeductive_iff_leQ_closed`, `isQDeductive_iff_isQFilter`, `isPDeductive_iff_isPFilter`:
  q- and p-filters, q- and p-deductive systems, and their equivalence.
- `IsDeductive`, `DS`, `IsProper`, `imp_closed_tfae`, `cap_mem_comm_of_isDeductive`,
  `cup_mem_comm_of_isDeductive`, `isQDeductive_of_isDeductive`, `ds_subset_dsq`,
  `isDeductive_tfae`, `isDeductive_iff_isQDeductive_of_isSupComm`, `ds_eq_dsq_of_isSupComm`,
  `isDeductive_iff_isPDeductive`, `ds_eq_dsp`, `IsBESubalgebra`, `isBESubalgebra_of_isDeductive`:
  deductive systems, characterizations, and subalgebra closure.
- `SixElemOMLQW`, `SixElemOMLQW.instQuantumWajsbergAlgebra`, `dsq_sixElemOMLQW`,
  `ds_sixElemOMLQW`: six-element orthomodular quantum-Wajsberg algebra and its systems.
- `qDeductiveSpan`, `qDeductivePrincipal`, `qDeductiveAdjoin`, `mem_qDeductiveSpan_iff`,
  `mem_qDeductiveSpan_iff_of_nonempty`, `mem_qDeductivePrincipal_iff`,
  `mem_qDeductiveAdjoin_iff`: generated q-deductive systems $[Y)$, $[x)$, and $F_x$.
- `IsMaximalQDeductive`, `IsStronglyMaximalQDeductive`, `IsMaximalDeductive`,
  `isMaximalQDeductive_iff_ne_univ_and_exists_odot_eq_zero`,
  `isMaximalQDeductive_iff_exists_odot_eq_zero`, `eq_self_or_univ_of_isStronglyMaximalQDeductive`,
  `isMaximalQDeductive_of_isStronglyMaximalQDeductive`,
  `isStronglyMaximalQDeductive_of_isMaximalQDeductive`,
  `isStronglyMaximalQDeductive_of_isMaximalQDeductive_of_isSupComm`,
  `isMaximalQDeductive_a_one_sixElemOMLQW`, `not_isStronglyMaximalQDeductive_a_one_sixElemOMLQW`,
  `isMaximalDeductive_singleton_one_sixElemOMLQW`,
  `not_isStronglyMaximalQDeductive_singleton_one_sixElemOMLQW`, `IsCommutativeQDeductive`,
  `isCommutativeQDeductive_of_quantumWajsberg`: maximality, strong maximality, and commutativity.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`arXiv:2304.01845`,
lines 395–694): `\label{fqbe-10}`–`\label{fqbe-170}` and lines 621–631.

## Formalization notes

1. In `arXiv:2304.01845`, Definition `\label{fqbe-20-10}` (lines 444 and 446), conditions
   $(pf_2)$ and $(pf_3)$ print $x \oplus y \in X$ and $x \Cup y \in X$ instead of $\in F$.
   Remark `\label{fqbe-40-20}` uses $\in F$, and `qFilter_literal_typo_counterexample_bool`
   verifies on `Bool` that $\{\mathrm{false}\}$ satisfies the literal $\in X$ wording without
   being a q-deductive system.
2. In `arXiv:2304.01845`, line 626 prints the $n \ge 1$ product formula for $[Y)$ without
   excluding $Y = \emptyset$; `qDeductiveSpan_empty_nonempty_counterexample` verifies that
   $1 \in [\emptyset)$ on `Bool` whereas no $n \ge 1$ product of elements of $\emptyset$ exists.
   `mem_qDeductiveSpan_iff` holds unconditionally via lists (empty product $1$), while
   `mem_qDeductiveSpan_iff_of_nonempty` matches $n \ge 1$ under `Y.Nonempty`.
3. In `arXiv:2304.01845`, Definition `\label{fqbe-110}`(1) requires maximality to be proper
   ($F \neq X$), whereas `(2)` (strongly maximal) and Proposition `\label{fqbe-120}`(b) quantify
   over $x \notin F$ without excluding $F = X$. Thus $F = X$ vacuously satisfies strong
   maximality and Proposition `\label{fqbe-120}`(b) while failing maximality
   (`univ_not_isMaximalQDeductive_and_cond_b_sixElemOMLQW`,
   `univ_isStronglyMaximalQDeductive_and_not_isMaximalQDeductive_sixElemOMLQW`). Both statements
   hold once properness ($F \neq X$) is included.
-/

@[expose] public section

namespace Papers.arxiv_2304_01845

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Private Arithmetic and Order Helpers -/

section PrivateHelpers

private lemma bCompl_cap_imp_bCompl_cap_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    imp (bCompl (cap x y)) (bCompl (cap y x)) = 1 := by
  rw [bCompl_cap y x, cup_def, imp_left_comm, bCompl_imp_bCompl, bCompl_imp_bCompl,
    imp_cap_left, BEAlgebra.imp_self]

private lemma cap_imp_cap_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    imp (cap x y) (cap y x) = 1 := by
  rw [← bCompl_imp_bCompl]
  exact bCompl_cap_imp_bCompl_cap_comm y x

private lemma bCompl_cup_imp_bCompl_cup_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    imp (bCompl (cup x y)) (bCompl (cup y x)) = 1 := by
  rw [bCompl_cup, bCompl_cup]
  exact cap_imp_cap_comm (bCompl x) (bCompl y)

private lemma cup_imp_cup_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    imp (cup x y) (cup y x) = 1 := by
  rw [← bCompl_imp_bCompl]
  exact bCompl_cup_imp_bCompl_cup_comm y x

private lemma eq_zero_of_le_zero {X : Type*} [InvolutiveBEAlgebra X] {x : X} (h : x ≤ 0) :
    x = 0 := by
  have hb : bCompl x = 1 := by
    rw [bCompl_def]
    exact (le_iff_imp_eq_one x 0).1 h
  exact bCompl_injective (hb.trans bCompl_zero.symm)

private lemma leQ_of_le_of_isSupComm {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) {x y : X} (hxy : x ≤ y) : leQ x y := by
  rw [leQ_iff, cap_eq_bCompl_cup_bCompl, (isSupComm_iff.mp hcomm) (bCompl x) (bCompl y),
    ← cap_eq_bCompl_cup_bCompl]
  exact ((le_iff_cap_eq x y).1 hxy).symm

private lemma odot_leQ_odot {X : Type*} [QuantumWajsbergAlgebra X] {a b c d : X}
    (hab : leQ a b) (hcd : leQ c d) : leQ (odot a c) (odot b d) := by
  have h1 : leQ (odot a c) (odot b c) := odot_leQ_odot_right hab c
  have h2 : leQ (odot b c) (odot b d) := by
    rw [odot_comm b c, odot_comm b d]
    exact odot_leQ_odot_right hcd b
  exact leQ_trans h1 h2

private lemma odot_leQ_left {X : Type*} [QuantumWajsbergAlgebra X] (a b : X) :
    leQ (odot a b) a := by
  have h := bCompl_leQ_bCompl (leQ_imp (bCompl a) b)
  rwa [bCompl_bCompl, ← odot_def, odot_comm] at h

private lemma foldr_odot_append {X : Type*} [InvolutiveBEAlgebra X] (l₁ l₂ : List X) :
    (l₁ ++ l₂).foldr odot 1 = odot (l₁.foldr odot 1) (l₂.foldr odot 1) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, odot_assoc]

end PrivateHelpers

/-! ### Dual-Perspective Elements -/

section DualPerspectiveSection

/-- Two elements $x, y$ of a BE algebra are in *dual-perspective*, denoted $x \sim y$, if there
exists $a \in X$ such that $x \le a \le x$ and $y \le a \le y$. -/
def DualPerspective {X : Type*} [BEAlgebra X] (x y : X) : Prop :=
  ∃ a : X, x ≤ a ∧ a ≤ x ∧ y ≤ a ∧ a ≤ y

/-- Definitional unfolding of `DualPerspective`. -/
lemma dualPerspective_def {X : Type*} [BEAlgebra X] (x y : X) :
    DualPerspective x y = ∃ a : X, x ≤ a ∧ a ≤ x ∧ y ≤ a ∧ a ≤ y := rfl

/-- Characterization of `DualPerspective`. -/
@[simp, grind =]
lemma dualPerspective_iff {X : Type*} [BEAlgebra X] (x y : X) :
    DualPerspective x y ↔ ∃ a : X, x ≤ a ∧ a ≤ x ∧ y ≤ a ∧ a ≤ y := Iff.rfl

/-- Dual-perspective is reflexive in any BE algebra. -/
lemma dualPerspective_refl {X : Type*} [BEAlgebra X] (x : X) : DualPerspective x x :=
  ⟨x, BEAlgebra.le_refl x, BEAlgebra.le_refl x, BEAlgebra.le_refl x, BEAlgebra.le_refl x⟩

/-- Dual-perspective is symmetric in any BE algebra. -/
lemma dualPerspective_symm {X : Type*} [BEAlgebra X] {x y : X} (h : DualPerspective x y) :
    DualPerspective y x := by
  rcases h with ⟨a, hxa, hax, hya, hay⟩
  exact ⟨a, hya, hay, hxa, hax⟩

/-- If $x \sim 0$ in an involutive BE algebra, then $x = 0$. -/
lemma eq_zero_of_dualPerspective_zero {X : Type*} [InvolutiveBEAlgebra X] {x : X}
    (h : DualPerspective x 0) : x = 0 := by
  rcases h with ⟨a, hxa, _, _, ha0⟩
  rw [eq_zero_of_le_zero ha0] at hxa
  exact eq_zero_of_le_zero hxa

/-- If $x \sim 1$ in a BE algebra, then $x = 1$. -/
lemma eq_one_of_dualPerspective_one {X : Type*} [BEAlgebra X] {x : X}
    (h : DualPerspective x 1) : x = 1 := by
  rcases h with ⟨a, _, hax, h1a, _⟩
  rw [eq_one_of_one_le h1a] at hax
  exact eq_one_of_one_le hax

/-- If $x \to y = 1$ and $y \to x = 1$, then $x \sim y$. -/
lemma dualPerspective_of_imp_eq_one {X : Type*} [BEAlgebra X] {x y : X}
    (hxy : imp x y = 1) (hyx : imp y x = 1) : DualPerspective x y :=
  ⟨y, (le_iff_imp_eq_one x y).2 hxy, (le_iff_imp_eq_one y x).2 hyx,
    BEAlgebra.le_refl y, BEAlgebra.le_refl y⟩

/-- In an involutive BE algebra, $x \sim y$ if and only if $x^* \sim y^*$. -/
lemma dualPerspective_bCompl_iff {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    DualPerspective x y ↔ DualPerspective (bCompl x) (bCompl y) := by
  have himp : ∀ u v : X, u ≤ v → bCompl v ≤ bCompl u := by
    intro u v huv
    rw [le_iff_imp_eq_one, bCompl_imp_bCompl, ← le_iff_imp_eq_one]
    exact huv
  constructor
  · rintro ⟨a, hxa, hax, hya, hay⟩
    exact ⟨bCompl a, himp a x hax, himp x a hxa, himp a y hay, himp y a hya⟩
  · rintro ⟨a, hxa, hax, hya, hay⟩
    refine ⟨bCompl a, ?_, ?_, ?_, ?_⟩
    · simpa only [bCompl_bCompl] using himp a (bCompl x) hax
    · simpa only [bCompl_bCompl] using himp (bCompl x) a hxa
    · simpa only [bCompl_bCompl] using himp a (bCompl y) hay
    · simpa only [bCompl_bCompl] using himp (bCompl y) a hya

/-- In any quantum-Wajsberg algebra, $(x \Cap y) \sim (y \Cap x)$. -/
lemma dualPerspective_cap_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    DualPerspective (cap x y) (cap y x) :=
  dualPerspective_of_imp_eq_one (cap_imp_cap_comm x y) (cap_imp_cap_comm y x)

/-- In any quantum-Wajsberg algebra, $(x \Cup y) \sim (y \Cup x)$. -/
lemma dualPerspective_cup_comm {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    DualPerspective (cup x y) (cup y x) :=
  dualPerspective_of_imp_eq_one (cup_imp_cup_comm x y) (cup_imp_cup_comm y x)

end DualPerspectiveSection

/-! ### Q-Filters, P-Filters, Q-Deductive Systems, and P-Deductive Systems -/

section FiltersAndQDeductiveSystems

/-- A *q-filter* of a left-quantum-MV algebra is a nonempty subset $F \subseteq X$ closed under
$\odot$ and satisfying $x \in F, y \in X \implies x \oplus y \in F$. -/
def IsQFilter {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) : Prop :=
  F.Nonempty ∧
    (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → LeftMBEAlgebra.mOdot x y ∈ F) ∧
    (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, LeftMBEAlgebra.mOplus x y ∈ F)

/-- Definitional unfolding of `IsQFilter`. -/
lemma isQFilter_def {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) :
    IsQFilter F =
      (F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → LeftMBEAlgebra.mOdot x y ∈ F) ∧
        (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, LeftMBEAlgebra.mOplus x y ∈ F)) := rfl

/-- Characterization of `IsQFilter`. -/
@[simp, grind =]
lemma isQFilter_iff {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) :
    IsQFilter F ↔
      F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → LeftMBEAlgebra.mOdot x y ∈ F) ∧
        (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, LeftMBEAlgebra.mOplus x y ∈ F) := Iff.rfl

/-- A *p-filter* of a left-quantum-MV algebra is a q-filter $F$ satisfying
$x \in F, y \in X \implies x \sqcup_m y \in F$. -/
def IsPFilter {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) : Prop :=
  IsQFilter F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, InvolutiveLeftMBEAlgebra.mCup x y ∈ F

/-- Definitional unfolding of `IsPFilter`. -/
lemma isPFilter_def {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) :
    IsPFilter F =
      (IsQFilter F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, InvolutiveLeftMBEAlgebra.mCup x y ∈ F) := rfl

/-- Characterization of `IsPFilter`. -/
@[simp, grind =]
lemma isPFilter_iff {X : Type*} [LeftQuantumMVAlgebra X] (F : Set X) :
    IsPFilter F ↔
      IsQFilter F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, InvolutiveLeftMBEAlgebra.mCup x y ∈ F := Iff.rfl

/-- A *q-deductive system* of an involutive BE algebra is a nonempty subset $F \subseteq X$ closed
under $\odot$ and satisfying $x \in F, y \in X \implies y \to x \in F$. -/
def IsQDeductive {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) : Prop :=
  F.Nonempty ∧
    (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
    (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, imp y x ∈ F)

/-- Definitional unfolding of `IsQDeductive`. -/
lemma isQDeductive_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsQDeductive F =
      (F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
        (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, imp y x ∈ F)) := rfl

/-- Characterization of `IsQDeductive`. -/
@[simp, grind =]
lemma isQDeductive_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsQDeductive F ↔
      F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
        (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, imp y x ∈ F) := Iff.rfl

/-- The set $\mathcal{DS}_q(X)$ of all q-deductive systems of $X$. -/
def DSq (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) := {F : Set X | IsQDeductive F}

/-- Definitional unfolding of `DSq`. -/
lemma dsq_def (X : Type*) [InvolutiveBEAlgebra X] : DSq X = {F | IsQDeductive F} := rfl

/-- Membership characterization for `DSq`. -/
@[simp, grind =]
lemma mem_dsq_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    F ∈ DSq X ↔ IsQDeductive F := Iff.rfl

/-- Every q-deductive system contains $1$. -/
lemma one_mem_of_isQDeductive {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) : (1 : X) ∈ F := by
  rcases hF.1 with ⟨x, hx⟩
  have hxx : imp x x ∈ F := hF.2.2 hx x
  rwa [BEAlgebra.imp_self] at hxx

/-- The singleton $\{1\}$ is a q-deductive system. -/
lemma isQDeductive_singleton_one (X : Type*) [InvolutiveBEAlgebra X] :
    IsQDeductive ({(1 : X)} : Set X) := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · intro x y hx hy
    rw [Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy, one_odot]
  · intro x hx y
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, imp_one]

/-- The whole carrier `Set.univ` is a q-deductive system. -/
lemma isQDeductive_univ (X : Type*) [InvolutiveBEAlgebra X] :
    IsQDeductive (Set.univ : Set X) :=
  ⟨⟨1, trivial⟩, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- Any arbitrary intersection of q-deductive systems is a q-deductive system. -/
lemma isQDeductive_sInf {X : Type*} [InvolutiveBEAlgebra X] {S : Set (Set X)}
    (hS : ∀ F ∈ S, IsQDeductive F) : IsQDeductive (sInf S) := by
  refine ⟨⟨1, ?_⟩, ?_, ?_⟩
  · rw [Set.sInf_eq_sInter, Set.mem_sInter]
    exact fun F hF ↦ one_mem_of_isQDeductive (hS F hF)
  · intro x y hx hy
    rw [Set.sInf_eq_sInter, Set.mem_sInter] at hx hy ⊢
    exact fun F hF ↦ (hS F hF).2.1 (hx F hF) (hy F hF)
  · intro x hx y
    rw [Set.sInf_eq_sInter, Set.mem_sInter] at hx ⊢
    exact fun F hF ↦ (hS F hF).2.2 (hx F hF) y

/-- Characterization of q-deductive systems of a quantum-Wajsberg algebra by closure under
$\odot$ and upward closure under $\le_Q$. -/
theorem isQDeductive_iff_leQ_closed {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsQDeductive F ↔
      F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
        (∀ ⦃x y : X⦄, x ∈ F → leQ x y → y ∈ F) := by
  constructor
  · rintro ⟨hne, hodot, himp⟩
    refine ⟨hne, hodot, fun x y hx hxy ↦ ?_⟩
    rw [cup_eq_left_of_leQ hxy, cup_def]
    exact himp hx (imp y x)
  · rintro ⟨hne, hodot, hleQ⟩
    exact ⟨hne, hodot, fun x hx y ↦ hleQ hx (leQ_imp x y)⟩

/-- A q-deductive system of a quantum-Wajsberg algebra is upward closed with respect to $\le_Q$. -/
lemma leQ_mem_of_isQDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsQDeductive F) {x y : X} (hx : x ∈ F) (hxy : leQ x y) : y ∈ F :=
  ((isQDeductive_iff_leQ_closed F).1 hF).2.2 hx hxy

/-- If a q-deductive system of a quantum-Wajsberg algebra contains $0$, then it equals
`Set.univ`. -/
lemma eq_univ_of_zero_mem_of_isQDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsQDeductive F) (h0 : (0 : X) ∈ F) : F = Set.univ :=
  Set.eq_univ_iff_forall.2 fun y ↦ leQ_mem_of_isQDeductive hF h0 (zero_leQ y)

/-- Every q-deductive system is closed under powers $x^n$ with respect to $\odot$. -/
lemma odotPow_mem_of_isQDeductive {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) {x : X} (hx : x ∈ F) (n : ℕ) : odotPow x n ∈ F := by
  induction n with
  | zero => rw [odotPow_zero]; exact one_mem_of_isQDeductive hF
  | succ n ih => rw [odotPow_succ]; exact hF.2.1 ih hx

/-- If a q-deductive system of a quantum-Wajsberg algebra contains both $x$ and $x^*$, then it
equals `Set.univ`. -/
lemma eq_univ_of_mem_of_bCompl_mem_of_isQDeductive {X : Type*} [QuantumWajsbergAlgebra X]
    {F : Set X} (hF : IsQDeductive F) {x : X} (hx : x ∈ F) (hxc : bCompl x ∈ F) :
    F = Set.univ :=
  eq_univ_of_zero_mem_of_isQDeductive hF (odot_bCompl_self x ▸ hF.2.1 hx hxc)

/-- A *p-deductive system* is a q-deductive system $F$ satisfying
$x \in F, y \in X \implies x \Cup y \in F$. -/
def IsPDeductive {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) : Prop :=
  IsQDeductive F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, cup x y ∈ F

/-- Definitional unfolding of `IsPDeductive`. -/
lemma isPDeductive_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsPDeductive F = (IsQDeductive F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, cup x y ∈ F) := rfl

/-- Characterization of `IsPDeductive`. -/
@[simp, grind =]
lemma isPDeductive_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsPDeductive F ↔ IsQDeductive F ∧ ∀ ⦃x : X⦄, x ∈ F → ∀ y : X, cup x y ∈ F := Iff.rfl

/-- The set $\mathcal{DS}_p(X)$ of all p-deductive systems of $X$. -/
def DSp (X : Type*) [InvolutiveBEAlgebra X] : Set (Set X) := {F : Set X | IsPDeductive F}

/-- Definitional unfolding of `DSp`. -/
lemma dsp_def (X : Type*) [InvolutiveBEAlgebra X] : DSp X = {F | IsPDeductive F} := rfl

/-- Membership characterization for `DSp`. -/
@[simp, grind =]
lemma mem_dsp_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    F ∈ DSp X ↔ IsPDeductive F := Iff.rfl

/-- In a quantum-Wajsberg algebra, q-deductive systems coincide with q-filters of the induced
left-quantum-MV algebra. -/
theorem isQDeductive_iff_isQFilter {X : Type*} [A : QuantumWajsbergAlgebra X] (F : Set X) :
    IsQDeductive F ↔ @IsQFilter X A.toLeftQuantumMVAlgebra F := by
  let L : LeftQuantumMVAlgebra X := A.toLeftQuantumMVAlgebra
  have hodot : ∀ a b : X, @LeftMBEAlgebra.mOdot X L.toLeftMBEAlgebra a b = odot a b :=
    fun a b ↦ InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra a b
  have hoplus : ∀ a b : X, @LeftMBEAlgebra.mOplus X L.toLeftMBEAlgebra a b = oplus a b :=
    InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra
  constructor
  · rintro ⟨hne, hm, hi⟩
    refine ⟨hne, fun x y hx hy ↦ ?_, fun x hx y ↦ ?_⟩
    · rw [hodot]; exact hm hx hy
    · rw [hoplus, oplus_def, bCompl_imp_comm]; exact hi hx (bCompl y)
  · rintro ⟨hne, hm, hp⟩
    refine ⟨hne, fun x y hx hy ↦ ?_, fun x hx y ↦ ?_⟩
    · rw [← hodot]; exact hm hx hy
    · have hmem := hp hx (bCompl y)
      rwa [hoplus, oplus_def, bCompl_imp_bCompl] at hmem

/-- In a quantum-Wajsberg algebra, p-deductive systems coincide with p-filters of the induced
left-quantum-MV algebra. -/
theorem isPDeductive_iff_isPFilter {X : Type*} [A : QuantumWajsbergAlgebra X] (F : Set X) :
    IsPDeductive F ↔ @IsPFilter X A.toLeftQuantumMVAlgebra F := by
  have hcup : ∀ a b : X,
      @InvolutiveLeftMBEAlgebra.mCup X A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra a b =
        cup a b :=
    InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup A.toInvolutiveBEAlgebra
  constructor
  · rintro ⟨hq, h3⟩
    exact ⟨(isQDeductive_iff_isQFilter F).1 hq, fun x hx y ↦ hcup x y ▸ h3 hx y⟩
  · rintro ⟨hq, h3⟩
    exact ⟨(isQDeductive_iff_isQFilter F).2 hq, fun x hx y ↦ hcup x y ▸ h3 hx y⟩

/-- In a left-quantum-MV algebra, q-filters coincide with q-deductive systems of the induced
quantum-Wajsberg algebra. -/
theorem isQFilter_iff_isQDeductive_toQuantumWajsberg {X : Type*} [L : LeftQuantumMVAlgebra X]
    (F : Set X) :
    IsQFilter F ↔ @IsQDeductive X L.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra F := by
  have h1 := @isQDeductive_iff_isQFilter X L.toQuantumWajsbergAlgebra F
  have heq : L.toQuantumWajsbergAlgebra.toLeftQuantumMVAlgebra = L :=
    (QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra X).right_inv L
  rw [heq] at h1
  exact h1.symm

/-- In a left-quantum-MV algebra, p-filters coincide with p-deductive systems of the induced
quantum-Wajsberg algebra. -/
theorem isPFilter_iff_isPDeductive_toQuantumWajsberg {X : Type*} [L : LeftQuantumMVAlgebra X]
    (F : Set X) :
    IsPFilter F ↔ @IsPDeductive X L.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra F := by
  have h1 := @isPDeductive_iff_isPFilter X L.toQuantumWajsbergAlgebra F
  have heq : L.toQuantumWajsbergAlgebra.toLeftQuantumMVAlgebra = L :=
    (QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra X).right_inv L
  rw [heq] at h1
  exact h1.symm

/-- Counterexample on `Bool` showing that if conditions $(pf_2)$ and $(pf_3)$ required membership
in $X$ (`Set.univ`) instead of $F$, then $\{ \mathrm{false} \}$ would satisfy $(pf_1)$–$(pf_3)$
while failing to be a q-deductive system (or a q-filter). -/
theorem qFilter_literal_typo_counterexample_bool :
    let F : Set Bool := {false}
    F.Nonempty ∧
      (∀ ⦃x y : Bool⦄, x ∈ F → y ∈ F → LeftMBEAlgebra.mOdot x y ∈ F) ∧
      (∀ ⦃x : Bool⦄, x ∈ F → ∀ y : Bool, LeftMBEAlgebra.mOplus x y ∈ (Set.univ : Set Bool)) ∧
      (∀ ⦃x : Bool⦄, x ∈ F → ∀ y : Bool,
        InvolutiveLeftMBEAlgebra.mCup x y ∈ (Set.univ : Set Bool)) ∧
      ¬ IsQFilter F ∧ ¬ IsQDeductive F := by
  refine ⟨⟨false, rfl⟩, ?_, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, ?_, ?_⟩
  · intro x y hx hy
    rw [Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy]; rfl
  · intro hqf
    have hmem : LeftMBEAlgebra.mOplus false true ∈ ({false} : Set Bool) := hqf.2.2 rfl true
    have heval : LeftMBEAlgebra.mOplus false true = true := by decide
    rw [heval, Set.mem_singleton_iff] at hmem
    exact Bool.false_ne_true hmem.symm
  · intro hqd
    have h1 : (true : Bool) ∈ ({false} : Set Bool) := one_mem_of_isQDeductive hqd
    rw [Set.mem_singleton_iff] at h1
    exact Bool.false_ne_true h1.symm

/-- Positive witness on `Bool`: `{1}` is a proper q-filter of the left-quantum-MV algebra
`Bool`. -/
theorem isQFilter_singleton_one_bool :
    IsQFilter ({(1 : Bool)} : Set Bool) := by
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · intro x y hx hy
    rw [Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy]; rfl
  · intro x hx y
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx]
    cases y <;> decide

/-- Positive witness on `Bool`: `{1}` is a proper p-filter of the left-quantum-MV algebra
`Bool`. -/
theorem isPFilter_singleton_one_bool :
    IsPFilter ({(1 : Bool)} : Set Bool) := by
  refine ⟨isQFilter_singleton_one_bool, fun x hx y ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx ⊢
  rw [hx]
  cases y <;> decide

end FiltersAndQDeductiveSystems

/-! ### Deductive Systems and Equivalent Characterizations -/

section DeductiveSystemsSection

/-- A *deductive system* of a BE algebra is a subset $F \subseteq X$ containing $1$ and closed
under modus ponens: $x \in F$ and $x \to y \in F$ imply $y \in F$. -/
def IsDeductive {X : Type*} [BEAlgebra X] (F : Set X) : Prop :=
  (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F

/-- Definitional unfolding of `IsDeductive`. -/
lemma isDeductive_def {X : Type*} [BEAlgebra X] (F : Set X) :
    IsDeductive F = ((1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F) := rfl

/-- Characterization of `IsDeductive`. -/
@[simp, grind =]
lemma isDeductive_iff {X : Type*} [BEAlgebra X] (F : Set X) :
    IsDeductive F ↔ (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F := Iff.rfl

/-- The set $\mathcal{DS}(X)$ of all deductive systems of $X$. -/
def DS (X : Type*) [BEAlgebra X] : Set (Set X) := {F : Set X | IsDeductive F}

/-- Definitional unfolding of `DS`. -/
lemma ds_def (X : Type*) [BEAlgebra X] : DS X = {F | IsDeductive F} := rfl

/-- Membership characterization for `DS`. -/
@[simp, grind =]
lemma mem_ds_iff {X : Type*} [BEAlgebra X] (F : Set X) : F ∈ DS X ↔ IsDeductive F := Iff.rfl

/-- A subset $F \subseteq X$ is *proper* if $F \neq X$. -/
def IsProper {X : Type*} (F : Set X) : Prop := F ≠ Set.univ

/-- Definitional unfolding of `IsProper`. -/
lemma isProper_def {X : Type*} (F : Set X) : IsProper F = (F ≠ Set.univ) := rfl

/-- Characterization of `IsProper`. -/
@[simp, grind =]
lemma isProper_iff {X : Type*} (F : Set X) : IsProper F ↔ F ≠ Set.univ := Iff.rfl

/-- The singleton $\{1\}$ is a deductive system of any BE algebra. -/
lemma isDeductive_singleton_one (X : Type*) [BEAlgebra X] :
    IsDeductive ({(1 : X)} : Set X) := by
  refine ⟨rfl, fun x y hx hxy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx hxy ⊢
  rwa [hx, one_imp] at hxy

/-- $\{1\} \in \mathcal{DS}(X)$. -/
lemma singleton_one_mem_ds (X : Type*) [BEAlgebra X] :
    ({(1 : X)} : Set X) ∈ DS X := isDeductive_singleton_one X

/-- `Set.univ` is a deductive system of any BE algebra. -/
lemma isDeductive_univ (X : Type*) [BEAlgebra X] :
    IsDeductive (Set.univ : Set X) := ⟨trivial, fun _ _ _ _ ↦ trivial⟩

/-- `Set.univ ∈ DS X`. -/
lemma univ_mem_ds (X : Type*) [BEAlgebra X] :
    (Set.univ : Set X) ∈ DS X := isDeductive_univ X

/-- Equivalence of the three modus-ponens closure conditions in a quantum-Wajsberg algebra. -/
theorem imp_closed_tfae {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    List.TFAE
      [ ∀ ⦃x y : X⦄, x ∈ F → imp x y ∈ F → y ∈ F,
        ∀ ⦃x y : X⦄, x ∈ F → imp x (cap x y) ∈ F → y ∈ F,
        ∀ ⦃x y : X⦄, x ∈ F → imp x (cap y x) ∈ F → y ∈ F ] := by
  tfae_have 1 ↔ 2 := by simp only [imp_cap_left]
  tfae_have 1 ↔ 3 := by simp only [imp_cap_right]
  tfae_finish

/-- Characterization of deductive systems using $x \to (x \Cap y) \in F$. -/
lemma isDeductive_iff_cap_left {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsDeductive F ↔ (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x (cap x y) ∈ F → y ∈ F :=
  and_congr_right fun _ ↦ (imp_closed_tfae F).out 1 2

/-- Characterization of deductive systems using $x \to (y \Cap x) \in F$. -/
lemma isDeductive_iff_cap_right {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsDeductive F ↔ (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → imp x (cap y x) ∈ F → y ∈ F :=
  and_congr_right fun _ ↦ (imp_closed_tfae F).out 1 3

/-- For a deductive system $F$, $x \Cap y \in F \iff y \Cap x \in F$. -/
lemma cap_mem_comm_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x y : X) : cap x y ∈ F ↔ cap y x ∈ F :=
  ⟨fun h ↦ hF.2 h ((cap_imp_cap_comm x y).symm ▸ hF.1),
   fun h ↦ hF.2 h ((cap_imp_cap_comm y x).symm ▸ hF.1)⟩

/-- For a deductive system $F$, $x \Cup y \in F \iff y \Cup x \in F$. -/
lemma cup_mem_comm_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x y : X) : cup x y ∈ F ↔ cup y x ∈ F :=
  ⟨fun h ↦ hF.2 h ((cup_imp_cup_comm x y).symm ▸ hF.1),
   fun h ↦ hF.2 h ((cup_imp_cup_comm y x).symm ▸ hF.1)⟩

/-- Every deductive system of a quantum-Wajsberg algebra is a q-deductive system. -/
theorem isQDeductive_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) : IsQDeductive F := by
  refine ⟨⟨1, hF.1⟩, ?_, fun x hx y ↦ hF.2 hx ((imp_imp_self x y).symm ▸ hF.1)⟩
  intro x y hx hy
  have h1 : imp x (imp y (odot x y)) = 1 := by
    rw [imp_imp_eq_odot_imp, BEAlgebra.imp_self]
  exact hF.2 hy (hF.2 hx (h1.symm ▸ hF.1))

/-- $\mathcal{DS}(X) \subseteq \mathcal{DS}_q(X)$ in any quantum-Wajsberg algebra. -/
theorem ds_subset_dsq (X : Type*) [QuantumWajsbergAlgebra X] : DS X ⊆ DSq X :=
  fun _ hF ↦ isQDeductive_of_isDeductive hF

/-- Four-way equivalence characterizing deductive systems of a quantum-Wajsberg algebra. -/
theorem isDeductive_tfae {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    List.TFAE
      [ IsDeductive F,
        F.Nonempty ∧
          (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
          (∀ ⦃x y : X⦄, x ∈ F → x ≤ y → y ∈ F),
        F.Nonempty ∧
          (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
          (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, cup x y ∈ F),
        IsQDeductive F ∧ (∀ ⦃x y : X⦄, x ∈ F → DualPerspective x y → y ∈ F) ] := by
  tfae_have 1 → 2 := fun hF ↦
    ⟨⟨1, hF.1⟩, (isQDeductive_of_isDeductive hF).2.1,
      fun x y hx hxy ↦ hF.2 hx (((le_iff_imp_eq_one x y).1 hxy).symm ▸ hF.1)⟩
  tfae_have 2 → 1 := by
    rintro ⟨⟨x₀, hx₀⟩, hodot, hle⟩
    exact ⟨hle hx₀ (le_one x₀), fun x y hx hxy ↦ hle (hodot hxy hx) (imp_odot_le x y)⟩
  tfae_have 2 → 3 := fun ⟨hne, hodot, hle⟩ ↦ ⟨hne, hodot, fun x hx y ↦ hle hx (le_cup x y)⟩
  tfae_have 3 → 2 := by
    rintro ⟨hne, hodot, hcup⟩
    refine ⟨hne, hodot, fun x y hx hxy ↦ ?_⟩
    rw [← cup_eq_right_of_le hxy]
    exact hcup hx y
  tfae_have 1 → 4 := by
    intro hF
    refine ⟨isQDeductive_of_isDeductive hF, fun x y hx ⟨a, hxa, _, _, hay⟩ ↦ ?_⟩
    have ha : a ∈ F := hF.2 hx (((le_iff_imp_eq_one x a).1 hxa).symm ▸ hF.1)
    exact hF.2 ha (((le_iff_imp_eq_one a y).1 hay).symm ▸ hF.1)
  tfae_have 4 → 3 := by
    rintro ⟨hq, hdp⟩
    refine ⟨hq.1, hq.2.1, fun x hx y ↦ ?_⟩
    exact hdp (leQ_mem_of_isQDeductive hq hx (right_leQ_cup y x)) (dualPerspective_cup_comm y x)
  tfae_finish

/-- Deductive systems are nonempty subsets closed under $\odot$ and upward closed under $\le$. -/
theorem isDeductive_iff_odot_and_le {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsDeductive F ↔
      F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
        (∀ ⦃x y : X⦄, x ∈ F → x ≤ y → y ∈ F) :=
  (isDeductive_tfae F).out 1 2

/-- Deductive systems are nonempty subsets closed under $\odot$ and
$x \in F \implies x \Cup y \in F$. -/
theorem isDeductive_iff_odot_and_cup {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsDeductive F ↔
      F.Nonempty ∧
        (∀ ⦃x y : X⦄, x ∈ F → y ∈ F → odot x y ∈ F) ∧
        (∀ ⦃x : X⦄, x ∈ F → ∀ y : X, cup x y ∈ F) :=
  (isDeductive_tfae F).out 1 3

/-- Deductive systems are q-deductive systems closed under dual-perspective. -/
theorem isDeductive_iff_isQDeductive_and_dualPerspective {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) :
    IsDeductive F ↔
      IsQDeductive F ∧ (∀ ⦃x y : X⦄, x ∈ F → DualPerspective x y → y ∈ F) :=
  (isDeductive_tfae F).out 1 4

/-- A deductive system of a quantum-Wajsberg algebra is closed under $\odot$. -/
lemma odot_mem_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) {x y : X} (hx : x ∈ F) (hy : y ∈ F) : odot x y ∈ F :=
  ((isDeductive_iff_odot_and_le F).1 hF).2.1 hx hy

/-- A deductive system of a quantum-Wajsberg algebra is upward closed with respect to $\le$. -/
lemma le_mem_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) {x y : X} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
  ((isDeductive_iff_odot_and_le F).1 hF).2.2 hx hxy

/-- If $F$ is a deductive system and $x \in F$, then $x \Cup y \in F$ for all $y \in X$. -/
lemma cup_mem_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) {x : X} (hx : x ∈ F) (y : X) : cup x y ∈ F :=
  ((isDeductive_iff_odot_and_cup F).1 hF).2.2 hx y

/-- A deductive system of a quantum-Wajsberg algebra is closed under dual-perspective. -/
lemma dualPerspective_mem_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) {x y : X} (hx : x ∈ F) (hxy : DualPerspective x y) : y ∈ F :=
  ((isDeductive_iff_isQDeductive_and_dualPerspective F).1 hF).2 hx hxy

/-- In a commutative quantum-Wajsberg algebra, deductive systems coincide with q-deductive
systems. -/
theorem isDeductive_iff_isQDeductive_of_isSupComm {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) (F : Set X) : IsDeductive F ↔ IsQDeductive F := by
  refine ⟨isQDeductive_of_isDeductive, fun hF ↦ ?_⟩
  rw [isDeductive_iff_odot_and_le]
  exact ⟨hF.1, hF.2.1, fun x y hx hxy ↦
    leQ_mem_of_isQDeductive hF hx (leQ_of_le_of_isSupComm hcomm hxy)⟩

/-- In a commutative quantum-Wajsberg algebra, $\mathcal{DS}(X) = \mathcal{DS}_q(X)$. -/
theorem ds_eq_dsq_of_isSupComm {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) : DS X = DSq X :=
  Set.ext fun F ↦ isDeductive_iff_isQDeductive_of_isSupComm hcomm F

/-- In any quantum-Wajsberg algebra, deductive systems coincide with p-deductive systems. -/
theorem isDeductive_iff_isPDeductive {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) :
    IsDeductive F ↔ IsPDeductive F := by
  constructor
  · intro hF
    exact ⟨isQDeductive_of_isDeductive hF, ((isDeductive_iff_odot_and_cup F).1 hF).2.2⟩
  · rintro ⟨hq, hcup⟩
    rw [isDeductive_iff_odot_and_cup]
    exact ⟨hq.1, hq.2.1, hcup⟩

/-- In any quantum-Wajsberg algebra, $\mathcal{DS}(X) = \mathcal{DS}_p(X)$. -/
theorem ds_eq_dsp (X : Type*) [QuantumWajsbergAlgebra X] : DS X = DSp X :=
  Set.ext fun F ↦ isDeductive_iff_isPDeductive F

/-- A subset $F$ of a BE algebra is a *BE-subalgebra* if $1 \in F$ and $F$ is closed under
$\to$. -/
def IsBESubalgebra {X : Type*} [BEAlgebra X] (F : Set X) : Prop :=
  (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → y ∈ F → imp x y ∈ F

/-- Definitional unfolding of `IsBESubalgebra`. -/
lemma isBESubalgebra_def {X : Type*} [BEAlgebra X] (F : Set X) :
    IsBESubalgebra F = ((1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → y ∈ F → imp x y ∈ F) := rfl

/-- Characterization of `IsBESubalgebra`. -/
@[simp, grind =]
lemma isBESubalgebra_iff {X : Type*} [BEAlgebra X] (F : Set X) :
    IsBESubalgebra F ↔ (1 : X) ∈ F ∧ ∀ ⦃x y : X⦄, x ∈ F → y ∈ F → imp x y ∈ F := Iff.rfl

/-- Every q-deductive system is a BE-subalgebra with respect to $(\to, 1)$. -/
lemma isBESubalgebra_of_isQDeductive {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) : IsBESubalgebra F :=
  ⟨one_mem_of_isQDeductive hF, fun x _ _ hy ↦ hF.2.2 hy x⟩

/-- Every deductive system of a quantum-Wajsberg algebra is a BE-subalgebra with respect to
$(\to, 1)$. -/
lemma isBESubalgebra_of_isDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) : IsBESubalgebra F :=
  isBESubalgebra_of_isQDeductive (isQDeductive_of_isDeductive hF)

end DeductiveSystemsSection

/-! ### Six-Element Orthomodular Quantum-Wajsberg Algebra -/

section SixElementExample

/-- Six-element quantum-Wajsberg algebra derived from the six-element orthomodular lattice. -/
inductive SixElemOMLQW : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace SixElemOMLQW

/-- Finite enumeration of all six elements of `SixElemOMLQW`. -/
instance instFintype : Fintype SixElemOMLQW where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- `SixElemOMLQW` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial SixElemOMLQW := ⟨⟨.zero, .one, by decide⟩⟩

/-- Top element $1$ of `SixElemOMLQW`. -/
instance instOne : One SixElemOMLQW := ⟨.one⟩

/-- Bottom element $0$ of `SixElemOMLQW`. -/
instance instZero : Zero SixElemOMLQW := ⟨.zero⟩

/-- Implication Cayley table of `SixElemOMLQW`. -/
def impTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, _ => .one
  | .one, y => y
  | .a, .zero => .c | .a, .c => .c | .a, _ => .one
  | .b, .zero => .d | .b, .d => .d | .b, _ => .one
  | .c, .zero => .a | .c, .a => .a | .c, _ => .one
  | .d, .zero => .b | .d, .b => .b | .d, _ => .one

/-- Derived meet table of `SixElemOMLQW`. -/
def capTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .c | .b, .d | .c, .a | .d, .b => .zero
  | _, y => y

/-- Order relation $x \le y \iff x \to y = 1$ on `SixElemOMLQW`. -/
instance instLE : LE SixElemOMLQW := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `SixElemOMLQW`. -/
instance instDecidableLE (x y : SixElemOMLQW) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

private lemma impTable_self_all : ∀ x : SixElemOMLQW, impTable x x = .one := by decide
private lemma impTable_one_all : ∀ x : SixElemOMLQW, impTable x .one = .one := by decide
private lemma one_impTable_all : ∀ x : SixElemOMLQW, impTable .one x = x := by decide
private lemma zero_impTable_all : ∀ x : SixElemOMLQW, impTable .zero x = .one := by decide
private lemma bComplTable_bComplTable_all :
    ∀ x : SixElemOMLQW, impTable (impTable x .zero) .zero = x := by decide
private lemma impTable_left_comm_all :
    ∀ x y z : SixElemOMLQW, impTable x (impTable y z) = impTable y (impTable x z) := by decide
private lemma cap_eq_capTable_all :
    ∀ x y : SixElemOMLQW,
      impTable (impTable (impTable (impTable x .zero) (impTable y .zero))
        (impTable y .zero)) .zero = capTable x y := by decide
private lemma impTable_capTable_capTable_all :
    ∀ x y z : SixElemOMLQW,
      impTable x (capTable (capTable x y) (capTable z x)) =
        capTable (impTable x y) (impTable x z) := by decide

/-- `SixElemOMLQW` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra SixElemOMLQW where
  imp := impTable
  imp_self x := by exact impTable_self_all x
  imp_one x := by exact impTable_one_all x
  one_imp x := by exact one_impTable_all x
  imp_left_comm x y z := by exact impTable_left_comm_all x y z
  le_iff_imp_eq_one _ _ := by exact Iff.rfl

/-- `SixElemOMLQW` is a bounded BE algebra. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra SixElemOMLQW where
  zero_le x := by exact zero_impTable_all x

/-- `SixElemOMLQW` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra SixElemOMLQW where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    exact bComplTable_bComplTable_all x

/-- Evaluation of `imp` on `SixElemOMLQW`. -/
@[simp] lemma imp_eq (x y : SixElemOMLQW) : imp x y = impTable x y := rfl

/-- Evaluation of `bCompl` on `SixElemOMLQW`. -/
@[simp] lemma bCompl_eq (x : SixElemOMLQW) : bCompl x = impTable x .zero := by
  rw [bCompl_def]; rfl

/-- Evaluation of `odot` on `SixElemOMLQW`. -/
@[simp] lemma odot_eq (x y : SixElemOMLQW) :
    odot x y = impTable (impTable x (impTable y .zero)) .zero := by
  rw [odot_def, bCompl_eq, bCompl_eq, imp_eq]

/-- Top constant `1` on `SixElemOMLQW`. -/
@[simp] lemma one_eq : (1 : SixElemOMLQW) = .one := rfl

/-- Bottom constant `0` on `SixElemOMLQW`. -/
@[simp] lemma zero_eq : (0 : SixElemOMLQW) = .zero := rfl

/-- Evaluation of `cap` on `SixElemOMLQW` matches `capTable`. -/
@[simp]
lemma cap_eq (x y : SixElemOMLQW) : cap x y = capTable x y := by
  rw [cap_def, bCompl_eq, bCompl_eq, bCompl_eq, imp_eq, imp_eq]
  exact cap_eq_capTable_all x y

/-- `SixElemOMLQW` is a quantum-Wajsberg algebra. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra SixElemOMLQW where
  imp_cap_cap x y z := by
    simp only [cap_eq, imp_eq]
    exact impTable_capTable_capTable_all x y z

private lemma odot_distinct_nonunit_eq_zero :
    ∀ u v : SixElemOMLQW,
      u ≠ .zero → v ≠ .zero → u ≠ .one → v ≠ .one → u ≠ v → odot u v = 0 := by
  simp only [odot_eq, zero_eq]; decide

private lemma isQDeductive_pair_one (u : SixElemOMLQW)
    (hu0 : u ≠ .zero) (hu1 : u ≠ .one) :
    IsQDeductive ({u, 1} : Set SixElemOMLQW) := by
  have hodot : ∀ u' : SixElemOMLQW, u' ≠ .zero → u' ≠ .one →
      ∀ x y : SixElemOMLQW, (x = u' ∨ x = .one) → (y = u' ∨ y = .one) →
        (odot x y = u' ∨ odot x y = .one) := by
    simp only [odot_eq]; decide
  have himp : ∀ u' : SixElemOMLQW, u' ≠ .zero → u' ≠ .one →
      ∀ x y : SixElemOMLQW, (x = u' ∨ x = .one) → (imp y x = u' ∨ imp y x = .one) := by
    simp only [imp_eq]; decide
  refine ⟨⟨1, Or.inr rfl⟩, ?_, ?_⟩
  · intro x y hx hy
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, one_eq] using hodot u hu0 hu1 x y hx hy
  · intro x hx y
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, one_eq] using himp u hu0 hu1 x y hx

private lemma sixElem_odotPow_b (n : ℕ) (hn : 1 ≤ n) : odotPow SixElemOMLQW.b n = .b := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [odotPow_one]
    | succ m =>
      rw [odotPow_succ, ih (by omega), odot_eq]
      decide

private lemma eq_pair_one_of_mem {F : Set SixElemOMLQW} (hF : IsQDeductive F)
    (h0 : (0 : SixElemOMLQW) ∉ F) {u : SixElemOMLQW} (hu : u ∈ F)
    (hu0 : u ≠ .zero) (hu1 : u ≠ .one) : F = {u, 1} := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hx0 : x = .zero
    · exact False.elim (h0 (by rw [zero_eq, ← hx0]; exact hx))
    · by_cases hx1 : x = .one
      · exact Or.inr hx1
      · by_cases hxu : x = u
        · exact Or.inl hxu
        · exact False.elim (h0 (odot_distinct_nonunit_eq_zero u x hu0 hx0 hu1 hx1
            (Ne.symm hxu) ▸ hF.2.1 hu hx))
  · rintro (rfl | rfl)
    · exact hu
    · exact one_mem_of_isQDeductive hF

end SixElemOMLQW

open SixElemOMLQW in
/-- Classification of q-deductive systems of `SixElemOMLQW`. -/
theorem isQDeductive_sixElemOMLQW_iff (F : Set SixElemOMLQW) :
    IsQDeductive F ↔
      F = {1} ∨ F = {.a, 1} ∨ F = {.b, 1} ∨ F = {.c, 1} ∨ F = {.d, 1} ∨ F = Set.univ := by
  constructor
  · intro hF
    by_cases h0 : (0 : SixElemOMLQW) ∈ F
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_of_zero_mem_of_isQDeductive hF h0)))))
    · by_cases ha : SixElemOMLQW.a ∈ F
      · exact Or.inr (Or.inl (eq_pair_one_of_mem hF h0 ha (by decide) (by decide)))
      · by_cases hb : SixElemOMLQW.b ∈ F
        · exact Or.inr (Or.inr (Or.inl (eq_pair_one_of_mem hF h0 hb (by decide) (by decide))))
        · by_cases hc : SixElemOMLQW.c ∈ F
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (eq_pair_one_of_mem hF h0 hc (by decide) (by decide)))))
          · by_cases hd : SixElemOMLQW.d ∈ F
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (eq_pair_one_of_mem hF h0 hd (by decide) (by decide))))))
            · refine Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
              · cases x
                · exact False.elim (h0 hx)
                · exact False.elim (ha hx)
                · exact False.elim (hb hx)
                · exact False.elim (hc hx)
                · exact False.elim (hd hx)
                · rfl
              · rw [Set.mem_singleton_iff] at hx
                rw [hx]
                exact one_mem_of_isQDeductive hF
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isQDeductive_singleton_one SixElemOMLQW
    · exact isQDeductive_pair_one .a (by decide) (by decide)
    · exact isQDeductive_pair_one .b (by decide) (by decide)
    · exact isQDeductive_pair_one .c (by decide) (by decide)
    · exact isQDeductive_pair_one .d (by decide) (by decide)
    · exact isQDeductive_univ SixElemOMLQW

/-- Exact description of $\mathcal{DS}_q(\mathrm{SixElemOMLQW})$. -/
theorem dsq_sixElemOMLQW :
    DSq SixElemOMLQW = { {1}, {.a, 1}, {.b, 1}, {.c, 1}, {.d, 1}, Set.univ } := by
  ext F
  simp only [mem_dsq_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isQDeductive_sixElemOMLQW_iff F

/-- Classification of deductive systems of `SixElemOMLQW`. -/
theorem isDeductive_sixElemOMLQW_iff (F : Set SixElemOMLQW) :
    IsDeductive F ↔ F = {1} ∨ F = Set.univ := by
  constructor
  · intro hF
    rcases (isQDeductive_sixElemOMLQW_iff F).1 (isQDeductive_of_isDeductive hF) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have hb : SixElemOMLQW.b ∈ ({.a, 1} : Set SixElemOMLQW) :=
        le_mem_of_isDeductive hF (Or.inl rfl) (by decide)
      rcases hb with h | h <;> cases h
    · have ha : SixElemOMLQW.a ∈ ({.b, 1} : Set SixElemOMLQW) :=
        le_mem_of_isDeductive hF (Or.inl rfl) (by decide)
      rcases ha with h | h <;> cases h
    · have hb : SixElemOMLQW.b ∈ ({.c, 1} : Set SixElemOMLQW) :=
        le_mem_of_isDeductive hF (Or.inl rfl) (by decide)
      rcases hb with h | h <;> cases h
    · have ha : SixElemOMLQW.a ∈ ({.d, 1} : Set SixElemOMLQW) :=
        le_mem_of_isDeductive hF (Or.inl rfl) (by decide)
      rcases ha with h | h <;> cases h
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isDeductive_singleton_one SixElemOMLQW
    · exact isDeductive_univ SixElemOMLQW

/-- Exact description of $\mathcal{DS}(\mathrm{SixElemOMLQW})$. -/
theorem ds_sixElemOMLQW : DS SixElemOMLQW = { {1}, Set.univ } := by
  ext F
  simp only [mem_ds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isDeductive_sixElemOMLQW_iff F

end SixElementExample

/-! ### Generated Q-Deductive Systems -/

section GeneratedQDeductiveSystems

/-- The *q-deductive system generated by $Y$*, denoted $[Y)$, defined as the intersection of all
q-deductive systems containing $Y$. -/
def qDeductiveSpan {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) : Set X :=
  sInf {F : Set X | IsQDeductive F ∧ Y ⊆ F}

/-- Definitional unfolding of `qDeductiveSpan`. -/
lemma qDeductiveSpan_def {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) :
    qDeductiveSpan Y = sInf {F : Set X | IsQDeductive F ∧ Y ⊆ F} := rfl

/-- Membership characterization for `qDeductiveSpan` via all q-deductive supersets. -/
@[simp, grind =]
lemma mem_qDeductiveSpan_iff_forall {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) (y : X) :
    y ∈ qDeductiveSpan Y ↔ ∀ F : Set X, IsQDeductive F → Y ⊆ F → y ∈ F := by
  rw [qDeductiveSpan_def, Set.sInf_eq_sInter, Set.mem_sInter]
  exact ⟨fun h F hF hYF ↦ h F ⟨hF, hYF⟩, fun h F ⟨hF, hYF⟩ ↦ h F hF hYF⟩

/-- `[Y)` is a q-deductive system. -/
lemma isQDeductive_qDeductiveSpan {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) :
    IsQDeductive (qDeductiveSpan Y) :=
  isQDeductive_sInf fun _ h ↦ h.1

/-- `Y ⊆ [Y)`. -/
lemma subset_qDeductiveSpan {X : Type*} [InvolutiveBEAlgebra X] (Y : Set X) :
    Y ⊆ qDeductiveSpan Y :=
  fun _ hy ↦ (mem_qDeductiveSpan_iff_forall Y _).2 fun _ _ hYF ↦ hYF hy

/-- Minimality of `[Y)`: any q-deductive system containing `Y` contains `[Y)`. -/
lemma qDeductiveSpan_subset_of_isQDeductive {X : Type*} [InvolutiveBEAlgebra X] {Y F : Set X}
    (hF : IsQDeductive F) (hYF : Y ⊆ F) : qDeductiveSpan Y ⊆ F :=
  fun _ hy ↦ (mem_qDeductiveSpan_iff_forall Y _).1 hy F hF hYF

/-- `[F) = F` whenever `F` is a q-deductive system. -/
lemma qDeductiveSpan_eq_self {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) : qDeductiveSpan F = F :=
  Set.Subset.antisymm (qDeductiveSpan_subset_of_isQDeductive hF Set.Subset.rfl)
    (subset_qDeductiveSpan F)

/-- `[∅) = {1}`. -/
lemma qDeductiveSpan_empty (X : Type*) [InvolutiveBEAlgebra X] :
    qDeductiveSpan (∅ : Set X) = {(1 : X)} :=
  Set.Subset.antisymm
    (qDeductiveSpan_subset_of_isQDeductive (isQDeductive_singleton_one X) (Set.empty_subset _))
    (fun _ hx ↦ (Set.mem_singleton_iff.1 hx) ▸
      one_mem_of_isQDeductive (isQDeductive_qDeductiveSpan (∅ : Set X)))

/-- Counterexample showing why the $n \ge 1$ generator formula ($l \neq []$) fails when $Y =
\emptyset$: $1 \in [\emptyset)$ on `Bool`, whereas no nonempty list has all elements in $\emptyset$.
-/
theorem qDeductiveSpan_empty_nonempty_counterexample :
    (1 : Bool) ∈ qDeductiveSpan (∅ : Set Bool) ∧
      ¬ ∃ l : List Bool, l ≠ [] ∧ (∀ z ∈ l, z ∈ (∅ : Set Bool)) ∧
        leQ (l.foldr odot 1) 1 := by
  refine ⟨by rw [qDeductiveSpan_empty]; rfl, ?_⟩
  rintro ⟨l, hl, hmem, _⟩
  cases l with
  | nil => exact hl rfl
  | cons a _ => exact hmem a List.mem_cons_self

/-- Explicit characterization of `[Y)` via finite $\odot$-products of elements of `Y` (including
the empty product $1$). -/
theorem mem_qDeductiveSpan_iff {X : Type*} [QuantumWajsbergAlgebra X] (Y : Set X) (y : X) :
    y ∈ qDeductiveSpan Y ↔
      ∃ l : List X, (∀ z ∈ l, z ∈ Y) ∧ leQ (l.foldr odot 1) y := by
  constructor
  · intro hy
    let G : Set X := {w : X | ∃ l : List X, (∀ z ∈ l, z ∈ Y) ∧ leQ (l.foldr odot 1) w}
    have hG_q : IsQDeductive G := by
      rw [isQDeductive_iff_leQ_closed]
      refine ⟨⟨1, [], fun _ hz ↦ by simp at hz, leQ_refl 1⟩, ?_, ?_⟩
      · rintro a b ⟨l₁, hl₁, ha⟩ ⟨l₂, hl₂, hb⟩
        refine ⟨l₁ ++ l₂, fun z hz ↦ ?_, ?_⟩
        · rcases List.mem_append.1 hz with hz | hz
          · exact hl₁ z hz
          · exact hl₂ z hz
        · rw [foldr_odot_append]; exact odot_leQ_odot ha hb
      · rintro a b ⟨l, hl, ha⟩ hab
        exact ⟨l, hl, leQ_trans ha hab⟩
    have hYG : Y ⊆ G := fun z hz ↦
      ⟨[z], fun w hw ↦ by simp only [List.mem_singleton] at hw; rwa [hw], by simp⟩
    exact qDeductiveSpan_subset_of_isQDeductive hG_q hYG hy
  · rintro ⟨l, hl, hly⟩
    have hfold : l.foldr odot 1 ∈ qDeductiveSpan Y := by
      clear hly y
      induction l with
      | nil => exact one_mem_of_isQDeductive (isQDeductive_qDeductiveSpan Y)
      | cons a t ih =>
        have ha : a ∈ qDeductiveSpan Y := subset_qDeductiveSpan Y (hl a List.mem_cons_self)
        have ht : t.foldr odot 1 ∈ qDeductiveSpan Y :=
          ih fun z hz ↦ hl z (List.mem_cons_of_mem a hz)
        exact (isQDeductive_qDeductiveSpan Y).2.1 ha ht
    exact leQ_mem_of_isQDeductive (isQDeductive_qDeductiveSpan Y) hfold hly

/-- When $Y$ is nonempty, $[Y)$ consists of elements $\ge_Q$ a nonempty finite $\odot$-product of
elements of $Y$. -/
theorem mem_qDeductiveSpan_iff_of_nonempty {X : Type*} [QuantumWajsbergAlgebra X] {Y : Set X}
    (hY : Y.Nonempty) (y : X) :
    y ∈ qDeductiveSpan Y ↔
      ∃ l : List X, l ≠ [] ∧ (∀ z ∈ l, z ∈ Y) ∧ leQ (l.foldr odot 1) y := by
  rw [mem_qDeductiveSpan_iff]
  constructor
  · rintro ⟨l, hl, hly⟩
    cases l with
    | nil =>
      rcases hY with ⟨z₀, hz₀⟩
      have h1 : y = 1 := leQ_antisymm (leQ_one y) hly
      refine ⟨[z₀], List.cons_ne_nil _ _, fun z hz ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at hz; rwa [hz]
      · simp only [List.foldr_cons, List.foldr_nil, odot_one, h1, leQ_one]
    | cons a t => exact ⟨a :: t, List.cons_ne_nil _ _, hl, hly⟩
  · rintro ⟨l, _, hl, hly⟩; exact ⟨l, hl, hly⟩

/-- The *principal q-deductive system* $[x) := [\{x\})$ generated by $x \in X$. -/
def qDeductivePrincipal {X : Type*} [InvolutiveBEAlgebra X] (x : X) : Set X :=
  qDeductiveSpan {x}

/-- Definitional unfolding of `qDeductivePrincipal`. -/
lemma qDeductivePrincipal_def {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    qDeductivePrincipal x = qDeductiveSpan {x} := rfl

/-- Characterization of the principal q-deductive system $[x) = \{y \mid \exists n \ge 1,\,
x^n \le_Q y\}$. -/
@[simp, grind =]
theorem mem_qDeductivePrincipal_iff {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    y ∈ qDeductivePrincipal x ↔ ∃ n : ℕ, 1 ≤ n ∧ leQ (odotPow x n) y := by
  constructor
  · intro hy
    let G : Set X := {w : X | ∃ n : ℕ, 1 ≤ n ∧ leQ (odotPow x n) w}
    have hG_q : IsQDeductive G := by
      rw [isQDeductive_iff_leQ_closed]
      refine ⟨⟨x, 1, le_rfl, by rw [odotPow_one]; exact leQ_refl x⟩, ?_, ?_⟩
      · rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        refine ⟨n + m, by omega, ?_⟩
        rw [odotPow_add]
        exact odot_leQ_odot ha hb
      · rintro a b ⟨n, hn, ha⟩ hab
        exact ⟨n, hn, leQ_trans ha hab⟩
    have hxG : ({x} : Set X) ⊆ G := fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨1, le_rfl, by rw [odotPow_one]; exact leQ_refl x⟩
    exact qDeductiveSpan_subset_of_isQDeductive hG_q hxG hy
  · rintro ⟨n, _, hn⟩
    have hx : x ∈ qDeductivePrincipal x := subset_qDeductiveSpan {x} rfl
    have hpow : odotPow x n ∈ qDeductivePrincipal x :=
      odotPow_mem_of_isQDeductive (isQDeductive_qDeductiveSpan {x}) hx n
    exact leQ_mem_of_isQDeductive (isQDeductive_qDeductiveSpan {x}) hpow hn

/-- The q-deductive system $F_x := [F \cup \{x\})$ obtained by adjoining $x$ to $F$. -/
def qDeductiveAdjoin {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x : X) : Set X :=
  qDeductiveSpan (F ∪ {x})

/-- Definitional unfolding of `qDeductiveAdjoin`. -/
lemma qDeductiveAdjoin_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x : X) :
    qDeductiveAdjoin F x = qDeductiveSpan (F ∪ {x}) := rfl

/-- Membership characterization for $F_x$ via q-deductive supersets containing $F$ and $x$. -/
lemma mem_qDeductiveAdjoin_iff_forall {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x y : X) :
    y ∈ qDeductiveAdjoin F x ↔ ∀ G : Set X, IsQDeductive G → F ⊆ G → x ∈ G → y ∈ G := by
  rw [qDeductiveAdjoin_def, mem_qDeductiveSpan_iff_forall]
  exact ⟨fun h G hG hFG hxG ↦ h G hG (Set.union_subset hFG (Set.singleton_subset_iff.2 hxG)),
    fun h G hG hU ↦ h G hG (Set.subset_union_left.trans hU) (hU (Or.inr rfl))⟩

/-- Explicit characterization of $F_x = [F \cup \{x\})$ for a q-deductive system $F$:
$y \in F_x \iff \exists n \ge 1,\, \exists f \in F,\, f \odot x^n \le_Q y$. -/
theorem mem_qDeductiveAdjoin_iff {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsQDeductive F) (x y : X) :
    y ∈ qDeductiveAdjoin F x ↔ ∃ n : ℕ, 1 ≤ n ∧ ∃ f ∈ F, leQ (odot f (odotPow x n)) y := by
  constructor
  · intro hy
    let G : Set X := {w : X | ∃ n : ℕ, 1 ≤ n ∧ ∃ f ∈ F, leQ (odot f (odotPow x n)) w}
    have hFG : F ⊆ G := fun f hf ↦
      ⟨1, le_rfl, f, hf, by rw [odotPow_one]; exact odot_leQ_left f x⟩
    have hxG : x ∈ G :=
      ⟨1, le_rfl, 1, one_mem_of_isQDeductive hF,
        by rw [odotPow_one, one_odot]; exact leQ_refl x⟩
    have hG_q : IsQDeductive G := by
      rw [isQDeductive_iff_leQ_closed]
      refine ⟨⟨x, hxG⟩, ?_, ?_⟩
      · rintro a b ⟨n, hn, f₁, hf₁, ha⟩ ⟨m, hm, f₂, hf₂, hb⟩
        refine ⟨n + m, by omega, odot f₁ f₂, hF.2.1 hf₁ hf₂, ?_⟩
        have hperm :
            odot (odot f₁ f₂) (odotPow x (n + m)) =
              odot (odot f₁ (odotPow x n)) (odot f₂ (odotPow x m)) := by
          rw [odotPow_add]
          simp only [odot_assoc]
          congr 1
          rw [← odot_assoc f₂, odot_comm f₂ (odotPow x n), odot_assoc]
        rw [hperm]
        exact odot_leQ_odot ha hb
      · rintro a b ⟨n, hn, f, hf, ha⟩ hab
        exact ⟨n, hn, f, hf, leQ_trans ha hab⟩
    exact qDeductiveSpan_subset_of_isQDeductive hG_q
      (Set.union_subset hFG (Set.singleton_subset_iff.2 hxG)) hy
  · rintro ⟨n, _, f, hf, hle⟩
    have hG := isQDeductive_qDeductiveSpan (F ∪ {x})
    have hfG : f ∈ qDeductiveAdjoin F x := subset_qDeductiveSpan (F ∪ {x}) (Or.inl hf)
    have hxG : x ∈ qDeductiveAdjoin F x := subset_qDeductiveSpan (F ∪ {x}) (Or.inr rfl)
    exact leQ_mem_of_isQDeductive hG
      (hG.2.1 hfG (odotPow_mem_of_isQDeductive hG hxG n)) hle

/-- If $x \in F$ and $F$ is a q-deductive system, then $F_x = F$. -/
lemma qDeductiveAdjoin_eq_self {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) {x : X} (hx : x ∈ F) : qDeductiveAdjoin F x = F := by
  rw [qDeductiveAdjoin_def, Set.union_singleton, Set.insert_eq_of_mem hx]
  exact qDeductiveSpan_eq_self hF

end GeneratedQDeductiveSystems

/-! ### Maximal, Strongly Maximal, and Commutative Q-Deductive Systems -/

section MaximalAndCommutative

/-- A q-deductive system $F$ is *maximal* if it is proper ($F \neq X$) and is not contained in
any strictly larger proper q-deductive system. -/
def IsMaximalQDeductive {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) : Prop :=
  IsQDeductive F ∧ F ≠ Set.univ ∧ ∀ ⦃G : Set X⦄, IsQDeductive G → G ≠ Set.univ → F ⊆ G → G = F

/-- Definitional unfolding of `IsMaximalQDeductive`. -/
lemma isMaximalQDeductive_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsMaximalQDeductive F =
      (IsQDeductive F ∧ F ≠ Set.univ ∧
        ∀ ⦃G : Set X⦄, IsQDeductive G → G ≠ Set.univ → F ⊆ G → G = F) := rfl

/-- Characterization of `IsMaximalQDeductive`. -/
@[simp, grind =]
lemma isMaximalQDeductive_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsMaximalQDeductive F ↔
      IsQDeductive F ∧ F ≠ Set.univ ∧
        ∀ ⦃G : Set X⦄, IsQDeductive G → G ≠ Set.univ → F ⊆ G → G = F := Iff.rfl

/-- A q-deductive system $F$ is *strongly maximal* if for every $x \notin F$ there exists
$n \ge 1$ such that $(x^n)^* \in F$. -/
def IsStronglyMaximalQDeductive {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) : Prop :=
  IsQDeductive F ∧ ∀ x : X, x ∉ F → ∃ n : ℕ, 1 ≤ n ∧ bCompl (odotPow x n) ∈ F

/-- Definitional unfolding of `IsStronglyMaximalQDeductive`. -/
lemma isStronglyMaximalQDeductive_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsStronglyMaximalQDeductive F =
      (IsQDeductive F ∧ ∀ x : X, x ∉ F → ∃ n : ℕ, 1 ≤ n ∧ bCompl (odotPow x n) ∈ F) := rfl

/-- Characterization of `IsStronglyMaximalQDeductive`. -/
@[simp, grind =]
lemma isStronglyMaximalQDeductive_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) :
    IsStronglyMaximalQDeductive F ↔
      IsQDeductive F ∧ ∀ x : X, x ∉ F → ∃ n : ℕ, 1 ≤ n ∧ bCompl (odotPow x n) ∈ F := Iff.rfl

/-- Unconditional characterization of maximal q-deductive systems in a quantum-Wajsberg
algebra: $F$ is maximal iff it is proper and for every $x \notin F$ there exist $f \in F$ and
$n \ge 1$ with $f \odot x^n = 0$. -/
theorem isMaximalQDeductive_iff_ne_univ_and_exists_odot_eq_zero {X : Type*}
    [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsQDeductive F) :
    IsMaximalQDeductive F ↔
      F ≠ Set.univ ∧ ∀ x : X, x ∉ F → ∃ f ∈ F, ∃ n : ℕ, 1 ≤ n ∧ odot f (odotPow x n) = 0 := by
  constructor
  · rintro ⟨_, hne, hmax⟩
    refine ⟨hne, fun x hx ↦ ?_⟩
    have hG_q : IsQDeductive (qDeductiveAdjoin F x) := isQDeductive_qDeductiveSpan (F ∪ {x})
    have hFG : F ⊆ qDeductiveAdjoin F x :=
      Set.Subset.trans Set.subset_union_left (subset_qDeductiveSpan (F ∪ {x}))
    have hxG : x ∈ qDeductiveAdjoin F x := subset_qDeductiveSpan (F ∪ {x}) (Or.inr rfl)
    have hG_ne_F : qDeductiveAdjoin F x ≠ F := fun heq ↦ hx (heq ▸ hxG)
    have hG_univ : qDeductiveAdjoin F x = Set.univ := by
      by_contra hG_proper
      exact hG_ne_F (hmax hG_q hG_proper hFG)
    have h0 : (0 : X) ∈ qDeductiveAdjoin F x := hG_univ ▸ Set.mem_univ 0
    rcases (mem_qDeductiveAdjoin_iff hF x 0).1 h0 with ⟨n, hn, f, hf, hle0⟩
    exact ⟨f, hf, n, hn, leQ_antisymm hle0 (zero_leQ _)⟩
  · rintro ⟨hne, hcond⟩
    refine ⟨hF, hne, fun G hG hG_proper hFG ↦ ?_⟩
    by_contra hG_ne_F
    have hsub : ∃ x : X, x ∈ G ∧ x ∉ F := by
      by_contra hnone
      push Not at hnone
      exact hG_ne_F (Set.Subset.antisymm hnone hFG)
    rcases hsub with ⟨x, hxG, hxF⟩
    rcases hcond x hxF with ⟨f, hf, n, _, h0⟩
    have h0G : (0 : X) ∈ G := h0 ▸ hG.2.1 (hFG hf) (odotPow_mem_of_isQDeductive hG hxG n)
    exact hG_proper (eq_univ_of_zero_mem_of_isQDeductive hG h0G)

/-- Proper-case characterization of maximal q-deductive systems: if $F \in \mathcal{DS}_q(X)$
is proper, then $F$ is maximal iff for every $x \notin F$ there exist $f \in F$ and $n \ge 1$
with $f \odot x^n = 0$. -/
theorem isMaximalQDeductive_iff_exists_odot_eq_zero {X : Type*} [QuantumWajsbergAlgebra X]
    {F : Set X} (hF : IsQDeductive F) (hproper : F ≠ Set.univ) :
    IsMaximalQDeductive F ↔
      ∀ x : X, x ∉ F → ∃ f ∈ F, ∃ n : ℕ, 1 ≤ n ∧ odot f (odotPow x n) = 0 := by
  rw [isMaximalQDeductive_iff_ne_univ_and_exists_odot_eq_zero hF]
  exact and_iff_right hproper

/-- Counterexample showing why properness ($F \neq X$) is required in the characterization of
maximality via $x \notin F \implies \exists f \in F,\, n \ge 1,\, f \odot x^n = 0$. -/
theorem univ_not_isMaximalQDeductive_and_cond_b_sixElemOMLQW :
    ¬ IsMaximalQDeductive (Set.univ : Set SixElemOMLQW) ∧
      IsQDeductive (Set.univ : Set SixElemOMLQW) ∧
      (∀ x : SixElemOMLQW, x ∉ (Set.univ : Set SixElemOMLQW) →
        ∃ f ∈ (Set.univ : Set SixElemOMLQW), ∃ n : ℕ, 1 ≤ n ∧ odot f (odotPow x n) = 0) :=
  ⟨fun h ↦ h.2.1 rfl, isQDeductive_univ SixElemOMLQW, fun _ hx ↦ False.elim (hx trivial)⟩

/-- Every strongly maximal q-deductive system $F$ is a coatom of $\mathcal{DS}_q(X)$: any
q-deductive system $G \supseteq F$ equals $F$ or $X$. -/
theorem eq_self_or_univ_of_isStronglyMaximalQDeductive {X : Type*} [QuantumWajsbergAlgebra X]
    {F G : Set X} (hF : IsStronglyMaximalQDeductive F) (hG : IsQDeductive G) (hFG : F ⊆ G) :
    G = F ∨ G = Set.univ := by
  by_cases hGF : G = F
  · exact Or.inl hGF
  · right
    have hex : ∃ x : X, x ∈ G ∧ x ∉ F := by
      by_contra hnone
      push Not at hnone
      exact hGF (Set.Subset.antisymm hnone hFG)
    rcases hex with ⟨x, hxG, hxF⟩
    rcases hF.2 x hxF with ⟨n, _, hn⟩
    exact eq_univ_of_mem_of_bCompl_mem_of_isQDeductive hG
      (odotPow_mem_of_isQDeductive hG hxG n) (hFG hn)

/-- Every proper strongly maximal q-deductive system is maximal. -/
theorem isMaximalQDeductive_of_isStronglyMaximalQDeductive {X : Type*} [QuantumWajsbergAlgebra X]
    {F : Set X} (hF : IsStronglyMaximalQDeductive F) (hproper : F ≠ Set.univ) :
    IsMaximalQDeductive F := by
  refine ⟨hF.1, hproper, fun G hG hG_proper hFG ↦ ?_⟩
  rcases eq_self_or_univ_of_isStronglyMaximalQDeductive hF hG hFG with rfl | hGu
  · rfl
  · exact False.elim (hG_proper hGu)

/-- Counterexample showing why properness ($F \neq X$) is required for a strongly maximal
q-deductive system to be maximal: on `SixElemOMLQW`, `Set.univ` is strongly maximal (vacuously)
yet not maximal. -/
theorem univ_isStronglyMaximalQDeductive_and_not_isMaximalQDeductive_sixElemOMLQW :
    IsStronglyMaximalQDeductive (Set.univ : Set SixElemOMLQW) ∧
      ¬ IsMaximalQDeductive (Set.univ : Set SixElemOMLQW) :=
  ⟨⟨isQDeductive_univ SixElemOMLQW, fun _ hx ↦ False.elim (hx trivial)⟩, fun h ↦ h.2.1 rfl⟩

/-- Joint non-vacuity witness on `Bool`: `{1}` is a proper strongly maximal (hence maximal)
q-deductive system. -/
theorem isMaximalQDeductive_singleton_one_bool :
    IsStronglyMaximalQDeductive ({(1 : Bool)} : Set Bool) ∧
      ({(1 : Bool)} : Set Bool) ≠ Set.univ ∧
      IsMaximalQDeductive ({(1 : Bool)} : Set Bool) := by
  have hsm : IsStronglyMaximalQDeductive ({(1 : Bool)} : Set Bool) := by
    refine ⟨isQDeductive_singleton_one Bool, fun x hx ↦ ?_⟩
    cases x
    · exact ⟨1, le_rfl, by rw [odotPow_one, Bool.bCompl_eq]; rfl⟩
    · exact False.elim (hx rfl)
  have hne : ({(1 : Bool)} : Set Bool) ≠ Set.univ := by
    intro h
    have h0 : (false : Bool) ∈ ({(1 : Bool)} : Set Bool) := h ▸ trivial
    rw [Set.mem_singleton_iff] at h0
    exact Bool.false_ne_true h0
  exact ⟨hsm, hne, isMaximalQDeductive_of_isStronglyMaximalQDeductive hsm hne⟩

/-- If $\mathcal{DS}_q(X) = \mathcal{DS}(X)$, then every maximal q-deductive system of $X$ is
strongly maximal. -/
theorem isStronglyMaximalQDeductive_of_isMaximalQDeductive {X : Type*} [QuantumWajsbergAlgebra X]
    (hds : DSq X = DS X) {F : Set X} (hF : IsMaximalQDeductive F) :
    IsStronglyMaximalQDeductive F := by
  refine ⟨hF.1, fun x hx ↦ ?_⟩
  rcases ((isMaximalQDeductive_iff_ne_univ_and_exists_odot_eq_zero hF.1).1 hF).2 x hx with
    ⟨f, hf, n, hn, h0⟩
  have hle : odot f (odotPow x n) ≤ 0 := by rw [h0]; exact BEAlgebra.le_refl 0
  have hle_c : f ≤ bCompl (odotPow x n) := by rw [bCompl_def]; exact le_imp_of_odot_le hle
  have hF_ds : IsDeductive F := by
    have hmem : F ∈ DSq X := hF.1
    rwa [hds, mem_ds_iff] at hmem
  exact ⟨n, hn, le_mem_of_isDeductive hF_ds hf hle_c⟩

/-- In a commutative quantum-Wajsberg algebra, every maximal q-deductive system is strongly
maximal. -/
theorem isStronglyMaximalQDeductive_of_isMaximalQDeductive_of_isSupComm {X : Type*}
    [QuantumWajsbergAlgebra X] (hcomm : BEAlgebra.IsSupComm X) {F : Set X}
    (hF : IsMaximalQDeductive F) : IsStronglyMaximalQDeductive F :=
  isStronglyMaximalQDeductive_of_isMaximalQDeductive (ds_eq_dsq_of_isSupComm hcomm).symm hF

/-- A deductive system $F$ of a BE algebra is *maximal* if it is proper and is not contained in
any strictly larger proper deductive system. -/
def IsMaximalDeductive {X : Type*} [BEAlgebra X] (F : Set X) : Prop :=
  IsDeductive F ∧ F ≠ Set.univ ∧ ∀ ⦃G : Set X⦄, IsDeductive G → G ≠ Set.univ → F ⊆ G → G = F

/-- Definitional unfolding of `IsMaximalDeductive`. -/
lemma isMaximalDeductive_def {X : Type*} [BEAlgebra X] (F : Set X) :
    IsMaximalDeductive F =
      (IsDeductive F ∧ F ≠ Set.univ ∧
        ∀ ⦃G : Set X⦄, IsDeductive G → G ≠ Set.univ → F ⊆ G → G = F) := rfl

/-- Characterization of `IsMaximalDeductive`. -/
@[simp, grind =]
lemma isMaximalDeductive_iff {X : Type*} [BEAlgebra X] (F : Set X) :
    IsMaximalDeductive F ↔
      IsDeductive F ∧ F ≠ Set.univ ∧
        ∀ ⦃G : Set X⦄, IsDeductive G → G ≠ Set.univ → F ⊆ G → G = F := Iff.rfl

/-- In `SixElemOMLQW`, $\{a, 1\}$ is a maximal q-deductive system. -/
theorem isMaximalQDeductive_a_one_sixElemOMLQW :
    IsMaximalQDeductive ({SixElemOMLQW.a, 1} : Set SixElemOMLQW) := by
  have hne : ({SixElemOMLQW.a, 1} : Set SixElemOMLQW) ≠ Set.univ := by
    intro h
    have h0 : (0 : SixElemOMLQW) ∈ ({SixElemOMLQW.a, 1} : Set SixElemOMLQW) := h ▸ trivial
    rcases h0 with h | h <;> cases h
  rw [isMaximalQDeductive_iff_exists_odot_eq_zero
    (SixElemOMLQW.isQDeductive_pair_one .a (by decide) (by decide)) hne]
  intro x hx
  cases x
  · exact ⟨1, Or.inr rfl, 1, le_rfl, by rw [odotPow_one, one_odot]; rfl⟩
  · exact False.elim (hx (Or.inl rfl))
  · exact ⟨.a, Or.inl rfl, 1, le_rfl,
      by simp only [odotPow_one, SixElemOMLQW.odot_eq, SixElemOMLQW.zero_eq]; decide⟩
  · exact ⟨.a, Or.inl rfl, 1, le_rfl,
      by simp only [odotPow_one, SixElemOMLQW.odot_eq, SixElemOMLQW.zero_eq]; decide⟩
  · exact ⟨.a, Or.inl rfl, 1, le_rfl,
      by simp only [odotPow_one, SixElemOMLQW.odot_eq, SixElemOMLQW.zero_eq]; decide⟩
  · exact False.elim (hx (Or.inr rfl))

/-- In `SixElemOMLQW`, $\{a, 1\}$ is not a strongly maximal q-deductive system. -/
theorem not_isStronglyMaximalQDeductive_a_one_sixElemOMLQW :
    ¬ IsStronglyMaximalQDeductive ({SixElemOMLQW.a, 1} : Set SixElemOMLQW) := by
  intro hsm
  have hb : SixElemOMLQW.b ∉ ({SixElemOMLQW.a, 1} : Set SixElemOMLQW) := by
    rintro (h | h) <;> cases h
  rcases hsm.2 .b hb with ⟨n, hn, hmem⟩
  rw [SixElemOMLQW.sixElem_odotPow_b n hn, SixElemOMLQW.bCompl_eq] at hmem
  rcases hmem with h | h <;> cases h

/-- In `SixElemOMLQW`, $\{1\}$ is a maximal deductive system. -/
theorem isMaximalDeductive_singleton_one_sixElemOMLQW :
    IsMaximalDeductive ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) := by
  have hne : ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) ≠ Set.univ := by
    intro h
    have h0 : (0 : SixElemOMLQW) ∈ ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) := h ▸ trivial
    rw [Set.mem_singleton_iff] at h0
    cases h0
  refine ⟨isDeductive_singleton_one SixElemOMLQW, hne, fun G hG hG_proper _ ↦ ?_⟩
  rcases (isDeductive_sixElemOMLQW_iff G).1 hG with rfl | rfl
  · rfl
  · exact False.elim (hG_proper rfl)

/-- In `SixElemOMLQW`, $\{1\}$ is not a strongly maximal q-deductive system. -/
theorem not_isStronglyMaximalQDeductive_singleton_one_sixElemOMLQW :
    ¬ IsStronglyMaximalQDeductive ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) := by
  intro hsm
  have hb : SixElemOMLQW.b ∉ ({(1 : SixElemOMLQW)} : Set SixElemOMLQW) := by
    intro hb1; rw [Set.mem_singleton_iff] at hb1; cases hb1
  rcases hsm.2 .b hb with ⟨n, hn, hmem⟩
  rw [SixElemOMLQW.sixElem_odotPow_b n hn, SixElemOMLQW.bCompl_eq, Set.mem_singleton_iff] at hmem
  cases hmem

/-- A subset $F$ of a BE algebra is *commutative* (as a q-deductive system) if $y \to x \in F$
implies $((x \to y) \to y) \to x \in F$ for all $x, y \in X$. -/
def IsCommutativeQDeductive {X : Type*} [BEAlgebra X] (F : Set X) : Prop :=
  ∀ ⦃x y : X⦄, imp y x ∈ F → imp (imp (imp x y) y) x ∈ F

/-- Definitional unfolding of `IsCommutativeQDeductive`. -/
lemma isCommutativeQDeductive_def {X : Type*} [BEAlgebra X] (F : Set X) :
    IsCommutativeQDeductive F =
      ∀ ⦃x y : X⦄, imp y x ∈ F → imp (imp (imp x y) y) x ∈ F := rfl

/-- Characterization of `IsCommutativeQDeductive`. -/
@[simp, grind =]
lemma isCommutativeQDeductive_iff {X : Type*} [BEAlgebra X] (F : Set X) :
    IsCommutativeQDeductive F ↔
      ∀ ⦃x y : X⦄, imp y x ∈ F → imp (imp (imp x y) y) x ∈ F := Iff.rfl

/-- Every subset (and in particular every q-deductive system) of a quantum-Wajsberg algebra
satisfies the commutativity condition `IsCommutativeQDeductive`. -/
theorem isCommutativeQDeductive_of_quantumWajsberg {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) : IsCommutativeQDeductive F := by
  intro x y hyx
  rw [← cup_def, (cup_imp_left x y).1]
  exact hyx

end MaximalAndCommutative

end Papers.arxiv_2304_01845

end
