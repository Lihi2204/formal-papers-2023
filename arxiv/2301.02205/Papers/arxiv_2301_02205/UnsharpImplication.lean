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

public import Papers.arxiv_2301_02205.Defs

/-!
# Unsharp Implication on Meet-Semilattices with the Ascending Chain Condition

This module formalizes the theory of unsharp implication from Section 4 and the Conclusion
(Section 6) of Ivan Chajda and Helmut Länger, *The logic with unsharp implication and negation*
(`arXiv:2301.02205v1`), under standard Lean axioms.

Given a meet-semilattice `S` satisfying the Ascending Chain Condition (`WellFoundedGT S`), the
unsharp implication operator `a → b = Max {x ∈ S | a ⊓ x ≤ b}` (`unsharpImp a b`) assigns to each
pair `(a, b)` a nonempty antichain of maximal residuals. We prove the sound Modus Ponens law
`{x} ∧ (x → y) ≤ {y}`, all thirteen algebraic and order-theoretic laws of unsharp implication,
unsharp adjointness (`a ⊓ b ≤ c ↔ {a} ≤₁ b → c`) together with the t-norm and divisibility
properties of `(S, ⊓, →)`, and the six-axiom characterization uniquely determining `unsharpImp`
among binary set-valued operators `S → S → Set S`.

## Main declarations

- Modus Ponens (`main.tex:426, 664-667`):
  - `Papers.arxiv_2301_02205.setStrongLe_setInf_unsharpImp`,
    `Papers.arxiv_2301_02205.setStrongLe_unsharpImp_setInf`.
- Algebraic and order properties of unsharp implication (`main.tex:401-437`, Theorem 4.3):
  - `Papers.arxiv_2301_02205.isAntichain_unsharpImp` (i),
  - `Papers.arxiv_2301_02205.unsharpImp_eq_maxElements_of_le` (ii),
  - `Papers.arxiv_2301_02205.mem_unsharpImp_of_mem_maxElements` (iii),
  - `Papers.arxiv_2301_02205.isCofinalFor_singleton_unsharpImp` (iv),
  - `Papers.arxiv_2301_02205.isCofinalFor_singleton_setUnsharpImp_unsharpImp` (v),
  - `Papers.arxiv_2301_02205.unsharpImp_mono_right_cofinal` and
    `Papers.arxiv_2301_02205.unsharpImp_anti_left_cofinal` (vi),
  - `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpImp` (vii),
  - `Papers.arxiv_2301_02205.cofinalEquiv_unsharpImp_inf` (viii),
  - `Papers.arxiv_2301_02205.cofinalEquiv_unsharpImp_setInf_right` (ix),
  - `Papers.arxiv_2301_02205.unsharpImp_top_left` (x),
  - `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpImp_self` (xi),
  - `Papers.arxiv_2301_02205.unsharpImp_eq_singleton_top_iff` (xii),
  - `Papers.arxiv_2301_02205.isCofinalFor_unsharpImp_inf` (xiii).
- Unsharp adjointness, t-norm properties, and divisibility (`main.tex:488-498`, Remark 4.5):
  - `Papers.arxiv_2301_02205.inf_le_iff_isCofinalFor_unsharpImp`,
  - `Papers.arxiv_2301_02205.inf_le_iff_isCofinalFor_unsharpImp_right`,
  - `Papers.arxiv_2301_02205.unsharpResiduatedSemilattice_properties`.
- Axiomatic characterization of unsharp implication (`main.tex:502-536`, Theorem 4.6):
  - `Papers.arxiv_2301_02205.eq_unsharpImp_iff`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 351–536 (Section 4) and
  661–668 (Conclusion). Concrete finite lattice tables and examples from Section 4 are formalized
  in `Papers/arxiv_2301_02205/ExamplesImplication.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02205

open PaperLib

section UnsharpImplicationProperties

variable {S : Type*} [SemilatticeInf S]

/-! ### Modus Ponens for Unsharp Implication -/

/-- Unsharp Modus Ponens on the right: every element of `{x} ∧ (x → y)` lies below `y`, i.e.,
`{x} ∧ (x → y) ≤ {y}`. -/
theorem setStrongLe_setInf_unsharpImp (x y : S) :
    Order.SetStrongLe (setInf ({x} : Set S) (unsharpImp x y)) {y} := by
  rw [Order.setStrongLe_def]
  intro w hw _ hy
  rcases mem_setInf_singleton_left.mp hw with ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff.mp hy]
  exact inf_le_of_mem_unsharpImp hz

/-- Unsharp Modus Ponens on the left: every element of `(x → y) ∧ {x}` lies below `y`, i.e.,
`(x → y) ∧ {x} ≤ {y}`. -/
theorem setStrongLe_unsharpImp_setInf (x y : S) :
    Order.SetStrongLe (setInf (unsharpImp x y) {x}) {y} := by
  rw [setInf_comm]
  exact setStrongLe_setInf_unsharpImp x y

/-- Strengthened Modus Ponens into `{x ⊓ y}`: every element of `{x} ∧ (x → y)` lies below
`x ⊓ y`. -/
theorem setStrongLe_setInf_unsharpImp_inf (x y : S) :
    Order.SetStrongLe (setInf ({x} : Set S) (unsharpImp x y)) {x ⊓ y} := by
  rw [Order.setStrongLe_def]
  intro w hw _ hy
  rcases mem_setInf_singleton_left.mp hw with ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff.mp hy]
  exact le_inf inf_le_left (inf_le_of_mem_unsharpImp hz)

/-! ### Fundamental Laws of Unsharp Implication -/

/-- For all elements `a, b` of a meet-semilattice, `a → b` is an antichain. -/
theorem isAntichain_unsharpImp (a b : S) : IsAntichain (· ≤ ·) (unsharpImp a b) := by
  rw [unsharpImp_def]
  exact Order.isAntichain_maximalElements {x : S | a ⊓ x ≤ b}

/-- Whenever `a ≤ b`, the unsharp implication `a → b` equals the set `Max S` of maximal elements of
`S`. -/
theorem unsharpImp_eq_maxElements_of_le {a b : S} (hab : a ≤ b) :
    unsharpImp a b = Order.maxElements S := by
  have huniv : {x : S | a ⊓ x ≤ b} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact inf_le_left.trans hab
  rw [unsharpImp_def, huniv, ← Order.maxElements_eq_maximalElements_univ]

/-- For every element `a : S`, the self-implication `a → a` equals `Max S`. -/
@[simp]
theorem unsharpImp_self (a : S) : unsharpImp a a = Order.maxElements S :=
  unsharpImp_eq_maxElements_of_le le_rfl

/-- Every maximal element `b ∈ Max S` belongs to `a → b` for arbitrary `a : S`. -/
theorem mem_unsharpImp_of_mem_maxElements (a : S) {b : S} (hb : b ∈ Order.maxElements S) :
    b ∈ unsharpImp a b := by
  rw [Order.mem_maxElements_iff] at hb
  rw [mem_unsharpImp_iff]
  exact ⟨inf_le_right, fun y _ hby ↦ le_antisymm (hb hby) hby⟩

/-- Under the Ascending Chain Condition, `{b} ≤₁ a → b` for all `a, b : S`. -/
theorem isCofinalFor_singleton_unsharpImp [WellFoundedGT S] (a b : S) :
    IsCofinalFor ({b} : Set S) (unsharpImp a b) := by
  rw [isCofinalFor_singleton_left_iff]
  exact exists_le_mem_unsharpImp inf_le_right

/-- Under the Ascending Chain Condition, `{a} ≤₁ (a → b) → {b}` for all `a, b : S`. -/
theorem isCofinalFor_singleton_setUnsharpImp_unsharpImp [WellFoundedGT S] (a b : S) :
    IsCofinalFor ({a} : Set S) (setUnsharpImp (unsharpImp a b) {b}) := by
  rw [isCofinalFor_singleton_left_iff, setUnsharpImp_def]
  exact Order.exists_le_mem_maximalElements_of_wellFoundedGT (setStrongLe_unsharpImp_setInf a b)

/-- Right cofinal monotonicity of unsharp implication: under the Ascending Chain Condition, `a ≤ b`
implies `c → a ≤₁ c → b`. -/
theorem unsharpImp_mono_right_cofinal [WellFoundedGT S] {a b : S} (hab : a ≤ b) (c : S) :
    IsCofinalFor (unsharpImp c a) (unsharpImp c b) := by
  have hsub : unsharpImp c a ⊆ {x : S | c ⊓ x ≤ b} := by
    intro x hx
    exact (inf_le_of_mem_unsharpImp hx).trans hab
  rw [unsharpImp_def c b]
  exact isCofinalFor_maximalElements_of_subset hsub

/-- Left cofinal antitonicity of unsharp implication: under the Ascending Chain Condition, `a ≤ b`
implies `b → c ≤₁ a → c`. -/
theorem unsharpImp_anti_left_cofinal [WellFoundedGT S] {a b : S} (hab : a ≤ b) (c : S) :
    IsCofinalFor (unsharpImp b c) (unsharpImp a c) := by
  have hsub : unsharpImp b c ⊆ {x : S | a ⊓ x ≤ c} := by
    intro x hx
    exact (inf_le_inf_right x hab).trans (inf_le_of_mem_unsharpImp hx)
  rw [unsharpImp_def a c]
  exact isCofinalFor_maximalElements_of_subset hsub

/-- Divisibility law for unsharp implication: under the Ascending Chain Condition,
`{a} ∧ (a → b) ≈₁ {a ⊓ b}`. -/
theorem cofinalEquiv_setInf_unsharpImp [WellFoundedGT S] (a b : S) :
    Order.CofinalEquiv (setInf ({a} : Set S) (unsharpImp a b)) {a ⊓ b} := by
  rw [Order.cofinalEquiv_def]
  refine ⟨?_, ?_⟩
  · rw [isCofinalFor_singleton_right_iff_setStrongLe]
    exact setStrongLe_setInf_unsharpImp_inf a b
  · rw [← setInf_singleton_singleton a b]
    exact isCofinalFor_setInf ((isPreorder_isCofinalFor S).1 {a})
      (isCofinalFor_singleton_unsharpImp a b)

/-- Unsharp implication distributes over meet on the right up to cofinal equivalence: under the
Ascending Chain Condition, `a → (b ⊓ c) ≈₁ (a → b) ∧ (a → c)`. -/
theorem cofinalEquiv_unsharpImp_inf [WellFoundedGT S] (a b c : S) :
    Order.CofinalEquiv (unsharpImp a (b ⊓ c)) (setInf (unsharpImp a b) (unsharpImp a c)) := by
  rw [Order.cofinalEquiv_def]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, hxd⟩ := unsharpImp_mono_right_cofinal inf_le_left a hx
    obtain ⟨e, he, hxe⟩ := unsharpImp_mono_right_cofinal inf_le_right a hx
    exact ⟨d ⊓ e, mem_setInf_iff.mpr ⟨d, hd, e, he, rfl⟩, le_inf hxd hxe⟩
  · intro z hz
    rcases mem_setInf_iff.mp hz with ⟨d, hd, e, he, rfl⟩
    have hde : a ⊓ (d ⊓ e) ≤ b ⊓ c := by
      refine le_inf ?_ ?_
      · exact (inf_le_inf_left a inf_le_left).trans (inf_le_of_mem_unsharpImp hd)
      · exact (inf_le_inf_left a inf_le_right).trans (inf_le_of_mem_unsharpImp he)
    exact exists_le_mem_unsharpImp hde

/-- Absorption of unsharp implication by its consequent up to cofinal equivalence: under the
Ascending Chain Condition, `(a → b) ∧ {b} ≈₁ {b}`. -/
theorem cofinalEquiv_unsharpImp_setInf_right [WellFoundedGT S] (a b : S) :
    Order.CofinalEquiv (setInf (unsharpImp a b) {b}) {b} := by
  rw [Order.cofinalEquiv_def]
  refine ⟨isCofinalFor_setInf_right (unsharpImp a b) {b}, ?_⟩
  have hb : ({b} : Set S) = setInf ({b} : Set S) {b} := by
    rw [setInf_singleton_singleton, inf_idem]
  conv_lhs => rw [hb]
  exact isCofinalFor_setInf (isCofinalFor_singleton_unsharpImp a b)
    ((isPreorder_isCofinalFor S).1 {b})

/-- In a meet-semilattice with a greatest element `⊤`, `⊤ → b = {b}` for every `b : S`. -/
@[simp]
theorem unsharpImp_top_left [OrderTop S] (b : S) : unsharpImp (⊤ : S) b = {b} := by
  ext x
  simp only [mem_unsharpImp_iff, top_inf_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxb, hmax⟩ ↦ (hmax b le_rfl hxb).symm,
    fun hxb ↦ hxb ▸ ⟨le_rfl, fun y hyb hby ↦ le_antisymm hyb hby⟩⟩

/-- Neutrality of self-implication for subset meet up to cofinal equivalence: under the Ascending
Chain Condition, `{a} ∧ (b → b) ≈₁ {a}` for all `a, b : S`. -/
theorem cofinalEquiv_setInf_unsharpImp_self [WellFoundedGT S] (a b : S) :
    Order.CofinalEquiv (setInf ({a} : Set S) (unsharpImp b b)) {a} := by
  rw [Order.cofinalEquiv_def]
  refine ⟨isCofinalFor_setInf_left {a} (unsharpImp b b), ?_⟩
  rw [isCofinalFor_singleton_left_iff, unsharpImp_self]
  obtain ⟨m, hm, ham⟩ := exists_le_mem_maxElements a
  exact ⟨a ⊓ m, mem_setInf_singleton_left.mpr ⟨m, hm, rfl⟩, le_inf le_rfl ham⟩

/-- In a meet-semilattice with a greatest element `⊤`, `a → b = {⊤}` holds if and only if
`a ≤ b`. -/
theorem unsharpImp_eq_singleton_top_iff [OrderTop S] {a b : S} :
    unsharpImp a b = {⊤} ↔ a ≤ b := by
  constructor
  · intro h
    have htop : (⊤ : S) ∈ unsharpImp a b := by
      rw [h]
      exact Set.mem_singleton ⊤
    have hle := inf_le_of_mem_unsharpImp htop
    rwa [inf_top_eq] at hle
  · intro hab
    rw [unsharpImp_eq_maxElements_of_le hab, maxElements_eq_singleton_top]

/-- Under the Ascending Chain Condition, `{b} ≤₁ a → (a ⊓ b)` for all `a, b : S`. -/
theorem isCofinalFor_unsharpImp_inf [WellFoundedGT S] (a b : S) :
    IsCofinalFor ({b} : Set S) (unsharpImp a (a ⊓ b)) := by
  rw [isCofinalFor_singleton_left_iff]
  exact exists_le_mem_unsharpImp le_rfl

/-! ### Unsharp Adjointness, t-Norm Structure, and Divisibility -/

/-- Unsharp adjointness (left form): in a meet-semilattice satisfying the Ascending Chain
Condition, `a ⊓ b ≤ c` holds if and only if `{a} ≤₁ b → c`. -/
theorem inf_le_iff_isCofinalFor_unsharpImp [WellFoundedGT S] {a b c : S} :
    a ⊓ b ≤ c ↔ IsCofinalFor ({a} : Set S) (unsharpImp b c) := by
  rw [isCofinalFor_singleton_left_iff]
  constructor
  · intro h
    rw [inf_comm] at h
    exact exists_le_mem_unsharpImp h
  · rintro ⟨m, hm, ham⟩
    rw [inf_comm]
    exact (inf_le_inf_left b ham).trans (inf_le_of_mem_unsharpImp hm)

/-- Unsharp adjointness (right form): in a meet-semilattice satisfying the Ascending Chain
Condition, `a ⊓ b ≤ c` holds if and only if `{b} ≤₁ a → c`. -/
theorem inf_le_iff_isCofinalFor_unsharpImp_right [WellFoundedGT S] {a b c : S} :
    a ⊓ b ≤ c ↔ IsCofinalFor ({b} : Set S) (unsharpImp a c) := by
  rw [inf_comm, inf_le_iff_isCofinalFor_unsharpImp]

/-- Unsharply residuated semilattice structure of `(S, ⊓, unsharpImp)`: the meet operation is
associative, commutative, and monotone (forming a t-norm), is linked to `unsharpImp` by unsharp
adjointness, and satisfies divisibility `{a} ∧ (a → b) ≈₁ {a ⊓ b}`. -/
theorem unsharpResiduatedSemilattice_properties [WellFoundedGT S] :
    (∀ a b c : S, a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) ∧
      (∀ a b : S, a ⊓ b = b ⊓ a) ∧
      (∀ ⦃a₁ a₂ b₁ b₂ : S⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → a₁ ⊓ b₁ ≤ a₂ ⊓ b₂) ∧
      (∀ a b c : S, a ⊓ b ≤ c ↔ IsCofinalFor ({a} : Set S) (unsharpImp b c)) ∧
      (∀ a b : S, Order.CofinalEquiv (setInf ({a} : Set S) (unsharpImp a b)) {a ⊓ b}) :=
  ⟨inf_assoc, inf_comm, fun _ _ _ _ ha hb ↦ inf_le_inf ha hb,
    fun _ _ _ ↦ inf_le_iff_isCofinalFor_unsharpImp, cofinalEquiv_setInf_unsharpImp⟩

/-! ### Axiomatic Characterization of Unsharp Implication -/

/-- Auxiliary absorption lemma for an operator `imp : S → S → Set S` satisfying `{x} ∧ imp y y ≈₁
{x}`: for every `x : S` and subset `A ⊆ S`, `A ≈₁ (imp x x) ∧ A`. -/
private lemma cofinalEquiv_setInf_diag_of_axiom5 {imp : S → S → Set S}
    (hR5 : ∀ x y : S, Order.CofinalEquiv (setInf ({x} : Set S) (imp y y)) {x})
    (x : S) (A : Set S) :
    Order.CofinalEquiv A (setInf (imp x x) A) := by
  rw [Order.cofinalEquiv_def]
  refine ⟨?_, isCofinalFor_setInf_right (imp x x) A⟩
  intro a ha
  have hax : IsCofinalFor ({a} : Set S) (setInf ({a} : Set S) (imp x x)) := (hR5 a x).2
  rw [isCofinalFor_singleton_left_iff] at hax
  obtain ⟨w, hw, haw⟩ := hax
  rcases mem_setInf_singleton_left.mp hw with ⟨u, hu, rfl⟩
  exact ⟨u ⊓ a, mem_setInf_iff.mpr ⟨u, hu, a, ha, rfl⟩, inf_comm a u ▸ haw⟩

/-- Auxiliary unsharp adjointness derived solely from the algebraic and cofinal monotonicity
laws on `imp`: for all `x, y, z : S`, `x ⊓ z ≤ y` holds if and only if `{z} ≤₁ imp x y`. -/
private lemma inf_le_iff_isCofinalFor_of_axioms {imp : S → S → Set S}
    (hR2 : ∀ x y : S, Order.CofinalEquiv (setInf ({x} : Set S) (imp x y)) {x ⊓ y})
    (hR3 : ∀ x y : S, Order.CofinalEquiv (setInf (imp x y) {y}) {y})
    (hR4 : ∀ x y z : S, Order.CofinalEquiv (imp x (y ⊓ z)) (setInf (imp x y) (imp x z)))
    (hR5 : ∀ x y : S, Order.CofinalEquiv (setInf ({x} : Set S) (imp y y)) {x})
    (hR6 : ∀ x y z : S, y ≤ z → IsCofinalFor (imp x y) (imp x z))
    (x y z : S) :
    x ⊓ z ≤ y ↔ IsCofinalFor ({z} : Set S) (imp x y) := by
  have htrans := (isPreorder_isCofinalFor S).2
  constructor
  · intro hxyz
    have h1 : IsCofinalFor ({z} : Set S) (setInf (imp x z) {z}) := (hR3 x z).2
    have h2 : IsCofinalFor (setInf (imp x z) {z}) (imp x z) :=
      isCofinalFor_setInf_left (imp x z) {z}
    have h3 : IsCofinalFor (imp x z) (setInf (imp x x) (imp x z)) :=
      (cofinalEquiv_setInf_diag_of_axiom5 hR5 x (imp x z)).1
    have h4 : IsCofinalFor (setInf (imp x x) (imp x z)) (imp x (x ⊓ z)) := (hR4 x x z).2
    have h5 : IsCofinalFor (imp x (x ⊓ z)) (imp x y) := hR6 x (x ⊓ z) y hxyz
    exact htrans h1 (htrans h2 (htrans h3 (htrans h4 h5)))
  · intro hz
    have h1 : IsCofinalFor ({x ⊓ z} : Set S) (setInf ({x} : Set S) (imp x y)) := by
      rw [← setInf_singleton_singleton x z]
      exact isCofinalFor_setInf ((isPreorder_isCofinalFor S).1 {x}) hz
    have h2 : IsCofinalFor (setInf ({x} : Set S) (imp x y)) {x ⊓ y} := (hR2 x y).1
    have h3 : IsCofinalFor ({x ⊓ z} : Set S) {x ⊓ y} := htrans h1 h2
    rw [Order.isCofinalFor_singleton] at h3
    exact h3.trans inf_le_right

/-- Axiomatic characterization of unsharp implication on a meet-semilattice satisfying the
Ascending Chain Condition: a binary set-valued operator `imp : S → S → Set S` coincides with
`unsharpImp` (`x → y = Max {z ∈ S | x ⊓ z ≤ y}`) on all pairs if and only if it takes antichain
values and satisfies divisibility, right absorption, right meet-distributivity, diagonal
neutrality, and right cofinal monotonicity. -/
theorem eq_unsharpImp_iff [WellFoundedGT S] {imp : S → S → Set S} :
    (∀ x y : S, imp x y = unsharpImp x y) ↔
      (∀ x y : S, IsAntichain (· ≤ ·) (imp x y)) ∧
        (∀ x y : S, Order.CofinalEquiv (setInf ({x} : Set S) (imp x y)) {x ⊓ y}) ∧
        (∀ x y : S, Order.CofinalEquiv (setInf (imp x y) {y}) {y}) ∧
        (∀ x y z : S, Order.CofinalEquiv (imp x (y ⊓ z)) (setInf (imp x y) (imp x z))) ∧
        (∀ x y : S, Order.CofinalEquiv (setInf ({x} : Set S) (imp y y)) {x}) ∧
        (∀ x y z : S, y ≤ z → IsCofinalFor (imp x y) (imp x z)) := by
  constructor
  · intro himp
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_,
      fun x y z hyz ↦ ?_⟩
    · rw [himp x y]
      exact isAntichain_unsharpImp x y
    · rw [himp x y]
      exact cofinalEquiv_setInf_unsharpImp x y
    · rw [himp x y]
      exact cofinalEquiv_unsharpImp_setInf_right x y
    · rw [himp x (y ⊓ z), himp x y, himp x z]
      exact cofinalEquiv_unsharpImp_inf x y z
    · rw [himp y y]
      exact cofinalEquiv_setInf_unsharpImp_self x y
    · rw [himp x y, himp x z]
      exact unsharpImp_mono_right_cofinal hyz x
  · rintro ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ x y
    have hadj : {z : S | x ⊓ z ≤ y} = {z : S | IsCofinalFor ({z} : Set S) (imp x y)} := by
      ext z
      exact inf_le_iff_isCofinalFor_of_axioms hR2 hR3 hR4 hR5 hR6 x y z
    rw [unsharpImp_def, hadj, maximalElements_isCofinalFor_eq_of_isAntichain (hR1 x y)]

end UnsharpImplicationProperties

end Papers.arxiv_2301_02205
