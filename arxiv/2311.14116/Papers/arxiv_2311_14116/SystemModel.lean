module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Anoop Thomas, Birenjith
   Sasidharan, "Hierarchical Coded Gradient Aggregation Based on Layered MDS Codes",
   arXiv:2311.14116 (v1), https://arxiv.org/abs/2311.14116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Coded Gradient Aggregation System Model and Communication Costs

This module formalizes the system model, adversarial straggler channel, valid aggregation
schemes, and normalized communication costs for hierarchical coded gradient aggregation.

## Main declarations

- `Papers.arxiv_2311_14116.Alphabet`: vector alphabet `Fin d → F`.
- `Papers.arxiv_2311_14116.globalGradient`: sum of local gradients across all edge nodes.
- `Papers.arxiv_2311_14116.erasureSet`, `Papers.arxiv_2311_14116.erasureMatrices`,
  `Papers.arxiv_2311_14116.exactErasureMatrices`: straggling-link sets and adversarial erasure
  matrix families.
- `Papers.arxiv_2311_14116.ClientCode`, `Papers.arxiv_2311_14116.AggregationStrategy`,
  `Papers.arxiv_2311_14116.IsValidScheme`: linear client codes, channel-respecting helper
  aggregation strategies, and master decodability.
- `Papers.arxiv_2311_14116.commCostEH`, `Papers.arxiv_2311_14116.commCostHMOf`,
  `Papers.arxiv_2311_14116.commCostHMAvg`, `Papers.arxiv_2311_14116.commCostHMWorst`:
  normalized edge-to-helper and helper-to-master communication costs.

## Source correspondence

- `arXiv:2311.14116v1`, Section I-A: system setup, adversarial erasure matrix,
  client code, aggregation strategy, and scheme validity.
- `arXiv:2311.14116v1`, Section I-B: edge-to-helper cost `C_EH` and per-realization, average, and
  worst-case helper-to-master costs `C_HM(ε)`, `C_{HM,av}`, and `C_HM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_14116

/-- Vector code alphabet `𝔽^d` over a base scalar type `F`. -/
abbrev Alphabet (F : Type*) (d : ℕ) := Fin d → F

/-- Global gradient vector obtained by summing the `n_e` local gradients in `F^p`. -/
def globalGradient {F : Type*} [AddCommMonoid F] {n_e p : ℕ}
    (g : Fin n_e → (Fin p → F)) : Fin p → F :=
  ∑ i : Fin n_e, g i

/-- Unfolding lemma for `globalGradient`. -/
theorem globalGradient_def {F : Type*} [AddCommMonoid F] {n_e p : ℕ}
    (g : Fin n_e → (Fin p → F)) :
    globalGradient g = ∑ i : Fin n_e, g i := by rfl

/-- Coordinate evaluation of `globalGradient`. -/
@[simp]
theorem globalGradient_apply {F : Type*} [AddCommMonoid F] {n_e p : ℕ}
    (g : Fin n_e → (Fin p → F)) (k : Fin p) :
    globalGradient g k = ∑ i : Fin n_e, g i k := by
  simp [globalGradient]

/-- Subset of helper indices `j ∈ Fin n_h` whose link from edge `i` has failed (`ε i j = true`). -/
def erasureSet {n_e n_h : ℕ} (ε : Matrix (Fin n_e) (Fin n_h) Bool) (i : Fin n_e) :
    Finset (Fin n_h) :=
  Finset.univ.filter fun j ↦ ε i j = true

/-- Unfolding lemma for `erasureSet`. -/
theorem erasureSet_def {n_e n_h : ℕ} (ε : Matrix (Fin n_e) (Fin n_h) Bool) (i : Fin n_e) :
    erasureSet ε i = Finset.univ.filter fun j ↦ ε i j = true := by rfl

/-- Membership in `erasureSet ε i`. -/
@[simp]
theorem mem_erasureSet {n_e n_h : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool}
    {i : Fin n_e} {j : Fin n_h} :
    j ∈ erasureSet ε i ↔ ε i j = true := by
  simp [erasureSet]

/-- Set of `n_e × n_h` binary erasure matrices with at most `s` straggling links per edge node. -/
def erasureMatrices (n_e n_h s : ℕ) : Finset (Matrix (Fin n_e) (Fin n_h) Bool) :=
  Finset.univ.filter fun ε ↦ ∀ i : Fin n_e, (erasureSet ε i).card ≤ s

/-- Membership characterization for `erasureMatrices`. -/
@[simp]
theorem mem_erasureMatrices {n_e n_h s : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool} :
    ε ∈ erasureMatrices n_e n_h s ↔ ∀ i : Fin n_e, (erasureSet ε i).card ≤ s := by
  simp [erasureMatrices]

/-- Set of `n_e × n_h` binary erasure matrices with exactly `s` straggling links per edge node. -/
def exactErasureMatrices (n_e n_h s : ℕ) : Finset (Matrix (Fin n_e) (Fin n_h) Bool) :=
  Finset.univ.filter fun ε ↦ ∀ i : Fin n_e, (erasureSet ε i).card = s

/-- Membership characterization for `exactErasureMatrices`. -/
@[simp]
theorem mem_exactErasureMatrices {n_e n_h s : ℕ} {ε : Matrix (Fin n_e) (Fin n_h) Bool} :
    ε ∈ exactErasureMatrices n_e n_h s ↔ ∀ i : Fin n_e, (erasureSet ε i).card = s := by
  simp [exactErasureMatrices]

/-- Every erasure matrix with exactly `s` failures per row also has at most `s` failures per row. -/
theorem exactErasureMatrices_subset_erasureMatrices (n_e n_h s : ℕ) :
    exactErasureMatrices n_e n_h s ⊆ erasureMatrices n_e n_h s := by
  intro ε hε
  rw [mem_erasureMatrices]
  intro i
  exact (mem_exactErasureMatrices.mp hε i).le

/-- The all-zero erasure matrix lies in `erasureMatrices n_e n_h s`, so `erasureMatrices` is
always nonempty. -/
theorem erasureMatrices_nonempty (n_e n_h s : ℕ) : (erasureMatrices n_e n_h s).Nonempty := by
  refine ⟨Matrix.of fun _ _ ↦ false, ?_⟩
  rw [mem_erasureMatrices]
  intro i
  have hemp : erasureSet (Matrix.of fun (_ : Fin n_e) (_ : Fin n_h) ↦ false) i = ∅ := by
    ext j
    simp
  simp [hemp]

/-- Whenever `s ≤ n_h`, `exactErasureMatrices n_e n_h s` is nonempty (witnessed by failing the
first `s` links at each edge). -/
theorem exactErasureMatrices_nonempty (n_e n_h s : ℕ) (hs : s ≤ n_h) :
    (exactErasureMatrices n_e n_h s).Nonempty := by
  refine ⟨Matrix.of fun _ j ↦ decide (j.1 < s), ?_⟩
  rw [mem_exactErasureMatrices]
  intro i
  have heq :
      erasureSet (Matrix.of fun (_ : Fin n_e) (j : Fin n_h) ↦ decide (j.1 < s)) i =
        Finset.univ.filter fun j : Fin n_h ↦ j.1 < s := by
    ext j
    simp
  rw [heq]
  have hbij :
      (Finset.univ.filter fun j : Fin n_h ↦ j.1 < s).card = (Finset.range s).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxs : x < s := Finset.mem_range.mp hx
      refine ⟨⟨x, lt_of_lt_of_le hxs hs⟩, ?_, rfl⟩
      simp [hxs]
  rw [hbij, Finset.card_range]

/-- Linear client code mapping a local gradient in `F^p` to `n_h` helper packets of `b` symbols
in the alphabet `F^d`. -/
abbrev ClientCode (F : Type*) [Semiring F] (p n_h d b : ℕ) :=
  (Fin p → F) →ₗ[F] (Fin n_h → Fin b → Alphabet F d)

/-- Helper aggregation strategy `𝒜 = (𝒜_1, …, 𝒜_{n_h})`: given an erasure matrix `ε`, helper `j`
produces `msgLen ε j` symbols in `F^d` depending only on the unerased packets received by `j`. -/
structure AggregationStrategy (F : Type*) (n_e n_h d b : ℕ) where
  /-- Number of alphabet symbols `m_j(ε)` transmitted by helper `j` to the master on erasure `ε`. -/
  msgLen : Matrix (Fin n_e) (Fin n_h) Bool → Fin n_h → ℕ
  /-- Aggregation map `𝒜_j` computing the output vector `v_j ∈ (F^d)^{m_j(ε)}` at helper `j`. -/
  aggregate :
    ∀ (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h),
      (Fin n_e → Fin n_h → Fin b → Alphabet F d) → (Fin (msgLen ε j) → Alphabet F d)
  /-- Causality on the erasure channel: `aggregate ε j` depends only on packets from edges `i`
  whose link to helper `j` did not fail (`ε i j = false`). -/
  respectsErasure :
    ∀ (ε : Matrix (Fin n_e) (Fin n_h) Bool) (j : Fin n_h)
      (c₁ c₂ : Fin n_e → Fin n_h → Fin b → Alphabet F d),
      (∀ i : Fin n_e, ε i j = false → c₁ i j = c₂ i j) →
      aggregate ε j c₁ = aggregate ε j c₂

/-- A pair `(C, A)` of a client code and an aggregation strategy is a valid coded gradient
aggregation scheme over `Ω` if there exists a master decoder recovering `∑ i, g i` from the
helpers' aggregated outputs for every `ε ∈ Ω` and every tuple of local gradients `g`. -/
def IsValidScheme {F : Type*} [Semiring F] {p n_e n_h d b : ℕ}
    (C : ClientCode F p n_h d b) (A : AggregationStrategy F n_e n_h d b)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) : Prop :=
  ∃ decode : ∀ ε ∈ Ω, (∀ j : Fin n_h, Fin (A.msgLen ε j) → Alphabet F d) → (Fin p → F),
    ∀ (ε : Matrix (Fin n_e) (Fin n_h) Bool) (hε : ε ∈ Ω) (g : Fin n_e → (Fin p → F)),
      decode ε hε (fun j ↦ A.aggregate ε j (fun i ↦ C (g i))) = globalGradient g

/-- Characterization of `IsValidScheme` via existence of a master decoder. -/
@[simp]
theorem isValidScheme_iff {F : Type*} [Semiring F] {p n_e n_h d b : ℕ}
    (C : ClientCode F p n_h d b) (A : AggregationStrategy F n_e n_h d b)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) :
    IsValidScheme C A Ω ↔
      ∃ decode : ∀ ε ∈ Ω, (∀ j : Fin n_h, Fin (A.msgLen ε j) → Alphabet F d) → (Fin p → F),
        ∀ (ε : Matrix (Fin n_e) (Fin n_h) Bool) (hε : ε ∈ Ω) (g : Fin n_e → (Fin p → F)),
          decode ε hε (fun j ↦ A.aggregate ε j (fun i ↦ C (g i))) = globalGradient g := by rfl

/-- Normalized edge-to-helper communication cost `C_EH = n_h * d * b / p`. -/
def commCostEH (p n_h d b : ℕ) : ℚ :=
  ((n_h * d * b : ℕ) : ℚ) / (p : ℚ)

/-- Unfolding lemma for `commCostEH`. -/
theorem commCostEH_def (p n_h d b : ℕ) :
    commCostEH p n_h d b = ((n_h * d * b : ℕ) : ℚ) / (p : ℚ) := by rfl

/-- Normalized helper-to-master communication cost `C_HM(ε) = ∑_j (d * m_j(ε) / p)` for a fixed
erasure matrix `ε`. -/
def commCostHMOf {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) : ℚ :=
  ∑ j : Fin n_h, ((d * A.msgLen ε j : ℕ) : ℚ) / (p : ℚ)

/-- Factoring `d / p` out of `commCostHMOf`. -/
theorem commCostHMOf_eq_mul_sum {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (ε : Matrix (Fin n_e) (Fin n_h) Bool) :
    commCostHMOf A p ε = ((d : ℚ) / (p : ℚ)) * ((∑ j : Fin n_h, A.msgLen ε j : ℕ) : ℚ) := by
  simp only [commCostHMOf, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Average helper-to-master communication cost `C_{HM,av}` over an erasure ensemble `Ω`. -/
def commCostHMAvg {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) : ℚ :=
  (∑ ε ∈ Ω, commCostHMOf A p ε) / (Ω.card : ℚ)

/-- Worst-case helper-to-master communication cost `C_HM = max_{ε ∈ Ω} C_HM(ε)` over a nonempty
erasure ensemble `Ω`. -/
def commCostHMWorst {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) (hΩ : Ω.Nonempty) : ℚ :=
  Ω.sup' hΩ (commCostHMOf A p)

/-- Upper bound criterion for `commCostHMWorst`. -/
theorem commCostHMWorst_le_iff {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) (hΩ : Ω.Nonempty) (c : ℚ) :
    commCostHMWorst A p Ω hΩ ≤ c ↔ ∀ ε ∈ Ω, commCostHMOf A p ε ≤ c :=
  Finset.sup'_le_iff hΩ (commCostHMOf A p)

/-- Every realization `ε ∈ Ω` bounds `commCostHMWorst` from below. -/
theorem commCostHMOf_le_commCostHMWorst {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) (hΩ : Ω.Nonempty)
    {ε : Matrix (Fin n_e) (Fin n_h) Bool} (hε : ε ∈ Ω) :
    commCostHMOf A p ε ≤ commCostHMWorst A p Ω hΩ :=
  Finset.le_sup' (commCostHMOf A p) hε

/-- Average helper-to-master cost is at most worst-case helper-to-master cost on any nonempty
ensemble `Ω`. -/
theorem commCostHMAvg_le_commCostHMWorst {F : Type*} {n_e n_h d b : ℕ}
    (A : AggregationStrategy F n_e n_h d b) (p : ℕ)
    (Ω : Finset (Matrix (Fin n_e) (Fin n_h) Bool)) (hΩ : Ω.Nonempty) :
    commCostHMAvg A p Ω ≤ commCostHMWorst A p Ω hΩ := by
  have hcard_pos : (0 : ℚ) < (Ω.card : ℚ) := Nat.cast_pos.mpr hΩ.card_pos
  rw [commCostHMAvg, div_le_iff₀ hcard_pos]
  calc
    ∑ ε ∈ Ω, commCostHMOf A p ε
      ≤ ∑ _ε ∈ Ω, commCostHMWorst A p Ω hΩ :=
        Finset.sum_le_sum fun ε hε ↦ commCostHMOf_le_commCostHMWorst A p Ω hΩ hε
    _ = commCostHMWorst A p Ω hΩ * (Ω.card : ℚ) := by
        simp [mul_comm]

end Papers.arxiv_2311_14116
