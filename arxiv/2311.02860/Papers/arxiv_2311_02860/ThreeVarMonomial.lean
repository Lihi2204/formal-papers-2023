module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.VeroneseSquare

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Three-Variable Quadratic Monomial Ideals

Classification of high-degree Hilbert series tails `H_s` and Hilbert coefficients for all
intermediate three-variable quadratic monomial ideals `I_{3, M}` (`M = {x_1 x_2}` and
`M = {x_1 x_2, x_1 x_3}`) from Section 3 (Theorem 12, lines 264–278) of Ralf Fröberg, *Hilbert
coefficients of quadratic algebras* (`arXiv:2311.02860v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_three_single_edge_pow_iff`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_three_single_edge_two_mul`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_three_single_edge_of_gt`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_three_single_edge`,
  `Papers.«arxiv-2311.02860».finrank_quotient_three_single_edge_pow`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_three_single_edge`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_three_single_edge_nonneg`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_three_single_edge_one_ne_six`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_two_single_edge`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_two_single_edge_ne`: exponent upper-set
  characterization, tail `H_s = 2 C(s + 1, 2) X^{2s}`, repaired Hilbert coefficients
  `(8, 2, 0, 0)`, and discrepancy counterexamples for `M = {X 0 * X 1}`.
* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_three_two_edges_pow_iff`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_three_two_edges_two_mul`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_three_two_edges_of_gt`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_three_two_edges`,
  `Papers.«arxiv-2311.02860».finrank_quotient_three_two_edges_pow`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_three_two_edges`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_three_two_edges_nonneg`: exponent upper-set
  characterization, tail `H_s = s X^{2s}`, and Hilbert coefficients `(8, 4, 1, 0)` for
  `M = {X 0 * X 1, X 0 * X 2}`.

## Source correspondence

* `arXiv:2311.02860v1`, Section 3, Theorem 12 (lines 264–278):
  * `M = {x_1 x_2}` (lines 267, 273–275): `mem_monomialUpperSet_three_single_edge_pow_iff`,
    `hilbertSeriesTail_three_single_edge`, `idealHilbertCoeff_three_single_edge`,
    `idealHilbertCoeff_three_single_edge_one_ne_six`, `hilbertSeriesTail_two_single_edge_ne`.
  * `M = {x_1 x_2, x_1 x_3}` (lines 269, 275–278): `mem_monomialUpperSet_three_two_edges_pow_iff`,
    `hilbertSeriesTail_three_two_edges`, `idealHilbertCoeff_three_two_edges`.

## Formalization notes

* **Theorem 12, first claim (`main.tex` line 267)**: In `n = 3` variables with `M = {x_1 x_2}`,
  `C(2s + 2, 3) + 2 C(s + 1, 2) = 8 C(s + 2, 3) - 2 C(s + 1, 2)`, giving `(e_0, e_1, e_2, e_3) =
  (8, 2, 0, 0)` (`idealHilbertCoeff_three_single_edge`) rather than `(8, 6)`
  (`idealHilbertCoeff_three_single_edge_one_ne_six`).
* **Theorem 12, side condition `if n ≥ 2` (`main.tex` lines 267 and 269)**: Under the standing
  three-variable context (line 264), both claims write `if n ≥ 2` where the proof factors out the
  `(s - 1)`-st power; if `n` is read as variable count at `n = 2, s = 1`, `I_{2, {x_1 x_2}} =
  (x_1, x_2)^2` has `H_1 = 0 ≠ 2 t^2` (`hilbertSeriesTail_two_single_edge_ne`).
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Coordinate helpers for `Fin 3 →₀ ℕ` -/

private noncomputable def mkFin3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] private lemma mkFin3_zero (a b c : ℕ) : mkFin3 a b c 0 = a := by simp [mkFin3]
@[simp] private lemma mkFin3_one (a b c : ℕ) : mkFin3 a b c 1 = b := by simp [mkFin3]
@[simp] private lemma mkFin3_two (a b c : ℕ) : mkFin3 a b c 2 = c := by simp [mkFin3]

private lemma mkFin3_eta (α : Fin 3 →₀ ℕ) : mkFin3 (α 0) (α 1) (α 2) = α := by
  ext i; fin_cases i <;> simp

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mkFin3_le_iff {a b c : ℕ} {α : Fin 3 →₀ ℕ} :
    mkFin3 a b c ≤ α ↔ a ≤ α 0 ∧ b ≤ α 1 ∧ c ≤ α 2 := by
  rw [Finsupp.le_def, forall_fin_three, mkFin3_zero, mkFin3_one, mkFin3_two]

private lemma degree_fin_three (α : Fin 3 →₀ ℕ) : α.degree = α 0 + α 1 + α 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]

private lemma mem_finsuppAntidiag_fin_three {d : ℕ} {α : Fin 3 →₀ ℕ} :
    α ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag d ↔ α 0 + α 1 + α 2 = d := by
  rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), Fin.sum_univ_three]

private lemma sum_range_two_mul_add_two :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (2 * j + 2)) = 2 * Nat.choose (s + 1) 2
  | 0 => rfl
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_two s,
      show Nat.choose (s + 1 + 1) 2 = Nat.choose (s + 1) 1 + Nat.choose (s + 1) 2 from
        Nat.choose_succ_succ (s + 1) 1,
      Nat.choose_one_right]
    omega

/-! ### 2. Single-edge three-variable monomial ideal `I_{3, {X 0 * X 1}}` -/

section SingleEdgeThreeVars

private lemma isMonomialIdeal_three_single_edge (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦
    ⟨0, 1, Set.mem_singleton_iff.mp hp⟩

private lemma isQuadraticIdeal_three_single_edge (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rw [Set.mem_singleton_iff.mp hp]
    simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (1 : Fin 3))

private lemma isHomogeneous_three_single_edge (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}).IsHomogeneous
      (homogeneousSubmodule (Fin 3) k) :=
  (isQuadraticIdeal_three_single_edge k).isHomogeneous

private lemma mem_monomialUpperSet_three_single_edge_one_iff (k : Type*) [Field k]
    (α : Fin 3 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) ↔
      1 ≤ (α 0 + α 1) / 2 + α 2 / 2 := by
  have himg : ({X 0 * X 1} : Set (MvPolynomial (Fin 3) k)) =
      (fun e : Fin 3 × Fin 3 ↦ X e.1 * X e.2) '' {(0, 1)} := by rw [Set.image_singleton]
  rw [himg, mem_monomialUpperSet_squarefreeQuad_pairs_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro (⟨i, hi⟩ | hle)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h1 : 1 ≤ α 1 := by simpa using hle 1
      omega
  · intro h
    by_cases h2 : 2 ≤ α 2
    · exact Or.inl ⟨2, h2⟩
    · by_cases h0 : 2 ≤ α 0
      · exact Or.inl ⟨0, h0⟩
      · by_cases h1 : 2 ≤ α 1
        · exact Or.inl ⟨1, h1⟩
        · have heq : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 = mkFin3 1 1 0 := by
            simp [mkFin3]
          exact Or.inr (heq ▸ mkFin3_le_iff.mpr ⟨by omega, by omega, Nat.zero_le _⟩)

/-- Exact exponent upper-set characterization for powers of `I_{3, {X 0 * X 1}}`:
`α ∈ monomialUpperSet (I_{3, {X 0 * X 1}} ^ s)` iff `s ≤ (α 0 + α 1) / 2 + α 2 / 2`. -/
theorem mem_monomialUpperSet_three_single_edge_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 3 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) ↔
      s ≤ (α 0 + α 1) / 2 + α 2 / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_three_single_edge k)
    (fun t β ↦ t ≤ (β 0 + β 1) / 2 + β 2 / 2)
    (fun _ ↦ Nat.zero_le _) (mem_monomialUpperSet_three_single_edge_one_iff k)
    (fun {_ β γ δ} hβ hγ hle ↦ by
      have h0 : β 0 + γ 0 ≤ δ 0 := hle 0
      have h1 : β 1 + γ 1 ≤ δ 1 := hle 1
      have h2 : β 2 + γ 2 ≤ δ 2 := hle 2
      omega)
    (fun {_ δ} hs ↦ ?_) s α
  by_cases h2 : 2 ≤ δ 2
  · refine ⟨mkFin3 0 0 2, mkFin3_le_iff.mpr ⟨by omega, by omega, h2⟩, by simp, ?_⟩
    simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
  · by_cases h0 : 2 ≤ δ 0
    · refine ⟨mkFin3 2 0 0, mkFin3_le_iff.mpr ⟨h0, by omega, by omega⟩, by simp, ?_⟩
      simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
    · by_cases h1 : 2 ≤ δ 1
      · refine ⟨mkFin3 0 2 0, mkFin3_le_iff.mpr ⟨by omega, h1, by omega⟩, by simp, ?_⟩
        simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
      · refine ⟨mkFin3 1 1 0, mkFin3_le_iff.mpr ⟨by omega, by omega, by omega⟩, by simp, ?_⟩
        simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega

/-- Every exponent `α : Fin 3 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 1` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s)`. -/
theorem mem_monomialUpperSet_three_single_edge_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 3 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) := by
  rw [degree_fin_three] at hdeg
  rw [mem_monomialUpperSet_three_single_edge_pow_iff]
  omega

/-- For an exponent `α : Fin 3 →₀ ℕ` of total degree `2 * s`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s)` if and only if both
`α 0 + α 1` and `α 2` are odd. -/
theorem notMem_monomialUpperSet_three_single_edge_pow_iff_of_degree_eq (k : Type*) [Field k]
    {s : ℕ} {α : Fin 3 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) ↔
      Odd (α 0 + α 1) ∧ Odd (α 2) := by
  rw [degree_fin_three] at hdeg
  rw [mem_monomialUpperSet_three_single_edge_pow_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s` equals `2 * Nat.choose (s + 1) 2`. -/
theorem quotientHilbertFun_three_single_edge_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) (2 * s) =
      2 * Nat.choose (s + 1) 2 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_three_single_edge k).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl),
    ← sum_range_two_mul_add_two s]
  let idxSet := (Finset.range s).sigma fun j ↦ Finset.range (2 * j + 2)
  have hcard_idx : idxSet.card = ∑ j ∈ Finset.range s, (2 * j + 2) := by
    simp [idxSet, Finset.card_sigma]
  rw [← hcard_idx]
  symm
  refine Finset.card_bij (fun p _ ↦ mkFin3 p.2 (2 * p.1 + 1 - p.2) (2 * (s - 1 - p.1) + 1))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨hj, ha⟩
    rw [Finset.mem_range] at hj ha
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_three,
      mem_monomialUpperSet_three_single_edge_pow_iff]
    simp only [mkFin3_zero, mkFin3_one, mkFin3_two]
    omega
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hj₁, ha₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hj₂, ha₂⟩
    rw [Finset.mem_range] at hj₁ ha₁ hj₂ ha₂
    have he0 : p₁.2 = p₂.2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
    have he1 : 2 * p₁.1 + 1 - p₁.2 = 2 * p₂.1 + 1 - p₂.2 := by
      simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
    exact Sigma.ext (by omega) (heq_of_eq he0)
  · rcases Finset.mem_filter.mp hα with ⟨hanti, hnot⟩
    have hsum : α 0 + α 1 + α 2 = 2 * s := mem_finsuppAntidiag_fin_three.mp hanti
    rw [mem_monomialUpperSet_three_single_edge_pow_iff] at hnot
    refine ⟨⟨(α 0 + α 1) / 2, α 0⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · dsimp only
      conv_rhs => rw [← mkFin3_eta α]
      congr 1 <;> omega

/-- In every degree `i ≥ 2 * s + 1`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s` vanishes. -/
theorem quotientHilbertFun_three_single_edge_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_three_single_edge k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_three_single_edge_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}` equals `2 * Nat.choose (s + 1) 2 * X ^ (2 * s)`. -/
theorem hilbertSeriesTail_three_single_edge (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) s =
      Polynomial.C (2 * (Nat.choose (s + 1) 2 : ℤ)) * Polynomial.X ^ (2 * s) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul (isHomogeneous_three_single_edge k)
    (quotientHilbertFun_three_single_edge_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_three_single_edge_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 3) k ⧸ squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s` equals
`Nat.choose (2 * s + 2) 3 + 2 * Nat.choose (s + 1) 2`. -/
theorem finrank_quotient_three_single_edge_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 3) k ⧸ squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) =
      Nat.choose (2 * s + 2) 3 + 2 * Nat.choose (s + 1) 2 := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_three_single_edge k)
    (isQuadraticIdeal_three_single_edge k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_three_single_edge k s, show 2 * s - 1 + 3 = 2 * s + 2 by omega] at hcast
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hcast
  exact_mod_cast hcast

/-- Repaired Hilbert coefficients `(e_0, e_1, e_2, e_3) = (8, 2, 0, 0)` of the three-variable
single-edge quadratic monomial ideal `squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}`. -/
theorem idealHilbertCoeff_three_single_edge (k : Type*) [Field k] :
    idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) 0 = 8 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) 1 = 2 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) 2 = 0 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) 3 = 0 := by
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 8 | 1 => 2 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank k
        (MvPolynomial (Fin 3) k ⧸ squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} ^ s) : ℤ) =
        ∑ i ∈ Finset.range (3 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 3 - i - 1) (3 - i) : ℤ) := by
    refine ⟨1, le_rfl, fun s hs ↦ ?_⟩
    rw [finrank_quotient_three_single_edge_pow k hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * s + 2 = 2 * s - 1 + 3 by omega, choose_two_mul_sub_one_add_three hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 3 - 0 - 1 = s + 2 by omega, show s + 3 - 1 - 1 = s + 1 by omega]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 3) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq (isHomogeneous_three_single_edge k) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide), hcoeff (by decide)⟩

/-- All Hilbert coefficients `e_i` (`i ≤ 3`) of `squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}` are
nonnegative. -/
theorem idealHilbertCoeff_three_single_edge_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 3) :
    0 ≤ idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1}) i := by
  obtain ⟨h0, h1, h2, h3⟩ := idealHilbertCoeff_three_single_edge k
  interval_cases i <;> omega

/-- Over `ℚ`, the first Hilbert coefficient `e_1` of
`squarefreeQuadMonomialIdeal ℚ 3 {X 0 * X 1}` is not equal to `6` (it equals `2`). -/
theorem idealHilbertCoeff_three_single_edge_one_ne_six :
    idealHilbertCoeff ℚ 3 (squarefreeQuadMonomialIdeal ℚ 3 {X 0 * X 1}) 1 ≠ 6 := by
  rw [(idealHilbertCoeff_three_single_edge ℚ).2.1]
  decide

/-- In `n = 2` variables, `squarefreeQuadMonomialIdeal k 2 {X 0 * X 1}` coincides with the full
Veronese square `idealOfVars (Fin 2) k ^ 2`, so its high-degree Hilbert series tail `H_s` vanishes
for every `s : ℕ`. -/
@[simp]
theorem hilbertSeriesTail_two_single_edge (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 2 (squarefreeQuadMonomialIdeal k 2 {X 0 * X 1}) s = 0 := by
  have hset : ({X 0 * X 1} : Set (MvPolynomial (Fin 2) k)) =
      {p | ∃ i j : Fin 2, i < j ∧ p = X i * X j} := by
    ext p
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hp ↦ ⟨0, 1, by decide, hp⟩, ?_⟩
    rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
  rw [hset, squarefreeQuadMonomialIdeal_all_pairs k 2, hilbertSeriesTail_idealOfVars_sq]

/-- Concrete witness at `n = 2, s = 1` over `ℚ` showing that the three-variable tail formula
`2 * Nat.choose (s + 1) 2 * X ^ (2 * s)` does not extend to `n = 2` variables. -/
theorem hilbertSeriesTail_two_single_edge_ne :
    hilbertSeriesTail ℚ 2 (squarefreeQuadMonomialIdeal ℚ 2 {X 0 * X 1}) 1 ≠
      Polynomial.C (2 * (Nat.choose 2 2 : ℤ)) * Polynomial.X ^ 2 := by
  rw [hilbertSeriesTail_two_single_edge ℚ 1]
  intro heq
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 2) heq
  rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul_X_pow,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
  norm_num at hc

end SingleEdgeThreeVars

/-! ### 3. Two-edge three-variable monomial ideal `I_{3, {X 0 * X 1, X 0 * X 2}}` -/

section TwoEdgesThreeVars

private lemma isMonomialIdeal_three_two_edges (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦ by
    rcases hp with rfl | rfl
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩

private lemma isQuadraticIdeal_three_two_edges (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rcases hp with rfl | rfl
    · simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (1 : Fin 3))
    · simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (2 : Fin 3))

private lemma isHomogeneous_three_two_edges (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}).IsHomogeneous
      (homogeneousSubmodule (Fin 3) k) :=
  (isQuadraticIdeal_three_two_edges k).isHomogeneous

private lemma mem_monomialUpperSet_three_two_edges_one_iff (k : Type*) [Field k]
    (α : Fin 3 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) ↔
      1 ≤ (α 0 + α 1 + α 2) / 2 ∧ 1 ≤ α 0 + α 1 / 2 + α 2 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2} : Set (MvPolynomial (Fin 3) k)) =
      (fun e : Fin 3 × Fin 3 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2)} := by
    rw [Set.image_insert_eq, Set.image_singleton]
  rw [himg, mem_monomialUpperSet_squarefreeQuad_pairs_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (⟨i, hi⟩ | hle | hle)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h1 : 1 ≤ α 1 := by simpa using hle 1
      omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h2 : 1 ≤ α 2 := by simpa using hle 2
      omega
  · rintro ⟨hdeg, hinv⟩
    by_cases h1 : 2 ≤ α 1
    · exact Or.inl ⟨1, h1⟩
    · by_cases h2 : 2 ≤ α 2
      · exact Or.inl ⟨2, h2⟩
      · by_cases hb1 : 1 ≤ α 1
        · have heq : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 = mkFin3 1 1 0 := by
            simp [mkFin3]
          exact Or.inr (Or.inl (heq ▸ mkFin3_le_iff.mpr ⟨by omega, hb1, Nat.zero_le _⟩))
        · by_cases hc1 : 1 ≤ α 2
          · have heq : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 = mkFin3 1 0 1 := by
              simp [mkFin3]
            exact Or.inr (Or.inr (heq ▸ mkFin3_le_iff.mpr ⟨by omega, Nat.zero_le _, hc1⟩))
          · exact Or.inl ⟨0, by omega⟩

/-- Exact exponent upper-set characterization for powers of `I_{3, {X 0 * X 1, X 0 * X 2}}`:
`α ∈ monomialUpperSet (I_{3, {X 0 * X 1, X 0 * X 2}} ^ s)` iff `s ≤ (α 0 + α 1 + α 2) / 2` and
`s ≤ α 0 + α 1 / 2 + α 2 / 2`. -/
theorem mem_monomialUpperSet_three_two_edges_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 3 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2) / 2 ∧ s ≤ α 0 + α 1 / 2 + α 2 / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_three_two_edges k)
    (fun t β ↦ t ≤ (β 0 + β 1 + β 2) / 2 ∧ t ≤ β 0 + β 1 / 2 + β 2 / 2)
    (fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩) (mem_monomialUpperSet_three_two_edges_one_iff k)
    (fun {_ β γ δ} ⟨hs1, hs2⟩ ⟨h1_1, h1_2⟩ hle ↦ by
      have h0 : β 0 + γ 0 ≤ δ 0 := hle 0
      have h1 : β 1 + γ 1 ≤ δ 1 := hle 1
      have h2 : β 2 + γ 2 ≤ δ 2 := hle 2
      omega)
    (fun {_ δ} ⟨hdeg, hinv⟩ ↦ ?_) s α
  by_cases h1 : 2 ≤ δ 1
  · refine ⟨mkFin3 0 2 0, mkFin3_le_iff.mpr ⟨by omega, h1, by omega⟩, by simp, ?_⟩
    simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
  · by_cases h2 : 2 ≤ δ 2
    · refine ⟨mkFin3 0 0 2, mkFin3_le_iff.mpr ⟨by omega, by omega, h2⟩, by simp, ?_⟩
      simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
    · by_cases hb1 : 1 ≤ δ 1
      · refine ⟨mkFin3 1 1 0, mkFin3_le_iff.mpr ⟨by omega, hb1, by omega⟩, by simp, ?_⟩
        simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
      · by_cases hc1 : 1 ≤ δ 2
        · refine ⟨mkFin3 1 0 1, mkFin3_le_iff.mpr ⟨by omega, by omega, hc1⟩, by simp, ?_⟩
          simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega
        · refine ⟨mkFin3 2 0 0, mkFin3_le_iff.mpr ⟨by omega, by omega, by omega⟩, by simp, ?_⟩
          simp only [Finsupp.tsub_apply, mkFin3_zero, mkFin3_one, mkFin3_two]; omega

/-- Every exponent `α : Fin 3 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 1` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s)`. -/
theorem mem_monomialUpperSet_three_two_edges_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 3 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) := by
  rw [degree_fin_three] at hdeg
  rw [mem_monomialUpperSet_three_two_edges_pow_iff]
  omega

/-- For an exponent `α : Fin 3 →₀ ℕ` of total degree `2 * s`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s)` if and only if
`α 0 = 0` and both `α 1` and `α 2` are odd. -/
theorem notMem_monomialUpperSet_three_two_edges_pow_iff_of_degree_eq (k : Type*) [Field k]
    {s : ℕ} {α : Fin 3 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) ↔
      α 0 = 0 ∧ Odd (α 1) ∧ Odd (α 2) := by
  rw [degree_fin_three] at hdeg
  rw [mem_monomialUpperSet_three_two_edges_pow_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s` equals `s`. -/
theorem quotientHilbertFun_three_two_edges_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) (2 * s) =
      s := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_three_two_edges k).pow s) (2 * s)
      (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  conv_rhs => rw [← Finset.card_range s]
  symm
  refine Finset.card_bij (fun j _ ↦ mkFin3 0 (2 * j + 1) (2 * (s - 1 - j) + 1))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun α hα ↦ ?_)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_three,
      mem_monomialUpperSet_three_two_edges_pow_iff]
    simp only [mkFin3_zero, mkFin3_one, mkFin3_two]
    omega
  · have he1 : 2 * j₁ + 1 = 2 * j₂ + 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
    omega
  · rcases Finset.mem_filter.mp hα with ⟨hanti, hnot⟩
    have hsum : α 0 + α 1 + α 2 = 2 * s := mem_finsuppAntidiag_fin_three.mp hanti
    rw [mem_monomialUpperSet_three_two_edges_pow_iff] at hnot
    refine ⟨α 1 / 2, Finset.mem_range.mpr (by omega), ?_⟩
    conv_rhs => rw [← mkFin3_eta α]
    congr 1 <;> omega

/-- In every degree `i ≥ 2 * s + 1`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s` vanishes. -/
theorem quotientHilbertFun_three_two_edges_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_three_two_edges k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_three_two_edges_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}` equals `s * X ^ (2 * s)`. -/
theorem hilbertSeriesTail_three_two_edges (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) s =
      Polynomial.C (s : ℤ) * Polynomial.X ^ (2 * s) :=
  hilbertSeriesTail_eq_C_mul_X_pow_two_mul (isHomogeneous_three_two_edges k)
    (quotientHilbertFun_three_two_edges_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_three_two_edges_of_gt k s hi)

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 3) k ⧸ squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s` equals
`Nat.choose (2 * s + 2) 3 + s`. -/
theorem finrank_quotient_three_two_edges_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 3) k ⧸ squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) =
      Nat.choose (2 * s + 2) 3 + s := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_three_two_edges k)
    (isQuadraticIdeal_three_two_edges k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_three_two_edges k s, show 2 * s - 1 + 3 = 2 * s + 2 by omega] at hcast
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hcast
  exact_mod_cast hcast

/-- Exact Hilbert coefficients `(e_0, e_1, e_2, e_3) = (8, 4, 1, 0)` of the three-variable
two-edge quadratic monomial ideal `squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}`. -/
theorem idealHilbertCoeff_three_two_edges (k : Type*) [Field k] :
    idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) 0 = 8 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) 1 = 4 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) 2 = 1 ∧
      idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) 3 = 0 := by
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 8 | 1 => 4 | 2 => 1 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank k
        (MvPolynomial (Fin 3) k ⧸
          squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2} ^ s) : ℤ) =
        ∑ i ∈ Finset.range (3 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 3 - i - 1) (3 - i) : ℤ) := by
    refine ⟨1, le_rfl, fun s hs ↦ ?_⟩
    rw [finrank_quotient_three_two_edges_pow k hs, Nat.cast_add,
      show 2 * s + 2 = 2 * s - 1 + 3 by omega, choose_two_mul_sub_one_add_three hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 3 - 0 - 1 = s + 2 by omega, show s + 3 - 1 - 1 = s + 1 by omega,
      show s + 3 - 2 - 1 = s by omega, show 3 - 2 = 1 from rfl, Nat.choose_one_right]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 3) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq (isHomogeneous_three_two_edges k) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide), hcoeff (by decide)⟩

/-- All Hilbert coefficients `e_i` (`i ≤ 3`) of
`squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}` are nonnegative. -/
theorem idealHilbertCoeff_three_two_edges_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 3) :
    0 ≤ idealHilbertCoeff k 3 (squarefreeQuadMonomialIdeal k 3 {X 0 * X 1, X 0 * X 2}) i := by
  obtain ⟨h0, h1, h2, h3⟩ := idealHilbertCoeff_three_two_edges k
  interval_cases i <;> omega

end TwoEdgesThreeVars

end Papers.arxiv_2311_02860
