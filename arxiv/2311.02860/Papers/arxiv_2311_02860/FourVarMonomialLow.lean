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

public import Papers.arxiv_2311_02860.ThreeVarMonomial

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Four-Variable Quadratic Monomial Ideals: Cases 1–4

Unconditional resolution of the first four intermediate cases of Conjecture 4 from Section 3
(lines 280–295) of Ralf Fröberg, *Hilbert coefficients of quadratic algebras*
(`arXiv:2311.02860v1`), under standard Lean axioms: `M = {x_1 x_2}`, `M = {x_1 x_2, x_1 x_3}`,
`M = {x_1 x_2, x_3 x_4}`, and `M = {x_1 x_2, x_1 x_3, x_2 x_3}` in `k[x_1, x_2, x_3, x_4]`.

## Main declarations

* `Papers.«arxiv-2311.02860».mkFin4`,
  `Papers.«arxiv-2311.02860».mkFin4_eta`,
  `Papers.«arxiv-2311.02860».mkFin4_le_iff`,
  `Papers.«arxiv-2311.02860».degree_fin_four`,
  `Papers.«arxiv-2311.02860».mem_finsuppAntidiag_fin_four`,
  `Papers.«arxiv-2311.02860».hilbertCoeff_four_of_finrank_eq`: four-variable exponent helpers and
  Hilbert–Samuel coefficient extraction lemma.
* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_single_edge_pow_iff`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_four_single_edge`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_single_edge`: unconditional proof of Case 1
  (`M = {X 0 * X 1}`, tail `(2s^3 + 5s^2 + 3s)/2 t^{2s} + 2 C(s + 2, 3) t^{2s + 1}`,
  coefficients `(16, 4, 0, 0, 0)`).
* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_two_edges_adj_pow_iff`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_four_two_edges_adj`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_two_edges_adj`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_two_edges_adj_one_ne_sixteen`: unconditional
  proof of Case 2 (`M = {X 0 * X 1, X 0 * X 2}`, tail `4 C(s + 2, 3) t^{2s} + C(s + 1, 2) t^{2s+1}`,
  repaired coefficients `(16, 8, 2, 0, 0)` with `ℚ` refutation `e_1 ≠ 16`).
* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_two_edges_disj_pow_iff`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_four_two_edges_disj`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_two_edges_disj`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_two_edges_disj_one_ne_sixteen`: unconditional
  proof of Case 3 (`M = {X 0 * X 1, X 2 * X 3}`, tail `4 C(s + 2, 3) t^{2s}`, repaired
  coefficients `(16, 8, 1, 0, 0)` with `ℚ` refutation `e_1 ≠ 16`).
* `Papers.«arxiv-2311.02860».mem_monomialUpperSet_four_triangle_pow_iff`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_four_triangle`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_four_triangle`: unconditional proof of Case 4
  (`M = {X 0 * X 1, X 0 * X 2, X 1 * X 2}`, tail `s(s + 1)(4s + 5)/6 t^{2s}`, coefficients
  `(16, 8, 0, 0, 0)`).

## Source correspondence

* `arXiv:2311.02860v1`, Section 3, Conjecture 4, items 1–4 (lines 280–295):
  * Item 1 (line 285): `hilbertSeriesTail_four_single_edge`, `idealHilbertCoeff_four_single_edge`.
  * Item 2 (lines 288–289): `hilbertSeriesTail_four_two_edges_adj`,
    `idealHilbertCoeff_four_two_edges_adj`, `idealHilbertCoeff_four_two_edges_adj_one_ne_sixteen`.
  * Item 3 (lines 291–292): `hilbertSeriesTail_four_two_edges_disj`,
    `idealHilbertCoeff_four_two_edges_disj`, `idealHilbertCoeff_four_two_edges_disj_one_ne_sixteen`.
  * Item 4 (lines 294–295): `hilbertSeriesTail_four_triangle`, `idealHilbertCoeff_four_triangle`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Coordinate helpers and shared counting lemmas for `Fin 4 →₀ ℕ` -/

/-- Construct a four-variable exponent tuple `Fin 4 →₀ ℕ` from its four entries. -/
noncomputable def mkFin4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

lemma mkFin4_def (a b c d : ℕ) :
    mkFin4 a b c d =
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d := by
  rfl

@[simp] theorem mkFin4_zero (a b c d : ℕ) : mkFin4 a b c d 0 = a := by simp [mkFin4_def]
@[simp] theorem mkFin4_one (a b c d : ℕ) : mkFin4 a b c d 1 = b := by simp [mkFin4_def]
@[simp] theorem mkFin4_two (a b c d : ℕ) : mkFin4 a b c d 2 = c := by simp [mkFin4_def]
@[simp] theorem mkFin4_three (a b c d : ℕ) : mkFin4 a b c d 3 = d := by simp [mkFin4_def]

/-- Eta expansion for a four-variable exponent tuple `α : Fin 4 →₀ ℕ`. -/
theorem mkFin4_eta (α : Fin 4 →₀ ℕ) : mkFin4 (α 0) (α 1) (α 2) (α 3) = α := by
  ext i; fin_cases i <;> simp

private lemma forall_fin_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Coordinatewise order characterization for `mkFin4 a b c d ≤ α`. -/
theorem mkFin4_le_iff {a b c d : ℕ} {α : Fin 4 →₀ ℕ} :
    mkFin4 a b c d ≤ α ↔ a ≤ α 0 ∧ b ≤ α 1 ∧ c ≤ α 2 ∧ d ≤ α 3 := by
  rw [Finsupp.le_def, forall_fin_four, mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]

private lemma fin4_add_le_coords {β γ δ : Fin 4 →₀ ℕ} (hle : β + γ ≤ δ) :
    β 0 + γ 0 ≤ δ 0 ∧ β 1 + γ 1 ≤ δ 1 ∧ β 2 + γ 2 ≤ δ 2 ∧ β 3 + γ 3 ≤ δ 3 :=
  ⟨hle 0, hle 1, hle 2, hle 3⟩

/-- Degree of a four-variable exponent tuple `α : Fin 4 →₀ ℕ` as the sum of its entries. -/
theorem degree_fin_four (α : Fin 4 →₀ ℕ) : α.degree = α 0 + α 1 + α 2 + α 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four, add_assoc, add_assoc, ← add_assoc (α 1),
    ← add_assoc (α 0)]

/-- Membership characterization for `(Finset.univ : Finset (Fin 4)).finsuppAntidiag d`. -/
theorem mem_finsuppAntidiag_fin_four {d : ℕ} {α : Fin 4 →₀ ℕ} :
    α ∈ (Finset.univ : Finset (Fin 4)).finsuppAntidiag d ↔ α 0 + α 1 + α 2 + α 3 = d := by
  rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), Fin.sum_univ_four]

/-- Extract all five Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4)` in `n = 4` variables from an
eventual binomial-basis dimension formula for `MvPolynomial (Fin 4) k ⧸ I ^ s`. -/
theorem hilbertCoeff_four_of_finrank_eq {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 4) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 4) k))
    [IsArtinianRing (MvPolynomial (Fin 4) k ⧸ I)] (e0 e1 e2 e3 e4 : ℤ)
    (hfin : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank k (MvPolynomial (Fin 4) k ⧸ I ^ s) : ℤ) =
        e0 * (Nat.choose (s + 3) 4 : ℤ) - e1 * (Nat.choose (s + 2) 3 : ℤ) +
          e2 * (Nat.choose (s + 1) 2 : ℤ) - e3 * (s : ℤ) + e4) :
    idealHilbertCoeff k 4 I 0 = e0 ∧
      idealHilbertCoeff k 4 I 1 = e1 ∧
      idealHilbertCoeff k 4 I 2 = e2 ∧
      idealHilbertCoeff k 4 I 3 = e3 ∧
      idealHilbertCoeff k 4 I 4 = e4 := by
  let e : ℕ → ℤ := fun i ↦ match i with
    | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | _ => 0
  obtain ⟨s₀, hs₀, hs_eq⟩ := hfin
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank k (MvPolynomial (Fin 4) k ⧸ I ^ s) : ℤ) =
        ∑ i ∈ Finset.range (4 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 4 - i - 1) (4 - i) : ℤ) := by
    refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
    rw [hs_eq s hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 4 - 0 - 1 = s + 3 by omega, show s + 4 - 1 - 1 = s + 2 by omega,
      show s + 4 - 2 - 1 = s + 1 by omega, show s + 4 - 3 - 1 = s by omega,
      show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl, Nat.choose_one_right,
      Nat.choose_zero_right]
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 4) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq hI hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide),
    hcoeff (by decide), hcoeff (by decide)⟩

private lemma sum_range_add_one :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (j + 1)) = Nat.choose (s + 1) 2
  | 0 => rfl
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_one s,
      show Nat.choose (s + 1 + 1) 2 = Nat.choose (s + 1) 1 + Nat.choose (s + 1) 2 from
        Nat.choose_succ_succ (s + 1) 1,
      Nat.choose_one_right]
    omega

private lemma sum_range_two_mul_add_two_eq :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (2 * j + 2)) = 2 * Nat.choose (s + 1) 2
  | 0 => rfl
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_two_eq s,
      show Nat.choose (s + 1 + 1) 2 = Nat.choose (s + 1) 1 + Nat.choose (s + 1) 2 from
        Nat.choose_succ_succ (s + 1) 1,
      Nat.choose_one_right]
    omega

private lemma two_mul_choose_add_one_two :
    ∀ s : ℕ, 2 * (Nat.choose (s + 1) 2 : ℤ) = (s : ℤ) * ((s : ℤ) + 1)
  | 0 => rfl
  | s + 1 => by
    rw [Nat.choose_succ_succ (s + 1) 1, Nat.choose_one_right, Nat.cast_add, mul_add]
    have ih := two_mul_choose_add_one_two s
    push_cast at ih ⊢
    linarith

private lemma six_mul_choose_add_two_three :
    ∀ s : ℕ, 6 * (Nat.choose (s + 2) 3 : ℤ) = (s : ℤ) * ((s : ℤ) + 1) * ((s : ℤ) + 2)
  | 0 => rfl
  | s + 1 => by
    rw [Nat.choose_succ_succ (s + 2) 2, Nat.cast_add, mul_add]
    have ih := six_mul_choose_add_two_three s
    have h2 := two_mul_choose_add_one_two (s + 1)
    push_cast at ih h2 ⊢
    linarith

private lemma card_filter_zero_odd_odd_parity_fin4 (s off : ℕ) (hoff : off ≤ 1) :
    ((Finset.univ.finsuppAntidiag (2 * s + off)).filter
      fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = off).card =
      Nat.choose (s + 1) 2 := by
  classical
  rw [← sum_range_add_one s]
  let idxSet := (Finset.range s).sigma fun j ↦ Finset.range (j + 1)
  have hcard_idx : idxSet.card = ∑ j ∈ Finset.range s, (j + 1) := by
    simp [idxSet, Finset.card_sigma]
  rw [← hcard_idx]
  refine (Finset.card_bij
    (fun p _ ↦ mkFin4 0 (2 * p.2 + 1) (2 * (p.1 - p.2) + 1) (2 * (s - 1 - p.1) + off))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hj, hm⟩
    rw [Finset.mem_range] at hj hm
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    refine ⟨by omega, trivial, by omega, by omega, by omega⟩
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hj₁, hm₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hj₂, hm₂⟩
    rw [Finset.mem_range] at hj₁ hm₁ hj₂ hm₂
    have he1 : 2 * p₁.2 + 1 = 2 * p₂.2 + 1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : 2 * (p₁.1 - p₁.2) + 1 = 2 * (p₂.1 - p₂.2) + 1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h0, h1, h2, h3⟩
    have hsum : α 0 + α 1 + α 2 + α 3 = 2 * s + off := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨⟨α 1 / 2 + α 2 / 2, α 1 / 2⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · dsimp only
      conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> omega

/-- Count of degree-`(2 * s + 1)` four-variable tuples with `α 0 = 0` and all remaining
coordinates odd equals `Nat.choose (s + 1) 2`. -/
theorem card_filter_zero_odd_odd_odd_fin4 (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s + 1)).filter
      fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1).card =
      Nat.choose (s + 1) 2 :=
  card_filter_zero_odd_odd_parity_fin4 s 1 (by decide)

/-- Count of degree-`(2 * s)` four-variable tuples with `α 0 = 0`, `α 1` and `α 2` odd, and `α 3`
even equals `Nat.choose (s + 1) 2`. -/
theorem card_filter_zero_odd_odd_even_fin4 (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 0).card =
      Nat.choose (s + 1) 2 :=
  card_filter_zero_odd_odd_parity_fin4 s 0 (by decide)

private lemma sum_range_choose_two_mul_add_three_mul_six :
    ∀ s : ℕ, 6 * (∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2) = s * (s + 1) * (4 * s + 5)
  | 0 => rfl
  | s + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_range_choose_two_mul_add_three_mul_six s]
    have hch : 2 * Nat.choose (2 * s + 3) 2 = (2 * s + 3) * (2 * s + 2) := by
      rw [Nat.choose_two_right, show 2 * s + 3 - 1 = 2 * s + 2 by omega]
      exact Nat.mul_div_cancel' ⟨(2 * s + 3) * (s + 1), by ring⟩
    have hch6 : 6 * Nat.choose (2 * s + 3) 2 = 3 * ((2 * s + 3) * (2 * s + 2)) := by omega
    rw [hch6]
    ring

private lemma card_filter_sum3_odd_d_odd_fin4 (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1 + α 2) % 2 = 1 ∧ α 3 % 2 = 1).card =
      ∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2 := by
  classical
  let idxSet := (Finset.range s).sigma
    fun j ↦ (Finset.univ : Finset (Fin 3)).finsuppAntidiag (2 * j + 1)
  have hcard_idx : idxSet.card = ∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
      show 3 + (2 * j + 1) - 1 = 2 * j + 3 by omega,
      Nat.choose_symm_of_eq_add (by omega : 2 * j + 3 = (2 * j + 1) + 2)]
  rw [← hcard_idx]
  refine (Finset.card_bij
    (fun p _ ↦ mkFin4 (p.2 0) (p.2 1) (p.2 2) (2 * (s - 1 - p.1) + 1))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hj, hβ⟩
    rw [Finset.mem_range] at hj
    have hβ_sum : p.2 0 + p.2 1 + p.2 2 = 2 * p.1 + 1 := by
      rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), Fin.sum_univ_three]
        at hβ
      exact hβ
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    omega
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hj₁, hβ₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hj₂, hβ₂⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have he0 : p₁.2 0 = p₂.2 0 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have he1 : p₁.2 1 = p₂.2 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : p₁.2 2 = p₂.2 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    have he3 : 2 * (s - 1 - p₁.1) + 1 = 2 * (s - 1 - p₂.1) + 1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) heq
    have hβ_eq : p₁.2 = p₂.2 := by ext i; fin_cases i <;> assumption
    exact Sigma.ext (by omega) (heq_of_eq hβ_eq)
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h123, h3⟩
    have hsum : α 0 + α 1 + α 2 + α 3 = 2 * s := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨⟨(α 0 + α 1 + α 2) / 2, Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) +
      Finsupp.single 2 (α 2)⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_finsuppAntidiag,
        and_iff_left (Finset.subset_univ _), Fin.sum_univ_three]
      dsimp only
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, add_zero, zero_add]
      omega
    · dsimp only
      conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> first | simp | omega

/-! ### 2. Case 1: Single-edge four-variable monomial ideal `I_{4, {X 0 * X 1}}` -/

section Case1SingleEdge

private lemma isMonomialIdeal_four_single_edge (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦
    ⟨0, 1, Set.mem_singleton_iff.mp hp⟩

private lemma isQuadraticIdeal_four_single_edge (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rw [Set.mem_singleton_iff.mp hp]
    simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (1 : Fin 4))

private lemma isHomogeneous_four_single_edge (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}).IsHomogeneous
      (homogeneousSubmodule (Fin 4) k) :=
  (isQuadraticIdeal_four_single_edge k).isHomogeneous

private lemma mem_monomialUpperSet_four_single_edge_one_iff (k : Type*) [Field k]
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) ↔
      1 ≤ (α 0 + α 1) / 2 + α 2 / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1)} := by rw [Set.image_singleton]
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
    · by_cases h3 : 2 ≤ α 3
      · exact Or.inl ⟨3, h3⟩
      · by_cases h0 : 2 ≤ α 0
        · exact Or.inl ⟨0, h0⟩
        · by_cases h1 : 2 ≤ α 1
          · exact Or.inl ⟨1, h1⟩
          · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 = mkFin4 1 1 0 0 := by
              ext i; fin_cases i <;> simp
            exact Or.inr (heq ▸ mkFin4_le_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)

/-- Exact exponent upper-set characterization for powers of `I_{4, {X 0 * X 1}}`:
`α ∈ monomialUpperSet (I_{4, {X 0 * X 1}} ^ s)` iff
`s ≤ (α 0 + α 1) / 2 + α 2 / 2 + α 3 / 2`. -/
theorem mem_monomialUpperSet_four_single_edge_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) ↔
      s ≤ (α 0 + α 1) / 2 + α 2 / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_four_single_edge k)
    (fun t β ↦ t ≤ (β 0 + β 1) / 2 + β 2 / 2 + β 3 / 2)
    (fun _ ↦ Nat.zero_le _) (mem_monomialUpperSet_four_single_edge_one_iff k)
    (fun {_ _ _ _} _ _ hle ↦ by have := fin4_add_le_coords hle; omega)
    (fun {_ δ} hs ↦ ?_) s α
  by_cases h2 : 2 ≤ δ 2
  · exact ⟨mkFin4 0 0 2 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h3 : 2 ≤ δ 3
  · exact ⟨mkFin4 0 0 0 2, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h0 : 2 ≤ δ 0
  · exact ⟨mkFin4 2 0 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h1 : 2 ≤ δ 1
  · exact ⟨mkFin4 0 2 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  exact ⟨mkFin4 1 1 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩

/-- Every exponent `α : Fin 4 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 2` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s)`. -/
theorem mem_monomialUpperSet_four_single_edge_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 2 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_single_edge_pow_iff]
  omega

/-- For an exponent `α : Fin 4 →₀ ℕ` of total degree `2 * s + 1`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s)` if and only if
`α 0 + α 1`, `α 2`, and `α 3` are all odd. -/
theorem notMem_monomialUpperSet_four_single_edge_pow_iff_of_degree_eq_add_one (k : Type*) [Field k]
    {s : ℕ} {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s + 1) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) ↔
      Odd (α 0 + α 1) ∧ Odd (α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_single_edge_pow_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
  omega

private lemma sum_range_case1_add :
    ∀ s : ℕ, (∑ k ∈ Finset.range s, (s - k) * (2 * k + 2)) = 2 * Nat.choose (s + 2) 3
  | 0 => rfl
  | s + 1 => by
    have hsplit : (∑ k ∈ Finset.range (s + 1), (s + 1 - k) * (2 * k + 2)) =
        (∑ k ∈ Finset.range s, (s - k) * (2 * k + 2)) +
          ∑ k ∈ Finset.range (s + 1), (2 * k + 2) := by
      rw [Finset.sum_range_succ, show s + 1 - s = 1 by omega, one_mul,
        Finset.sum_range_succ (fun k ↦ 2 * k + 2)]
      have hshift : ∑ k ∈ Finset.range s, (s + 1 - k) * (2 * k + 2) =
          ∑ k ∈ Finset.range s, ((s - k) * (2 * k + 2) + (2 * k + 2)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [show s + 1 - k = (s - k) + 1 by omega, add_mul, one_mul]
      rw [hshift, Finset.sum_add_distrib]
      omega
    rw [hsplit, sum_range_case1_add s, sum_range_two_mul_add_two_eq (s + 1),
      Nat.choose_succ_succ (s + 2) 2]
    ring

private lemma sum_range_six_mul_add_five :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (6 * k + 5)) = 3 * n ^ 2 + 2 * n
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_six_mul_add_five n]; ring

private lemma sum_range_case1_even_mul_two :
    ∀ s : ℕ,
      2 * (∑ k ∈ Finset.range s, (s - k) * (6 * k + 5)) = 2 * s ^ 3 + 5 * s ^ 2 + 3 * s
  | 0 => rfl
  | s + 1 => by
    have hsplit : (∑ k ∈ Finset.range (s + 1), (s + 1 - k) * (6 * k + 5)) =
        (∑ k ∈ Finset.range s, (s - k) * (6 * k + 5)) +
          ∑ k ∈ Finset.range (s + 1), (6 * k + 5) := by
      rw [Finset.sum_range_succ, show s + 1 - s = 1 by omega, one_mul,
        Finset.sum_range_succ (fun k ↦ 6 * k + 5)]
      have hshift : ∑ k ∈ Finset.range s, (s + 1 - k) * (6 * k + 5) =
          ∑ k ∈ Finset.range s, ((s - k) * (6 * k + 5) + (6 * k + 5)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [show s + 1 - k = (s - k) + 1 by omega, add_mul, one_mul]
      rw [hshift, Finset.sum_add_distrib]
      omega
    rw [hsplit, mul_add, sum_range_case1_even_mul_two s, sum_range_six_mul_add_five (s + 1)]
    ring

private lemma card_case1_even_odd_odd (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 0 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1).card =
      ∑ k ∈ Finset.range s, (s - k) * (2 * k + 1) := by
  classical
  let idxSet := (Finset.range s).sigma fun k ↦ (Finset.range (s - k)).sigma fun j ↦
    Finset.range (2 * k + 1)
  have hcard_idx : idxSet.card = ∑ k ∈ Finset.range s, (s - k) * (2 * k + 1) := by
    simp only [idxSet, Finset.card_sigma, Finset.card_range, Finset.sum_const, smul_eq_mul]
  rw [← hcard_idx]
  refine (Finset.card_bij
    (fun p _ ↦ mkFin4 p.2.2 (2 * p.1 - p.2.2) (2 * p.2.1 + 1) (2 * (s - 1 - p.1 - p.2.1) + 1))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
    rcases Finset.mem_sigma.mp hj with ⟨hj, ha⟩
    rw [Finset.mem_range] at hk hj ha
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    omega
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hk₁, hj₁⟩
    rcases Finset.mem_sigma.mp hj₁ with ⟨hj₁, ha₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hk₂, hj₂⟩
    rcases Finset.mem_sigma.mp hj₂ with ⟨hj₂, ha₂⟩
    rw [Finset.mem_range] at hk₁ hj₁ ha₁ hk₂ hj₂ ha₂
    have he0 : p₁.2.2 = p₂.2.2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have he1 : 2 * p₁.1 - p₁.2.2 = 2 * p₂.1 - p₂.2.2 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : 2 * p₁.2.1 + 1 = 2 * p₂.2.1 + 1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    have hk_eq : p₁.1 = p₂.1 := by omega
    have hj_eq : p₁.2.1 = p₂.2.1 := by omega
    refine Sigma.ext hk_eq ?_
    rw [hk_eq] at *
    exact heq_of_eq (Sigma.ext hj_eq (heq_of_eq he0))
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h01, h2, h3⟩
    have hsum : α 0 + α 1 + α 2 + α 3 = 2 * s := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨⟨(α 0 + α 1) / 2, ⟨α 2 / 2, α 0⟩⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · dsimp only
      conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> omega

private lemma card_case1_odd_a_b (s off : ℕ) (hoff : off ≤ 1) :
    ((Finset.univ.finsuppAntidiag (2 * s + off)).filter
      fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = off).card =
      ∑ k ∈ Finset.range s, (s - k) * (2 * k + 2) := by
  classical
  let idxSet := (Finset.range s).sigma fun k ↦ (Finset.range (s - k)).sigma fun j ↦
    Finset.range (2 * k + 2)
  have hcard_idx : idxSet.card = ∑ k ∈ Finset.range s, (s - k) * (2 * k + 2) := by
    simp only [idxSet, Finset.card_sigma, Finset.card_range, Finset.sum_const, smul_eq_mul]
  rw [← hcard_idx]
  refine (Finset.card_bij
    (fun p _ ↦
      mkFin4 p.2.2 (2 * p.1 + 1 - p.2.2) (2 * p.2.1 + 1) (2 * (s - 1 - p.1 - p.2.1) + off))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
    rcases Finset.mem_sigma.mp hj with ⟨hj, ha⟩
    rw [Finset.mem_range] at hk hj ha
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    omega
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hk₁, hj₁⟩
    rcases Finset.mem_sigma.mp hj₁ with ⟨hj₁, ha₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hk₂, hj₂⟩
    rcases Finset.mem_sigma.mp hj₂ with ⟨hj₂, ha₂⟩
    rw [Finset.mem_range] at hk₁ hj₁ ha₁ hk₂ hj₂ ha₂
    have he0 : p₁.2.2 = p₂.2.2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have he1 : 2 * p₁.1 + 1 - p₁.2.2 = 2 * p₂.1 + 1 - p₂.2.2 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : 2 * p₁.2.1 + 1 = 2 * p₂.2.1 + 1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    have hk_eq : p₁.1 = p₂.1 := by omega
    have hj_eq : p₁.2.1 = p₂.2.1 := by omega
    refine Sigma.ext hk_eq ?_
    rw [hk_eq] at *
    exact heq_of_eq (Sigma.ext hj_eq (heq_of_eq he0))
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h01, h2, h3⟩
    have hsum : α 0 + α 1 + α 2 + α 3 = 2 * s + off := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨⟨(α 0 + α 1) / 2, ⟨α 2 / 2, α 0⟩⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · dsimp only
      conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> omega

private lemma card_case1_odd_odd_even (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 0).card =
      ∑ k ∈ Finset.range s, (s - k) * (2 * k + 2) :=
  card_case1_odd_a_b s 0 (by decide)

private lemma card_case1_odd_even_odd (s : ℕ) :
    ((Finset.univ.finsuppAntidiag (2 * s)).filter
      fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 1 ∧ α 2 % 2 = 0 ∧ α 3 % 2 = 1).card =
      ∑ k ∈ Finset.range s, (s - k) * (2 * k + 2) := by
  classical
  rw [← card_case1_odd_odd_even s]
  refine Finset.card_bij (fun α _ ↦ mkFin4 (α 0) (α 1) (α 3) (α 2))
    (fun α hα ↦ ?_) (fun α₁ _ α₂ _ heq ↦ ?_) (fun β hβ ↦ ?_)
  · rcases Finset.mem_filter.mp hα with ⟨hanti, h01, h2, h3⟩
    have hsum := mem_finsuppAntidiag_fin_four.mp hanti
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    omega
  · have h0 : α₁ 0 = α₂ 0 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have h1 : α₁ 1 = α₂ 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have h2 : α₁ 3 = α₂ 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    have h3 : α₁ 2 = α₂ 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) heq
    ext i; fin_cases i <;> assumption
  · rcases Finset.mem_filter.mp hβ with ⟨hanti, h01, h2, h3⟩
    have hsum := mem_finsuppAntidiag_fin_four.mp hanti
    refine ⟨mkFin4 (β 0) (β 1) (β 3) (β 2), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four]
      simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
      omega
    · ext i; fin_cases i <;> simp

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s` equals `(2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2`. -/
theorem quotientHilbertFun_four_single_edge_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) (2 * s) =
      (2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_single_edge k).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  let A : Finset (Fin 4 →₀ ℕ) := (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s)
  let S₀ := A.filter fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 0 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 1
  let S₁ := A.filter fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 0
  let S₂ := A.filter fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1) % 2 = 1 ∧ α 2 % 2 = 0 ∧ α 3 % 2 = 1
  have hpart : A.filter (fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s)) = S₀ ∪ (S₁ ∪ S₂) := by
    ext α
    simp only [A, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_single_edge_pow_iff]
    omega
  have hd1 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro α hα0 hα12
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hα0 hα12
    omega
  have hd2 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro α hα1 hα2
    simp only [S₁, S₂, Finset.mem_filter] at hα1 hα2
    omega
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    card_case1_even_odd_odd s, card_case1_odd_odd_even s, card_case1_odd_even_odd s]
  have hcomb : (∑ k ∈ Finset.range s, (s - k) * (2 * k + 1)) +
      ((∑ k ∈ Finset.range s, (s - k) * (2 * k + 2)) +
        ∑ k ∈ Finset.range s, (s - k) * (2 * k + 2)) =
      ∑ k ∈ Finset.range s, (s - k) * (6 * k + 5) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb]
  have h2 := sum_range_case1_even_mul_two s
  omega

/-- For every `s : ℕ`, the degree-`(2 * s + 1)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s` equals `2 * Nat.choose (s + 2) 3`. -/
theorem quotientHilbertFun_four_single_edge_two_mul_add_one (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) (2 * s + 1) =
      2 * Nat.choose (s + 2) 3 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_single_edge k).pow s)
      (2 * s + 1) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl),
    ← sum_range_case1_add s, ← card_case1_odd_a_b s 1 (by decide)]
  congr 1
  ext α
  simp only [Finset.mem_filter, mem_finsuppAntidiag_fin_four,
    mem_monomialUpperSet_four_single_edge_pow_iff]
  omega

/-- In every degree `i ≥ 2 * s + 2`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s` vanishes. -/
theorem quotientHilbertFun_four_single_edge_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 2 ≤ i) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_four_single_edge k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_four_single_edge_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}` equals
`((2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2) * X ^ (2 * s) + 2 * Nat.choose (s + 2) 3 * X ^ (2 * s + 1)`.
-/
theorem hilbertSeriesTail_four_single_edge (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) s =
      Polynomial.C (((2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2 : ℕ) : ℤ) * Polynomial.X ^ (2 * s) +
        Polynomial.C (2 * (Nat.choose (s + 2) 3 : ℤ)) * Polynomial.X ^ (2 * s + 1) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul_add (isHomogeneous_four_single_edge k)
    (quotientHilbertFun_four_single_edge_two_mul k s)
    (quotientHilbertFun_four_single_edge_two_mul_add_one k s)
    (fun _ hi ↦ quotientHilbertFun_four_single_edge_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s` equals
`Nat.choose (2 * s + 3) 4 + (2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2 + 2 * Nat.choose (s + 2) 3`. -/
theorem finrank_quotient_four_single_edge_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4 {X 0 * X 1} ^ s) =
      Nat.choose (2 * s + 3) 4 + (2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2 +
        2 * Nat.choose (s + 2) 3 := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_four_single_edge k)
    (isQuadraticIdeal_four_single_edge k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_four_single_edge k s, show 2 * s - 1 + 4 = 2 * s + 3 by omega] at hcast
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one] at hcast
  omega

/-- Exact Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4) = (16, 4, 0, 0, 0)` of the four-variable
single-edge quadratic monomial ideal `squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}`. -/
theorem idealHilbertCoeff_four_single_edge (k : Type*) [Field k] :
    idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) 0 = 16 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) 1 = 4 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) 2 = 0 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) 3 = 0 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq (isHomogeneous_four_single_edge k) 16 4 0 0 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_single_edge_pow k hs, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  have hdvd : 2 ∣ 2 * s ^ 3 + 5 * s ^ 2 + 3 * s := by
    have h2 := sum_range_case1_even_mul_two s
    exact ⟨∑ k ∈ Finset.range s, (s - k) * (6 * k + 5), h2.symm⟩
  have hdiv : (2 : ℤ) * (((2 * s ^ 3 + 5 * s ^ 2 + 3 * s) / 2 : ℕ) : ℤ) =
      2 * (s : ℤ) ^ 3 + 5 * (s : ℤ) ^ 2 + 3 * (s : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have h3 := six_mul_choose_add_two_three s
  have h2 := two_mul_choose_add_one_two s
  linarith

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}` are nonnegative. -/
theorem idealHilbertCoeff_four_single_edge_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_single_edge k
  interval_cases i <;> omega

end Case1SingleEdge

/-! ### 3. Case 2: Two adjacent edges `I_{4, {X 0 * X 1, X 0 * X 2}}` -/

section Case2TwoEdgesAdj

private lemma isMonomialIdeal_four_two_edges_adj (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦ by
    rcases hp with rfl | rfl
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩

private lemma isQuadraticIdeal_four_two_edges_adj (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rcases hp with rfl | rfl
    · simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (1 : Fin 4))
    · simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (2 : Fin 4))

private lemma isHomogeneous_four_two_edges_adj (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}).IsHomogeneous
      (homogeneousSubmodule (Fin 4) k) :=
  (isQuadraticIdeal_four_two_edges_adj k).isHomogeneous

private lemma mem_monomialUpperSet_four_two_edges_adj_one_iff (k : Type*) [Field k]
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) ↔
      1 ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2 ∧ 1 ≤ α 0 + α 1 / 2 + α 2 / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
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
    by_cases h3 : 2 ≤ α 3
    · exact Or.inl ⟨3, h3⟩
    · by_cases h1 : 2 ≤ α 1
      · exact Or.inl ⟨1, h1⟩
      · by_cases h2 : 2 ≤ α 2
        · exact Or.inl ⟨2, h2⟩
        · by_cases hb1 : 1 ≤ α 1
          · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 = mkFin4 1 1 0 0 := by
              ext i; fin_cases i <;> simp
            exact Or.inr (Or.inl (heq ▸ mkFin4_le_iff.mpr ⟨by omega, hb1, by omega, by omega⟩))
          · by_cases hc1 : 1 ≤ α 2
            · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 = mkFin4 1 0 1 0 := by
                ext i; fin_cases i <;> simp
              exact Or.inr (Or.inr (heq ▸ mkFin4_le_iff.mpr ⟨by omega, by omega, hc1, by omega⟩))
            · exact Or.inl ⟨0, by omega⟩

/-- Exact exponent upper-set characterization for powers of `I_{4, {X 0 * X 1, X 0 * X 2}}`:
`α ∈ monomialUpperSet (I_{4, {X 0 * X 1, X 0 * X 2}} ^ s)` iff
`s ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2` and `s ≤ α 0 + α 1 / 2 + α 2 / 2 + α 3 / 2`. -/
theorem mem_monomialUpperSet_four_two_edges_adj_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2 ∧ s ≤ α 0 + α 1 / 2 + α 2 / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_four_two_edges_adj k)
    (fun t β ↦ t ≤ (β 0 + β 1 + β 2) / 2 + β 3 / 2 ∧ t ≤ β 0 + β 1 / 2 + β 2 / 2 + β 3 / 2)
    (fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩) (mem_monomialUpperSet_four_two_edges_adj_one_iff k)
    (fun {_ _ _ _} ⟨_, _⟩ ⟨_, _⟩ hle ↦ by have := fin4_add_le_coords hle; omega)
    (fun {_ δ} ⟨hdeg, hinv⟩ ↦ ?_) s α
  by_cases h3 : 2 ≤ δ 3
  · exact ⟨mkFin4 0 0 0 2, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h1 : 2 ≤ δ 1
  · exact ⟨mkFin4 0 2 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h2 : 2 ≤ δ 2
  · exact ⟨mkFin4 0 0 2 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases hb1 : 1 ≤ δ 1
  · exact ⟨mkFin4 1 1 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases hc1 : 1 ≤ δ 2
  · exact ⟨mkFin4 1 0 1 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  exact ⟨mkFin4 2 0 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩

/-- Every exponent `α : Fin 4 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 2` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s)`. -/
theorem mem_monomialUpperSet_four_two_edges_adj_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 2 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_two_edges_adj_pow_iff]
  omega

/-- For an exponent `α : Fin 4 →₀ ℕ` of total degree `2 * s + 1`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s)` if and only if
`α 0 = 0` and `α 1`, `α 2`, `α 3` are all odd. -/
theorem notMem_monomialUpperSet_four_two_edges_adj_pow_iff_of_degree_eq_add_one
    (k : Type*) [Field k] {s : ℕ} {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s + 1) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) ↔
      α 0 = 0 ∧ Odd (α 1) ∧ Odd (α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_two_edges_adj_pow_iff, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s` equals `4 * Nat.choose (s + 2) 3`. -/
theorem quotientHilbertFun_four_two_edges_adj_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) (2 * s) =
      4 * Nat.choose (s + 2) 3 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_two_edges_adj k).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  let A : Finset (Fin 4 →₀ ℕ) := (Finset.univ : Finset (Fin 4)).finsuppAntidiag (2 * s)
  let S₁ := A.filter fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1 + α 2) % 2 = 1 ∧ α 3 % 2 = 1
  let S₂ := A.filter fun α : Fin 4 →₀ ℕ ↦ α 0 = 0 ∧ α 1 % 2 = 1 ∧ α 2 % 2 = 1 ∧ α 3 % 2 = 0
  have hpart : A.filter (fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s)) = S₁ ∪ S₂ := by
    ext α
    simp only [A, S₁, S₂, Finset.mem_union, Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_two_edges_adj_pow_iff]
    omega
  have hd : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro α hα1 hα2
    simp only [S₁, S₂, Finset.mem_filter] at hα1 hα2
    omega
  rw [hpart, Finset.card_union_of_disjoint hd, card_filter_sum3_odd_d_odd_fin4 s,
    card_filter_zero_odd_odd_even_fin4 s]
  have hsum6 : (6 : ℤ) * ((∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2 : ℕ) : ℤ) =
      (s : ℤ) * ((s : ℤ) + 1) * (4 * (s : ℤ) + 5) := by
    exact_mod_cast sum_range_choose_two_mul_add_three_mul_six s
  have h2 := two_mul_choose_add_one_two s
  have h3 := six_mul_choose_add_two_three s
  have hpoly : (s : ℤ) * ((s : ℤ) + 1) * (4 * (s : ℤ) + 5) + 3 * ((s : ℤ) * ((s : ℤ) + 1)) =
      4 * ((s : ℤ) * ((s : ℤ) + 1) * ((s : ℤ) + 2)) := by ring
  have h6 : (6 : ℤ) * (((∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2 +
      Nat.choose (s + 1) 2 : ℕ) : ℤ)) = (6 : ℤ) * (((4 * Nat.choose (s + 2) 3 : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  exact Int.ofNat.inj (mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) h6)

/-- For every `s : ℕ`, the degree-`(2 * s + 1)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s` equals `Nat.choose (s + 1) 2`. -/
theorem quotientHilbertFun_four_two_edges_adj_two_mul_add_one (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) (2 * s + 1) =
      Nat.choose (s + 1) 2 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_two_edges_adj k).pow s)
      (2 * s + 1) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl),
    ← card_filter_zero_odd_odd_odd_fin4 s]
  congr 1
  ext α
  simp only [Finset.mem_filter, mem_finsuppAntidiag_fin_four,
    mem_monomialUpperSet_four_two_edges_adj_pow_iff]
  omega

/-- In every degree `i ≥ 2 * s + 2`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s` vanishes. -/
theorem quotientHilbertFun_four_two_edges_adj_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 2 ≤ i) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_four_two_edges_adj k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_four_two_edges_adj_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}` equals
`4 * Nat.choose (s + 2) 3 * X ^ (2 * s) + Nat.choose (s + 1) 2 * X ^ (2 * s + 1)`. -/
theorem hilbertSeriesTail_four_two_edges_adj (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) s =
      Polynomial.C (4 * (Nat.choose (s + 2) 3 : ℤ)) * Polynomial.X ^ (2 * s) +
        Polynomial.C (Nat.choose (s + 1) 2 : ℤ) * Polynomial.X ^ (2 * s + 1) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul_add (isHomogeneous_four_two_edges_adj k)
    (quotientHilbertFun_four_two_edges_adj_two_mul k s)
    (quotientHilbertFun_four_two_edges_adj_two_mul_add_one k s)
    (fun _ hi ↦ quotientHilbertFun_four_two_edges_adj_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s` equals
`Nat.choose (2 * s + 3) 4 + 4 * Nat.choose (s + 2) 3 + Nat.choose (s + 1) 2`. -/
theorem finrank_quotient_four_two_edges_adj_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2} ^ s) =
      Nat.choose (2 * s + 3) 4 + 4 * Nat.choose (s + 2) 3 + Nat.choose (s + 1) 2 := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_four_two_edges_adj k)
    (isQuadraticIdeal_four_two_edges_adj k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_four_two_edges_adj k s, show 2 * s - 1 + 4 = 2 * s + 3 by omega] at hcast
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one] at hcast
  omega

/-- Repaired Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4) = (16, 8, 2, 0, 0)` of the
four-variable adjacent-pair quadratic monomial ideal
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}`. -/
theorem idealHilbertCoeff_four_two_edges_adj (k : Type*) [Field k] :
    idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) 0 = 16 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) 1 = 8 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) 2 = 2 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) 3 = 0 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq (isHomogeneous_four_two_edges_adj k) 16 8 2 0 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_two_edges_adj_pow k hs, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  ring

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}` are nonnegative. -/
theorem idealHilbertCoeff_four_two_edges_adj_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_two_edges_adj k
  interval_cases i <;> omega

/-- Over `ℚ`, the first Hilbert coefficient `e_1` of
`squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 0 * X 2}` is not equal to `16` (it equals `8`). -/
theorem idealHilbertCoeff_four_two_edges_adj_one_ne_sixteen :
    idealHilbertCoeff ℚ 4 (squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 0 * X 2}) 1 ≠ 16 := by
  rw [(idealHilbertCoeff_four_two_edges_adj ℚ).2.1]
  decide

end Case2TwoEdgesAdj

/-! ### 4. Case 3: Two disjoint edges `I_{4, {X 0 * X 1, X 2 * X 3}}` -/

section Case3TwoEdgesDisj

private lemma isMonomialIdeal_four_two_edges_disj (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦ by
    rcases hp with rfl | rfl
    · exact ⟨0, 1, rfl⟩
    · exact ⟨2, 3, rfl⟩

private lemma isQuadraticIdeal_four_two_edges_disj (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rcases hp with rfl | rfl
    · simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (1 : Fin 4))
    · simpa using (isHomogeneous_X k (2 : Fin 4)).mul (isHomogeneous_X k (3 : Fin 4))

private lemma isHomogeneous_four_two_edges_disj (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}).IsHomogeneous
      (homogeneousSubmodule (Fin 4) k) :=
  (isQuadraticIdeal_four_two_edges_disj k).isHomogeneous

private lemma mem_monomialUpperSet_four_two_edges_disj_one_iff (k : Type*) [Field k]
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) ↔
      1 ≤ (α 0 + α 1) / 2 + (α 2 + α 3) / 2 := by
  have himg : ({X 0 * X 1, X 2 * X 3} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (2, 3)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg, mem_monomialUpperSet_squarefreeQuad_pairs_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (⟨i, hi⟩ | hle | hle)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h1 : 1 ≤ α 1 := by simpa using hle 1
      omega
    · have h2 : 1 ≤ α 2 := by simpa using hle 2
      have h3 : 1 ≤ α 3 := by simpa using hle 3
      omega
  · intro h
    by_cases h0 : 2 ≤ α 0
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : 2 ≤ α 1
      · exact Or.inl ⟨1, h1⟩
      · by_cases h2 : 2 ≤ α 2
        · exact Or.inl ⟨2, h2⟩
        · by_cases h3 : 2 ≤ α 3
          · exact Or.inl ⟨3, h3⟩
          · by_cases h01 : 1 ≤ α 0 ∧ 1 ≤ α 1
            · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 = mkFin4 1 1 0 0 := by
                ext i; fin_cases i <;> simp
              exact Or.inr (Or.inl (heq ▸
                mkFin4_le_iff.mpr ⟨h01.1, h01.2, by omega, by omega⟩))
            · have heq : Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 = mkFin4 0 0 1 1 := by
                ext i; fin_cases i <;> simp
              exact Or.inr (Or.inr (heq ▸
                mkFin4_le_iff.mpr ⟨by omega, by omega, by omega, by omega⟩))

/-- Exact exponent upper-set characterization for powers of `I_{4, {X 0 * X 1, X 2 * X 3}}`:
`α ∈ monomialUpperSet (I_{4, {X 0 * X 1, X 2 * X 3}} ^ s)` iff
`s ≤ (α 0 + α 1) / 2 + (α 2 + α 3) / 2`. -/
theorem mem_monomialUpperSet_four_two_edges_disj_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) ↔
      s ≤ (α 0 + α 1) / 2 + (α 2 + α 3) / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_four_two_edges_disj k)
    (fun t β ↦ t ≤ (β 0 + β 1) / 2 + (β 2 + β 3) / 2)
    (fun _ ↦ Nat.zero_le _) (mem_monomialUpperSet_four_two_edges_disj_one_iff k)
    (fun {_ _ _ _} _ _ hle ↦ by have := fin4_add_le_coords hle; omega)
    (fun {_ δ} hs ↦ ?_) s α
  by_cases h0 : 2 ≤ δ 0
  · exact ⟨mkFin4 2 0 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h1 : 2 ≤ δ 1
  · exact ⟨mkFin4 0 2 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h01 : 1 ≤ δ 0 ∧ 1 ≤ δ 1
  · exact ⟨mkFin4 1 1 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h2 : 2 ≤ δ 2
  · exact ⟨mkFin4 0 0 2 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h3 : 2 ≤ δ 3
  · exact ⟨mkFin4 0 0 0 2, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  exact ⟨mkFin4 0 0 1 1, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩

/-- Every exponent `α : Fin 4 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 1` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s)`. -/
theorem mem_monomialUpperSet_four_two_edges_disj_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_two_edges_disj_pow_iff]
  omega

/-- For an exponent `α : Fin 4 →₀ ℕ` of total degree `2 * s`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s)` if and only if
both `α 0 + α 1` and `α 2 + α 3` are odd. -/
theorem notMem_monomialUpperSet_four_two_edges_disj_pow_iff_of_degree_eq (k : Type*) [Field k]
    {s : ℕ} {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) ↔
      Odd (α 0 + α 1) ∧ Odd (α 2 + α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_two_edges_disj_pow_iff, Nat.odd_iff, Nat.odd_iff]
  omega

private lemma sum_range_case3_even :
    ∀ s : ℕ, (∑ j ∈ Finset.range s, (2 * j + 2) * (2 * (s - 1 - j) + 2)) =
      4 * Nat.choose (s + 2) 3
  | 0 => rfl
  | s + 1 => by
    have hsplit : (∑ j ∈ Finset.range (s + 1), (2 * j + 2) * (2 * (s + 1 - 1 - j) + 2)) =
        (∑ j ∈ Finset.range s, (2 * j + 2) * (2 * (s - 1 - j) + 2)) +
          2 * ∑ j ∈ Finset.range (s + 1), (2 * j + 2) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, mul_zero, zero_add,
        Finset.sum_range_succ (fun j ↦ 2 * j + 2), Nat.mul_add]
      have hshift :
          ∑ j ∈ Finset.range s, (2 * j + 2) * (2 * (s - j) + 2) =
            ∑ j ∈ Finset.range s, ((2 * j + 2) * (2 * (s - 1 - j) + 2) + 2 * (2 * j + 2)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          rw [show 2 * (s - j) + 2 = (2 * (s - 1 - j) + 2) + 2 by omega, mul_add]
          ring
      rw [hshift, Finset.sum_add_distrib, ← Finset.mul_sum]
      omega
    rw [hsplit, sum_range_case3_even s, sum_range_two_mul_add_two_eq (s + 1),
      Nat.choose_succ_succ (s + 2) 2]
    ring

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s` equals `4 * Nat.choose (s + 2) 3`. -/
theorem quotientHilbertFun_four_two_edges_disj_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) (2 * s) =
      4 * Nat.choose (s + 2) 3 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_two_edges_disj k).pow s)
      (2 * s) (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl), ← sum_range_case3_even s]
  let idxSet := (Finset.range s).sigma fun j ↦
    Finset.range (2 * j + 2) ×ˢ Finset.range (2 * (s - 1 - j) + 2)
  have hcard_idx : idxSet.card =
      ∑ j ∈ Finset.range s, (2 * j + 2) * (2 * (s - 1 - j) + 2) := by
    simp only [idxSet, Finset.card_sigma, Finset.card_product, Finset.card_range]
  rw [← hcard_idx]
  refine (Finset.card_bij
    (fun p _ ↦ mkFin4 p.2.1 (2 * p.1 + 1 - p.2.1) p.2.2 (2 * (s - 1 - p.1) + 1 - p.2.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_)).symm
  · rcases Finset.mem_sigma.mp hp with ⟨hj, hprod⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hc⟩
    rw [Finset.mem_range] at hj ha hc
    rw [Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_two_edges_disj_pow_iff]
    simp only [mkFin4_zero, mkFin4_one, mkFin4_two, mkFin4_three]
    omega
  · rcases Finset.mem_sigma.mp hp₁ with ⟨hj₁, hprod₁⟩
    rcases Finset.mem_product.mp hprod₁ with ⟨ha₁, hc₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hj₂, hprod₂⟩
    rcases Finset.mem_product.mp hprod₂ with ⟨ha₂, hc₂⟩
    rw [Finset.mem_range] at hj₁ ha₁ hc₁ hj₂ ha₂ hc₂
    have he0 : p₁.2.1 = p₂.2.1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq
    have he1 : 2 * p₁.1 + 1 - p₁.2.1 = 2 * p₂.1 + 1 - p₂.2.1 := by
      simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
    have he2 : p₁.2.2 = p₂.2.2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
    exact Sigma.ext (by omega) (heq_of_eq (Prod.ext he0 he2))
  · rcases Finset.mem_filter.mp hα with ⟨hanti, hnot⟩
    have hsum : α 0 + α 1 + α 2 + α 3 = 2 * s := mem_finsuppAntidiag_fin_four.mp hanti
    rw [mem_monomialUpperSet_four_two_edges_disj_pow_iff] at hnot
    refine ⟨⟨(α 0 + α 1) / 2, (α 0, α 2)⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      dsimp only
      omega
    · dsimp only
      conv_rhs => rw [← mkFin4_eta α]
      congr 1 <;> omega

/-- In every degree `i ≥ 2 * s + 1`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s` vanishes. -/
theorem quotientHilbertFun_four_two_edges_disj_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_four_two_edges_disj k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_four_two_edges_disj_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}` equals
`4 * Nat.choose (s + 2) 3 * X ^ (2 * s)`. -/
theorem hilbertSeriesTail_four_two_edges_disj (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) s =
      Polynomial.C (4 * (Nat.choose (s + 2) 3 : ℤ)) * Polynomial.X ^ (2 * s) := by
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul (isHomogeneous_four_two_edges_disj k)
    (quotientHilbertFun_four_two_edges_disj_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_two_edges_disj_of_gt k s hi)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using htail

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s` equals
`Nat.choose (2 * s + 3) 4 + 4 * Nat.choose (s + 2) 3`. -/
theorem finrank_quotient_four_two_edges_disj_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3} ^ s) =
      Nat.choose (2 * s + 3) 4 + 4 * Nat.choose (s + 2) 3 := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_four_two_edges_disj k)
    (isQuadraticIdeal_four_two_edges_disj k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_four_two_edges_disj k s, show 2 * s - 1 + 4 = 2 * s + 3 by omega] at hcast
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hcast
  exact_mod_cast hcast

/-- Repaired Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4) = (16, 8, 1, 0, 0)` of the
four-variable disjoint-pair quadratic monomial ideal
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}`. -/
theorem idealHilbertCoeff_four_two_edges_disj (k : Type*) [Field k] :
    idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) 0 = 16 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) 1 = 8 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) 2 = 1 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) 3 = 0 ∧
      idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq (isHomogeneous_four_two_edges_disj k) 16 8 1 0 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_two_edges_disj_pow k hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  ring

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}` are nonnegative. -/
theorem idealHilbertCoeff_four_two_edges_disj_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4 (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 2 * X 3}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_two_edges_disj k
  interval_cases i <;> omega

/-- Over `ℚ`, the first Hilbert coefficient `e_1` of
`squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 2 * X 3}` is not equal to `16` (it equals `8`). -/
theorem idealHilbertCoeff_four_two_edges_disj_one_ne_sixteen :
    idealHilbertCoeff ℚ 4 (squarefreeQuadMonomialIdeal ℚ 4 {X 0 * X 1, X 2 * X 3}) 1 ≠ 16 := by
  rw [(idealHilbertCoeff_four_two_edges_disj ℚ).2.1]
  decide

end Case3TwoEdgesDisj

/-! ### 5. Case 4: Triangle plus isolated vertex `I_{4, {X 0 * X 1, X 0 * X 2, X 1 * X 2}}` -/

section Case4Triangle

private lemma isMonomialIdeal_four_triangle (k : Type*) [Field k] :
    IsMonomialIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) :=
  isMonomialIdeal_squarefreeQuadMonomialIdeal_of_mul_X fun _ hp ↦ by
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨1, 2, rfl⟩

private lemma isQuadraticIdeal_four_triangle (k : Type*) [Field k] :
    IsQuadraticIdeal (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) :=
  isQuadraticIdeal_squarefreeQuadMonomialIdeal fun _ hp ↦ by
    rcases hp with rfl | rfl | rfl
    · simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (1 : Fin 4))
    · simpa using (isHomogeneous_X k (0 : Fin 4)).mul (isHomogeneous_X k (2 : Fin 4))
    · simpa using (isHomogeneous_X k (1 : Fin 4)).mul (isHomogeneous_X k (2 : Fin 4))

private lemma isHomogeneous_four_triangle (k : Type*) [Field k] :
    (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}).IsHomogeneous
      (homogeneousSubmodule (Fin 4) k) :=
  (isQuadraticIdeal_four_triangle k).isHomogeneous

private lemma mem_monomialUpperSet_four_triangle_one_iff (k : Type*) [Field k] (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) ↔
      1 ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2 := by
  have himg : ({X 0 * X 1, X 0 * X 2, X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) =
      (fun e : Fin 4 × Fin 4 ↦ X e.1 * X e.2) '' {(0, 1), (0, 2), (1, 2)} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg, mem_monomialUpperSet_squarefreeQuad_pairs_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (⟨i, hi⟩ | hle | hle | hle)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h1 : 1 ≤ α 1 := by simpa using hle 1
      omega
    · have h0 : 1 ≤ α 0 := by simpa using hle 0
      have h2 : 1 ≤ α 2 := by simpa using hle 2
      omega
    · have h1 : 1 ≤ α 1 := by simpa using hle 1
      have h2 : 1 ≤ α 2 := by simpa using hle 2
      omega
  · intro h
    by_cases h0 : 2 ≤ α 0
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : 2 ≤ α 1
      · exact Or.inl ⟨1, h1⟩
      · by_cases h2 : 2 ≤ α 2
        · exact Or.inl ⟨2, h2⟩
        · by_cases h3 : 2 ≤ α 3
          · exact Or.inl ⟨3, h3⟩
          · by_cases h01 : 1 ≤ α 0 ∧ 1 ≤ α 1
            · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 = mkFin4 1 1 0 0 := by
                ext i; fin_cases i <;> simp
              exact Or.inr (Or.inl (heq ▸
                mkFin4_le_iff.mpr ⟨h01.1, h01.2, by omega, by omega⟩))
            · by_cases h02 : 1 ≤ α 0 ∧ 1 ≤ α 2
              · have heq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 =
                    mkFin4 1 0 1 0 := by ext i; fin_cases i <;> simp
                exact Or.inr (Or.inr (Or.inl (heq ▸
                  mkFin4_le_iff.mpr ⟨h02.1, by omega, h02.2, by omega⟩)))
              · have heq : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 =
                    mkFin4 0 1 1 0 := by ext i; fin_cases i <;> simp
                exact Or.inr (Or.inr (Or.inr (heq ▸
                  mkFin4_le_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)))

/-- Exact exponent upper-set characterization for powers of
`I_{4, {X 0 * X 1, X 0 * X 2, X 1 * X 2}}`: `α ∈ monomialUpperSet (I_{4, M} ^ s)` iff
`s ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2`. -/
theorem mem_monomialUpperSet_four_triangle_pow_iff (k : Type*) [Field k] (s : ℕ)
    (α : Fin 4 →₀ ℕ) :
    α ∈ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) ↔
      s ≤ (α 0 + α 1 + α 2) / 2 + α 3 / 2 := by
  refine mem_monomialUpperSet_pow_iff_of_step (isMonomialIdeal_four_triangle k)
    (fun t β ↦ t ≤ (β 0 + β 1 + β 2) / 2 + β 3 / 2)
    (fun _ ↦ Nat.zero_le _) (mem_monomialUpperSet_four_triangle_one_iff k)
    (fun {_ _ _ _} _ _ hle ↦ by have := fin4_add_le_coords hle; omega)
    (fun {_ δ} hs ↦ ?_) s α
  by_cases h0 : 2 ≤ δ 0
  · exact ⟨mkFin4 2 0 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h1 : 2 ≤ δ 1
  · exact ⟨mkFin4 0 2 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h2 : 2 ≤ δ 2
  · exact ⟨mkFin4 0 0 2 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h3 : 2 ≤ δ 3
  · exact ⟨mkFin4 0 0 0 2, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h01 : 1 ≤ δ 0 ∧ 1 ≤ δ 1
  · exact ⟨mkFin4 1 1 0 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  by_cases h02 : 1 ≤ δ 0 ∧ 1 ≤ δ 2
  · exact ⟨mkFin4 1 0 1 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩
  exact ⟨mkFin4 0 1 1 0, by rw [mkFin4_le_iff]; omega, by simp, by simp; omega⟩

/-- Every exponent `α : Fin 4 →₀ ℕ` of total degree `α.degree ≥ 2 * s + 1` belongs to
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s)`. -/
theorem mem_monomialUpperSet_four_triangle_pow_of_degree_ge (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : 2 * s + 1 ≤ α.degree) :
    α ∈ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_triangle_pow_iff]
  omega

/-- For an exponent `α : Fin 4 →₀ ℕ` of total degree `2 * s`, `α` lies outside
`monomialUpperSet (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s)` if and
only if both `α 0 + α 1 + α 2` and `α 3` are odd. -/
theorem notMem_monomialUpperSet_four_triangle_pow_iff_of_degree_eq (k : Type*) [Field k] {s : ℕ}
    {α : Fin 4 →₀ ℕ} (hdeg : α.degree = 2 * s) :
    α ∉ monomialUpperSet
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) ↔
      Odd (α 0 + α 1 + α 2) ∧ Odd (α 3) := by
  rw [degree_fin_four] at hdeg
  rw [mem_monomialUpperSet_four_triangle_pow_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- For every `s : ℕ`, the degree-`(2 * s)` Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s` equals
`s * (s + 1) * (4 * s + 5) / 6`. -/
theorem quotientHilbertFun_four_triangle_two_mul (k : Type*) [Field k] (s : ℕ) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) (2 * s) =
      s * (s + 1) * (4 * s + 5) / 6 := by
  classical
  rw [quotientHilbertFun_eq_card_filter_of_iff ((isMonomialIdeal_four_triangle k).pow s) (2 * s)
      (fun α ↦ α ∉ monomialUpperSet _) (fun _ _ ↦ Iff.rfl)]
  have heq : ((Finset.univ.finsuppAntidiag (2 * s)).filter fun α ↦ α ∉ monomialUpperSet
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s)) =
      (Finset.univ.finsuppAntidiag (2 * s)).filter
        fun α : Fin 4 →₀ ℕ ↦ (α 0 + α 1 + α 2) % 2 = 1 ∧ α 3 % 2 = 1 := by
    ext α
    simp only [Finset.mem_filter, mem_finsuppAntidiag_fin_four,
      mem_monomialUpperSet_four_triangle_pow_iff]
    omega
  rw [heq, card_filter_sum3_odd_d_odd_fin4 s]
  have h6 := sum_range_choose_two_mul_add_three_mul_six s
  omega

/-- In every degree `i ≥ 2 * s + 1`, the Hilbert function of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s` vanishes. -/
theorem quotientHilbertFun_four_triangle_of_gt (k : Type*) [Field k] (s : ℕ) {i : ℕ}
    (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) i = 0 :=
  quotientHilbertFun_eq_zero_of_forall_mem_upperSet
    ((isMonomialIdeal_four_triangle k).pow s) fun _ hdeg ↦
      mem_monomialUpperSet_four_triangle_pow_of_degree_ge k (by omega)

/-- Over any field `k` and for every `s : ℕ`, the high-degree Hilbert series tail `H_s` of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}` equals
`(s * (s + 1) * (4 * s + 5) / 6) * X ^ (2 * s)`. -/
theorem hilbertSeriesTail_four_triangle (k : Type*) [Field k] (s : ℕ) :
    hilbertSeriesTail k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) s =
      Polynomial.C ((s * (s + 1) * (4 * s + 5) / 6 : ℕ) : ℤ) * Polynomial.X ^ (2 * s) :=
  hilbertSeriesTail_eq_C_mul_X_pow_two_mul (isHomogeneous_four_triangle k)
    (quotientHilbertFun_four_triangle_two_mul k s)
    (fun _ hi ↦ quotientHilbertFun_four_triangle_of_gt k s hi)

/-- Over any field `k` and for every `1 ≤ s`, the `k`-dimension of
`MvPolynomial (Fin 4) k ⧸ squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s`
equals `Nat.choose (2 * s + 3) 4 + s * (s + 1) * (4 * s + 5) / 6`. -/
theorem finrank_quotient_four_triangle_pow (k : Type*) [Field k] {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank k
      (MvPolynomial (Fin 4) k ⧸
        squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2} ^ s) =
      Nat.choose (2 * s + 3) 4 + s * (s + 1) * (4 * s + 5) / 6 := by
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_four_triangle k)
    (isQuadraticIdeal_four_triangle k).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_four_triangle k s, show 2 * s - 1 + 4 = 2 * s + 3 by omega] at hcast
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hcast
  exact_mod_cast hcast

/-- Exact Hilbert coefficients `(e_0, e_1, e_2, e_3, e_4) = (16, 8, 0, 0, 0)` of the four-variable
triangle quadratic monomial ideal
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}`. -/
theorem idealHilbertCoeff_four_triangle (k : Type*) [Field k] :
    idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) 0 = 16 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) 1 = 8 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) 2 = 0 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) 3 = 0 ∧
      idealHilbertCoeff k 4
        (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) 4 = 0 := by
  refine hilbertCoeff_four_of_finrank_eq (isHomogeneous_four_triangle k) 16 8 0 0 0
    ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [finrank_quotient_four_triangle_pow k hs, Nat.cast_add,
    show 2 * s + 3 = 2 * s - 1 + 4 by omega, choose_two_mul_sub_one_add_four hs]
  have hdvd : 6 ∣ s * (s + 1) * (4 * s + 5) :=
    ⟨∑ j ∈ Finset.range s, Nat.choose (2 * j + 3) 2,
      (sum_range_choose_two_mul_add_three_mul_six s).symm⟩
  have hdiv : (6 : ℤ) * ((s * (s + 1) * (4 * s + 5) / 6 : ℕ) : ℤ) =
      (s : ℤ) * ((s : ℤ) + 1) * (4 * (s : ℤ) + 5) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have h3 := six_mul_choose_add_two_three s
  have h2 := two_mul_choose_add_one_two s
  linarith

/-- All Hilbert coefficients `e_i` (`i ≤ 4`) of
`squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}` are nonnegative. -/
theorem idealHilbertCoeff_four_triangle_nonneg (k : Type*) [Field k] {i : ℕ} (hi : i ≤ 4) :
    0 ≤ idealHilbertCoeff k 4
      (squarefreeQuadMonomialIdeal k 4 {X 0 * X 1, X 0 * X 2, X 1 * X 2}) i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := idealHilbertCoeff_four_triangle k
  interval_cases i <;> omega

end Case4Triangle

end Papers.arxiv_2311_02860
