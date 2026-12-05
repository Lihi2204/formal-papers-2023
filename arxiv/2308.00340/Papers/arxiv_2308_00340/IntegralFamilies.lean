module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, "A short note on cospectral
   and integral chain graphs for Seidel matrix", arXiv:2308.00340 (v1),
   https://arxiv.org/abs/2308.00340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00340.Quotient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seidel Integral Chain Graph Families, Switching Regularity, and Errata Witnesses

Formalizes Section 3 (`main.tex:220-340`) of `arXiv:2308.00340v1`: Seidel integral two-block
binary-string chain graphs, the `0^s 1^{2s} 0^{2s} 1^s` family and its `(3s)`-regular Seidel
switching, the `0 1^m 0^m 1^{n - 2m - 1}` discriminant-square integrality mechanism and all six
parametric families, minimum Seidel eigenvalue formulas, Seidel integrality of the cospectral pair
families, all twenty concrete graph entries of Table 2, and the spectral and switching analysis of
`0 1^5 0^5 1^4` alongside general `(2r)`-regular switching on `0 1^r 0^r 1^{r - 1}`.

## Main declarations

* `Papers.arxiv_2308_00340.charpoly_seidelMatrix_s_twoS_twoS_s`,
  `Papers.arxiv_2308_00340.isSeidelIntegral_s_twoS_twoS_s`,
  `Papers.arxiv_2308_00340.distinctSeidelEigenvalues_s_twoS_twoS_s`.
* `Papers.arxiv_2308_00340.middleHalfSwitchFinset`,
  `Papers.arxiv_2308_00340.isRegularOfDegree_three_mul_switch_s_twoS_twoS_s`,
  `Papers.arxiv_2308_00340.hasRegularInSwitchingClass_s_twoS_twoS_s`.
* `Papers.arxiv_2308_00340.minEigenvalue_s_twoS_twoS_s`,
  `Papers.arxiv_2308_00340.count_minEigenvalue_s_twoS_twoS_s`,
  `Papers.arxiv_2308_00340.counterexample_cor_mult_two_s_one`.
* `Papers.arxiv_2308_00340.charpoly_seidelMatrix_one_m_m`,
  `Papers.arxiv_2308_00340.isSeidelIntegral_one_m_m_of_sq`,
  `Papers.arxiv_2308_00340.isSeidelIntegral_chain_integral_2`,
  `Papers.arxiv_2308_00340.minEigenvalue_one_m_m`,
  `Papers.arxiv_2308_00340.isSeidelIntegral_th1_left`,
  `Papers.arxiv_2308_00340.isSeidelIntegral_th1_right`.
* `Papers.arxiv_2308_00340.charpoly_cor4`, `Papers.arxiv_2308_00340.biregularSevenSwitchFinset`,
  `Papers.arxiv_2308_00340.firstTwoBlocksSwitchFinset`,
  `Papers.arxiv_2308_00340.isRegularOfDegree_two_mul_switch_one_r_r_pred`,
  `Papers.arxiv_2308_00340.counterexample_cor4_hasRegularInSwitchingClass`,
  `Papers.arxiv_2308_00340.cor4_standing_hypotheses_and_refutation`,
  `Papers.arxiv_2308_00340.disproof_cor4_no_regular_switching`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.00340v1`):
* Theorem 3.1 (`\label{th2}`, `main.tex:226-235`): `charpoly_seidelMatrix_s_twoS_twoS_s`,
  `isSeidelIntegral_s_twoS_twoS_s`.
* Remark 3.2 (`main.tex:236-238`): `distinctSeidelEigenvalues_s_twoS_twoS_s`,
  `middleHalfSwitchFinset`, `isRegularOfDegree_three_mul_switch_s_twoS_twoS_s`,
  `hasRegularInSwitchingClass_s_twoS_twoS_s`, `counterexample_remark_th2_classify`.
* Corollary 3.3 (`main.tex:239-241`): `minEigenvalue_s_twoS_twoS_s`,
  `count_minEigenvalue_s_twoS_twoS_s`, `count_maxEigenvalue_s_twoS_twoS_s`,
  `counterexample_cor_mult_two_s_one`.
* Theorem 3.4 (`\label{chain_integral_2}`, `main.tex:243-298`): `card_one_m_m`,
  `charpoly_seidelMatrix_one_m_m`, `isSeidelIntegral_one_m_m_of_sq`,
  `isSeidelIntegral_three_r_r`, `isSeidelIntegral_thirteen_r_six_r`,
  `isSeidelIntegral_thirteen_r_two_r`, `isSeidelIntegral_quad_one`,
  `isSeidelIntegral_quad_two`, `isSeidelIntegral_quad_three`,
  `isSeidelIntegral_chain_integral_2`, `isSeidelIntegral_case4_pairs`.
* Corollary 3.5 (`main.tex:299-302`): `minEigenvalue_one_m_m`.
* Remark 3.6 (`main.tex:303-305`): `isSeidelIntegral_th1_left`, `isSeidelIntegral_th1_right`.
* Table 2 (`\label{chain_table2}`, `main.tex:306-335`):
  `charpoly_and_isSeidelIntegral_lhs_one_to_five`,
  `charpoly_and_isSeidelIntegral_lhs_six_to_ten`,
  `charpoly_and_isSeidelIntegral_rhs_first_five`,
  `charpoly_and_isSeidelIntegral_rhs_second_five`.
* Corollary 3.7 (`\label{cor4}`, `main.tex:336-339`): `card_cor4`, `charpoly_cor4`,
  `distinctSeidelEigenvalues_cor4`, `isSeidelIntegral_cor4`, `biregularSevenSwitchFinset`,
  `card_biregularSevenSwitchFinset`, `degree_seidelSwitch_biregularSevenSwitchFinset`,
  `exists_degree_seven_and_eight_cor4`, `firstTwoBlocksSwitchFinset`,
  `isRegularOfDegree_two_mul_switch_one_r_r_pred`, `isRegularOfDegree_ten_switch_cor4`,
  `counterexample_cor4_hasRegularInSwitchingClass`, `cor4_standing_hypotheses_and_refutation`,
  `disproof_cor4_no_regular_switching`.

## Formalization Notes

Documents and repairs three statement discrepancies in Section 3 of `arXiv:2308.00340v1` (see
`README.md#formalization-notes`):
* In `main.tex:236-238`, `0 1^3 0^3 1^2` (`chainGraph ![1, 3] ![3, 2]`, order `9`) also has three
  distinct Seidel eigenvalues and a `6`-regular (`3 * 2`) graph in its switching class, showing the
  converse of the classification remark does not hold (`counterexample_remark_th2_classify`).
* In `main.tex:239-241`, for `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`), the minimum Seidel eigenvalue
  `-(2s + 1)` has multiplicity `1` (whereas `4s - 1` has multiplicity `2`), rather than `2`
  (`count_minEigenvalue_s_twoS_twoS_s`, `counterexample_cor_mult_two_s_one`).
* In `main.tex:336-339`, switching `0 1^5 0^5 1^4` on the `6`-vertex union of its
  first two blocks yields a `10`-regular graph (`isRegularOfDegree_ten_switch_cor4`,
  `counterexample_cor4_hasRegularInSwitchingClass`, `cor4_standing_hypotheses_and_refutation`,
  `disproof_cor4_no_regular_switching`), as an instance of `(2r)`-regularity on
  `0 1^r 0^r 1^{r - 1}` (`isRegularOfDegree_two_mul_switch_one_r_r_pred`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2308_00340

/-- Finite-neighborhood instance for any decidable Seidel switching of `chainGraph s t`. -/
instance instLocallyFiniteSeidelSwitchChainGraph {k : ℕ} (s t : Fin k → ℕ)
    (U : Set (SimpleGraph.DoubleNestedVert s t)) [DecidablePred (· ∈ U)] :
    ((chainGraph s t).seidelSwitch U).LocallyFinite :=
  fun v ↦ @Subtype.fintype _ _
    (SimpleGraph.neighborSet.memDecidable ((chainGraph s t).seidelSwitch U) v) inferInstance

/-! ### Internal Factored-Polynomial and Block-Threshold Switching Helpers -/

section InternalHelpers

private lemma roots_four_linear {k : ℕ} {a b c : ℝ} :
    ((Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c)).roots =
      Multiset.replicate k (-1 : ℝ) + {a} + {b} + {c} := by
  have hx1 : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) := by simp
  rw [hx1]
  have hp0 : (Polynomial.X - Polynomial.C (-1) : ℝ[X]) ^ k ≠ 0 :=
    pow_ne_zero k (Polynomial.X_sub_C_ne_zero (-1))
  have ha0 : (Polynomial.X - Polynomial.C a) ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hb0 : (Polynomial.X - Polynomial.C b) ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hc0 : (Polynomial.X - Polynomial.C c) ≠ 0 := Polynomial.X_sub_C_ne_zero c
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 ha0) hb0) hc0),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp0 ha0) hb0),
    Polynomial.roots_mul (mul_ne_zero hp0 ha0),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma mem_roots_of_charpoly_four {p : ℝ[X]} {k : ℕ} {a b c x : ℝ}
    (hp : p = (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c)) :
    x ∈ p.roots ↔ (k ≠ 0 ∧ x = -1) ∨ x = a ∨ x = b ∨ x = c := by
  rw [hp, roots_four_linear]
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton]
  tauto

private lemma isSeidelIntegral_of_charpoly_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {a b c : ℝ}
    (hcp : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c))
    (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) (hc : ∃ z : ℤ, c = z) :
    IsSeidelIntegral G := by
  rw [isSeidelIntegral_iff, Matrix.hasIntegralSpectrum_iff]
  intro r hr
  rcases (mem_roots_of_charpoly_four hcp).mp hr with ⟨_, rfl⟩ | rfl | rfl | rfl
  · exact ⟨-1, by norm_num⟩
  · exact ha
  · exact hb
  · exact hc

private lemma isSeidelIntegral_of_charpoly_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {a b : ℝ}
    (hcp : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) ^ 2)
    (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    IsSeidelIntegral G := by
  refine isSeidelIntegral_of_charpoly_four (k := k) (a := a) (b := b) (c := b) ?_ ha hb hb
  rw [hcp]
  ring

private lemma distinctSeidelEigenvalues_eq_three_of_charpoly_sq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {a b : ℝ} (hk : 1 ≤ k)
    (hcp : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) ^ 2)
    (ha1 : a ≠ -1) (hb1 : b ≠ -1) (hab : a ≠ b) :
    distinctSeidelEigenvalues G = 3 := by
  have hcp4 : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C b) := by
    rw [hcp]
    ring
  rw [distinctSeidelEigenvalues_eq_card_toFinset_roots]
  have hfin : (G.seidelMatrix ℝ).charpoly.roots.toFinset = ({-1, a, b} : Finset ℝ) := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots_of_charpoly_four hcp4]
    have hk0 : k ≠ 0 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hfin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab]
  · simp [ha1.symm, hb1.symm]

private lemma charpoly_one_a_a_b_factored {a b k : ℕ} {r₁ r₂ r₃ : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 * a + b - 2 = k) (hr₁ : r₁ = 2 * (a : ℝ) - 1)
    (hsum : r₂ + r₃ = (b : ℝ) - 1)
    (hprod : r₂ * r₃ = -((b : ℝ) + 2 * (a : ℝ) * ((b : ℝ) + 1))) :
    ((chainGraph ![1, a] ![a, b]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) := by
  rw [charpoly_seidelMatrix_one_a_a_b ha hb, hk, ← hr₁]
  have hquad : (Polynomial.X + 1) ^ 2 - Polynomial.C ((b : ℝ) + 1) * (Polynomial.X + 1) -
      Polynomial.C (2 * (a : ℝ) * ((b : ℝ) + 1)) =
      (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) := by
    have hb1 : (b : ℝ) + 1 = r₂ + r₃ + 2 := by linarith
    have hba : 2 * (a : ℝ) * ((b : ℝ) + 1) = -r₂ * r₃ - (r₂ + r₃ + 1) := by linarith
    rw [hba, hb1]
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
    ring
  rw [hquad]
  ring

private lemma sum_doubleNestedVert_two {M : Type*} [AddCommMonoid M] {s₀ s₁ t₀ t₁ : ℕ}
    (f : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁] → M) :
    ∑ y : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁], f y =
      (∑ a : Fin s₀, f (.inl ⟨0, a⟩)) + (∑ a : Fin s₁, f (.inl ⟨1, a⟩)) +
        (∑ b : Fin t₀, f (.inr ⟨0, b⟩)) + (∑ b : Fin t₁, f (.inr ⟨1, b⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  abel

private lemma sum_fin_val_lt {n u : ℕ} (hu : u ≤ n) :
    (∑ a : Fin n, if a.val < u then (1 : ℕ) else 0) = u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hu' : u ≤ n := by omega
    have hsplit : ∀ a : Fin n,
        (if a.val < u + 1 then (1 : ℕ) else 0) =
          (if a.val < u then 1 else 0) + (if a = ⟨u, hu⟩ then 1 else 0) := by
      intro a
      by_cases hlt : a.val < u
      · have hne : a ≠ ⟨u, hu⟩ := fun h ↦ by simp [h] at hlt
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : a = ⟨u, hu⟩
        · subst heq; simp
        · have hne_val : a.val ≠ u := fun hv ↦ heq (Fin.ext hv)
          have hge : ¬ a.val < u + 1 := by omega
          simp [hlt, heq, hge]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hu']
    simp

private lemma sum_fin_val_not_lt {n u : ℕ} (hu : u ≤ n) :
    (∑ a : Fin n, if ¬ a.val < u then (1 : ℕ) else 0) = n - u := by
  have htot : (∑ a : Fin n, ((if a.val < u then (1 : ℕ) else 0) +
      (if ¬ a.val < u then 1 else 0))) = n := by
    have h1 : ∀ a : Fin n,
        (if a.val < u then (1 : ℕ) else 0) + (if ¬ a.val < u then 1 else 0) = 1 := by
      intro a; by_cases h : a.val < u <;> simp [h]
    simp_rw [h1]
    simp
  rw [Finset.sum_add_distrib, sum_fin_val_lt hu] at htot
  omega

private def blockThresholdPred {s₀ s₁ t₀ t₁ : ℕ} (u₀ u₁ v₀ v₁ : ℕ) :
    SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁] → Bool
  | .inl ⟨i, a⟩ => if i = 0 then decide (a.val < u₀) else decide (a.val < u₁)
  | .inr ⟨j, b⟩ => if j = 0 then decide (b.val < v₀) else decide (b.val < v₁)

private def blockThresholdFinset {s₀ s₁ t₀ t₁ : ℕ} (u₀ u₁ v₀ v₁ : ℕ) :
    Finset (SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁]) :=
  Finset.univ.filter fun x ↦ blockThresholdPred u₀ u₁ v₀ v₁ x = true

@[simp]
private lemma mem_blockThresholdFinset {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℕ}
    {x : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁]} :
    x ∈ blockThresholdFinset (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁) u₀ u₁ v₀ v₁ ↔
      match x with
      | .inl ⟨i, a⟩ => if i = 0 then a.val < u₀ else a.val < u₁
      | .inr ⟨j, b⟩ => if j = 0 then b.val < v₀ else b.val < v₁ := by
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · by_cases hi : i = 0 <;> simp [blockThresholdFinset, blockThresholdPred, hi]
  · by_cases hj : j = 0 <;> simp [blockThresholdFinset, blockThresholdPred, hj]

private lemma card_blockThresholdFinset {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℕ}
    (hu₀ : u₀ ≤ s₀) (hu₁ : u₁ ≤ s₁) (hv₀ : v₀ ≤ t₀) (hv₁ : v₁ ≤ t₁) :
    (blockThresholdFinset (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁) u₀ u₁ v₀ v₁).card =
      u₀ + u₁ + v₀ + v₁ := by
  rw [blockThresholdFinset, Finset.card_filter, sum_doubleNestedVert_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    blockThresholdPred]
  simp only [Fin.isValue, ↓reduceIte, decide_eq_true_eq, one_ne_zero]
  rw [sum_fin_val_lt hu₀, sum_fin_val_lt hu₁, sum_fin_val_lt hv₀, sum_fin_val_lt hv₁]

private lemma seidelSwitch_adj_iff_no_ne {V : Type*} (G : SimpleGraph V) (U : Set V) (x y : V) :
    (G.seidelSwitch U).Adj x y ↔ ((x ∈ U ↔ y ∈ U) ↔ G.Adj x y) := by
  rw [SimpleGraph.seidelSwitch_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact G.loopless.irrefl x (h.mp Iff.rfl)

private lemma degree_seidelSwitch_congr {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Finset V}
    (h : U₁ = U₂) (v : V) [inst₁ : Fintype ((G.seidelSwitch (U₁ : Set V)).neighborSet v)]
    [inst₂ : Fintype ((G.seidelSwitch (U₂ : Set V)).neighborSet v)] :
    (G.seidelSwitch (U₁ : Set V)).degree v = (G.seidelSwitch (U₂ : Set V)).degree v := by
  subst h
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

private lemma isRegularOfDegree_congr_inst {V : Type*} (G : SimpleGraph V) (d : ℕ)
    {inst₁ inst₂ : G.LocallyFinite}
    (h : @SimpleGraph.IsRegularOfDegree V G inst₁ d) :
    @SimpleGraph.IsRegularOfDegree V G inst₂ d := by
  obtain rfl : inst₁ = inst₂ := funext fun _ ↦ Subsingleton.elim _ _
  exact h

private lemma degree_seidelSwitch_blockThreshold {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℕ}
    (hu₀ : u₀ ≤ s₀) (hu₁ : u₁ ≤ s₁) (hv₀ : v₀ ≤ t₀) (hv₁ : v₁ ≤ t₁)
    (x : SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁]) :
    ((chainGraph ![s₀, s₁] ![t₀, t₁]).seidelSwitch
        ((blockThresholdFinset u₀ u₁ v₀ v₁ :
          Finset (SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁])) : Set _)).degree x =
      match x with
      | .inl ⟨i, a⟩ =>
        if i = 0 then
          if a.val < u₀ then (s₀ - u₀) + (s₁ - u₁) + v₀ + v₁
          else u₀ + u₁ + (t₀ - v₀) + (t₁ - v₁)
        else
          if a.val < u₁ then (s₀ - u₀) + (s₁ - u₁) + (t₀ - v₀) + v₁
          else u₀ + u₁ + v₀ + (t₁ - v₁)
      | .inr ⟨j, b⟩ =>
        if j = 0 then
          if b.val < v₀ then u₀ + (s₁ - u₁) + (t₀ - v₀) + (t₁ - v₁)
          else (s₀ - u₀) + u₁ + v₀ + v₁
        else
          if b.val < v₁ then u₀ + u₁ + (t₀ - v₀) + (t₁ - v₁)
          else (s₀ - u₀) + (s₁ - u₁) + v₀ + v₁ := by
  let U : Set (SimpleGraph.DoubleNestedVert ![s₀, s₁] ![t₀, t₁]) :=
    ↑(blockThresholdFinset (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁) u₀ u₁ v₀ v₁)
  let H := (chainGraph ![s₀, s₁] ![t₀, t₁]).seidelSwitch U
  have hdeg : H.degree x = ∑ y, if H.Adj x y then 1 else 0 := by
    rw [SimpleGraph.degree, ← Finset.card_filter]
    congr 1
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, sum_doubleNestedVert_two]
  have hadj : ∀ y, H.Adj x y ↔ ((x ∈ U ↔ y ∈ U) ↔ (chainGraph ![s₀, s₁] ![t₀, t₁]).Adj x y) :=
    fun y ↦ seidelSwitch_adj_iff_no_ne _ U x y
  simp_rw [hadj]
  clear hdeg hadj
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a
    · change Fin s₀ at a
      by_cases ha : a.val < u₀ <;>
        simp only [U, Fin.zero_eta, Fin.isValue, Finset.mem_coe, mem_blockThresholdFinset,
          ↓reduceIte, one_ne_zero, ha, chainGraph_adj_inl_inr, not_chainGraph_adj_inl_inl,
          Fin.zero_le, iff_true, iff_false, true_iff, false_iff, not_not] <;>
        [rw [sum_fin_val_not_lt hu₀, sum_fin_val_not_lt hu₁, sum_fin_val_lt hv₀,
          sum_fin_val_lt hv₁];
         rw [sum_fin_val_lt hu₀, sum_fin_val_lt hu₁, sum_fin_val_not_lt hv₀,
          sum_fin_val_not_lt hv₁]]
    · change Fin s₁ at a
      by_cases ha : a.val < u₁ <;>
        simp only [U, Fin.mk_one, Fin.isValue, Finset.mem_coe, mem_blockThresholdFinset,
          ↓reduceIte, one_ne_zero, ha, chainGraph_adj_inl_inr, not_chainGraph_adj_inl_inl,
          show ¬ ((1 : Fin 2) ≤ 0) by decide, le_refl,
          iff_true, iff_false, true_iff, false_iff, not_not] <;>
        [rw [sum_fin_val_not_lt hu₀, sum_fin_val_not_lt hu₁, sum_fin_val_not_lt hv₀,
          sum_fin_val_lt hv₁];
         rw [sum_fin_val_lt hu₀, sum_fin_val_lt hu₁, sum_fin_val_lt hv₀,
          sum_fin_val_not_lt hv₁]]
  · revert b
    fin_cases j <;> intro b
    · change Fin t₀ at b
      by_cases hb : b.val < v₀ <;>
        simp only [U, Fin.zero_eta, Fin.isValue, Finset.mem_coe, mem_blockThresholdFinset,
          ↓reduceIte, one_ne_zero, hb, chainGraph_adj_inr_inl, not_chainGraph_adj_inr_inr,
          Fin.zero_le, show ¬ ((1 : Fin 2) ≤ 0) by decide,
          iff_true, iff_false, true_iff, false_iff, not_not] <;>
        [rw [sum_fin_val_lt hu₀, sum_fin_val_not_lt hu₁, sum_fin_val_not_lt hv₀,
          sum_fin_val_not_lt hv₁];
         rw [sum_fin_val_not_lt hu₀, sum_fin_val_lt hu₁, sum_fin_val_lt hv₀,
          sum_fin_val_lt hv₁]]
    · change Fin t₁ at b
      by_cases hb : b.val < v₁ <;>
        simp only [U, Fin.mk_one, Fin.isValue, Finset.mem_coe, mem_blockThresholdFinset,
          ↓reduceIte, one_ne_zero, hb, chainGraph_adj_inr_inl, not_chainGraph_adj_inr_inr,
          Fin.zero_le, le_refl, iff_true, iff_false, true_iff, false_iff, not_not] <;>
        [rw [sum_fin_val_lt hu₀, sum_fin_val_lt hu₁, sum_fin_val_not_lt hv₀,
          sum_fin_val_not_lt hv₁];
         rw [sum_fin_val_not_lt hu₀, sum_fin_val_not_lt hu₁, sum_fin_val_lt hv₀,
          sum_fin_val_lt hv₁]]

end InternalHelpers

/-! ### 1. The `0^s 1^{2s} 0^{2s} 1^s` Family, `(3s)`-Regular Switching, and Multiplicity -/

section SymmetricSixSFamily

/-- Seidel characteristic polynomial of the chain graph `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`):
`(X + 1)^{6s - 3} (X - (-(2s + 1))) (X - (4s - 1))^2`. -/
theorem charpoly_seidelMatrix_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (6 * s - 3) *
        (Polynomial.X - Polynomial.C (-(2 * (s : ℝ) + 1))) *
        (Polynomial.X - Polynomial.C (4 * (s : ℝ) - 1)) ^ 2 := by
  have h2s : 1 ≤ 2 * s := by omega
  rw [charpoly_seidelMatrix_chainGraph_two hs h2s h2s hs]
  have hexp : s + 2 * s + 2 * s + s - 3 = 6 * s - 3 := by omega
  rw [hexp]
  push_cast
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

/-- Every chain graph with binary string `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`) is Seidel integral. -/
theorem isSeidelIntegral_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    IsSeidelIntegral (chainGraph ![s, 2 * s] ![2 * s, s]) := by
  refine isSeidelIntegral_of_charpoly_sq (charpoly_seidelMatrix_s_twoS_twoS_s hs)
    ⟨-(2 * (s : ℤ) + 1), ?_⟩ ⟨4 * (s : ℤ) - 1, ?_⟩ <;> push_cast <;> ring

/-- Every chain graph `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`) has exactly `3` distinct real Seidel
eigenvalues (`-1`, `-(2s + 1)`, and `4s - 1`). -/
theorem distinctSeidelEigenvalues_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    distinctSeidelEigenvalues (chainGraph ![s, 2 * s] ![2 * s, s]) = 3 := by
  have hk : 1 ≤ 6 * s - 3 := by omega
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  exact distinctSeidelEigenvalues_eq_three_of_charpoly_sq hk
    (charpoly_seidelMatrix_s_twoS_twoS_s hs) (by linarith) (by linarith) (by linarith)

/-- Switching subset of `0^s 1^{2s} 0^{2s} 1^s` selecting `s` vertices from `0^{2s}`
(`i = 1, a < s`) and `s` vertices from `1^{2s}` (`j = 0, b < s`). -/
def middleHalfSwitchFinset (s : ℕ) :
    Finset (SimpleGraph.DoubleNestedVert ![s, 2 * s] ![2 * s, s]) :=
  Finset.univ.filter fun x ↦
    (match x with
      | .inl ⟨i, a⟩ => decide (i = 1 ∧ a.val < s)
      | .inr ⟨j, b⟩ => decide (j = 0 ∧ b.val < s)) = true

@[simp]
theorem mem_middleHalfSwitchFinset {s : ℕ}
    {x : SimpleGraph.DoubleNestedVert ![s, 2 * s] ![2 * s, s]} :
    x ∈ middleHalfSwitchFinset s ↔
      match x with
      | .inl ⟨i, a⟩ => i = 1 ∧ a.val < s
      | .inr ⟨j, b⟩ => j = 0 ∧ b.val < s := by
  rcases x with ⟨i, a⟩ | ⟨j, b⟩ <;>
    simp only [middleHalfSwitchFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]

private lemma middleHalfSwitchFinset_eq_blockThreshold (s : ℕ) :
    middleHalfSwitchFinset s =
      blockThresholdFinset (s₀ := s) (s₁ := 2 * s) (t₀ := 2 * s) (t₁ := s) 0 s s 0 := by
  ext x
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a <;> simp [Fin.isValue]
  · revert b
    fin_cases j <;> intro b <;> simp [Fin.isValue]

/-- `middleHalfSwitchFinset s` contains `2s` vertices. -/
theorem card_middleHalfSwitchFinset (s : ℕ) : (middleHalfSwitchFinset s).card = 2 * s := by
  rw [middleHalfSwitchFinset_eq_blockThreshold,
    card_blockThresholdFinset (Nat.zero_le s) (by omega) (by omega) (Nat.zero_le s)]
  omega

/-- Seidel switching `0^s 1^{2s} 0^{2s} 1^s` on `middleHalfSwitchFinset s` yields a `(3s)`-regular
graph. -/
theorem isRegularOfDegree_three_mul_switch_s_twoS_twoS_s (s : ℕ) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).seidelSwitch
      (middleHalfSwitchFinset s : Set _)).IsRegularOfDegree (3 * s) := by
  intro x
  rw [degree_seidelSwitch_congr _ (middleHalfSwitchFinset_eq_blockThreshold s),
    degree_seidelSwitch_blockThreshold (Nat.zero_le s) (by omega) (by omega) (Nat.zero_le s)]
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a
    · simp [Fin.isValue]; omega
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      split_ifs <;> omega
  · revert b
    fin_cases j <;> intro b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      split_ifs <;> omega
    · simp [Fin.isValue]; omega

/-- Every chain graph `0^s 1^{2s} 0^{2s} 1^s` contains a regular graph in its Seidel switching
class. -/
theorem hasRegularInSwitchingClass_s_twoS_twoS_s (s : ℕ) :
    HasRegularInSwitchingClass (chainGraph ![s, 2 * s] ![2 * s, s]) := by
  rw [hasRegularInSwitchingClass_iff]
  exact ⟨middleHalfSwitchFinset s, 3 * s,
    isRegularOfDegree_congr_inst _ _ (isRegularOfDegree_three_mul_switch_s_twoS_twoS_s s)⟩

private lemma charpoly_seidelMatrix_s_twoS_twoS_s_four {s : ℕ} (hs : 1 ≤ s) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (6 * s - 3) *
        (Polynomial.X - Polynomial.C (-(2 * (s : ℝ) + 1))) *
        (Polynomial.X - Polynomial.C (4 * (s : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (4 * (s : ℝ) - 1)) := by
  rw [charpoly_seidelMatrix_s_twoS_twoS_s hs]
  ring

/-- Minimum Seidel eigenvalue of `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`): `λ_min = -(2s + 1)`. -/
theorem minEigenvalue_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).isSymm_seidelMatrix ℝ).minEigenvalue =
      -(2 * (s : ℝ) + 1) := by
  have hcp := charpoly_seidelMatrix_s_twoS_twoS_s_four hs
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  refine minEigenvalue_eq_of_mem_roots _ ?_ fun r hr ↦ ?_
  · rw [mem_roots_of_charpoly_four hcp]
    exact Or.inr (Or.inl rfl)
  · rcases (mem_roots_of_charpoly_four hcp).mp hr with ⟨_, rfl⟩ | rfl | rfl | rfl <;> linarith

/-- Multiplicity of the minimum Seidel eigenvalue `-(2s + 1)` of `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`)
is `1`. -/
theorem count_minEigenvalue_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).seidelMatrix ℝ).charpoly.roots.count
      (-(2 * (s : ℝ) + 1)) = 1 := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [charpoly_seidelMatrix_s_twoS_twoS_s_four hs, roots_four_linear]
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
  split_ifs <;> linarith

/-- Multiplicity of the largest Seidel eigenvalue `4s - 1` of `0^s 1^{2s} 0^{2s} 1^s` (`1 ≤ s`)
is `2`. -/
theorem count_maxEigenvalue_s_twoS_twoS_s {s : ℕ} (hs : 1 ≤ s) :
    ((chainGraph ![s, 2 * s] ![2 * s, s]).seidelMatrix ℝ).charpoly.roots.count
      (4 * (s : ℝ) - 1) = 2 := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [charpoly_seidelMatrix_s_twoS_twoS_s_four hs, roots_four_linear]
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
  split_ifs <;> linarith

/-- At `s = 1` (`0 1^2 0^2 1`), the minimum Seidel eigenvalue `-3` does not have multiplicity `2`
(its multiplicity is `1`). -/
theorem counterexample_cor_mult_two_s_one :
    ((chainGraph ![1, 2] ![2, 1]).seidelMatrix ℝ).charpoly.roots.count
      (-(2 * (1 : ℝ) + 1)) ≠ 2 := by
  have h := count_minEigenvalue_s_twoS_twoS_s (s := 1) (by decide)
  rw [Nat.cast_one] at h
  rw [h]
  decide

end SymmetricSixSFamily

/-! ### 2. The `0 1^m 0^m 1^{n - 2m - 1}` Families, Minimum Eigenvalue, and Concrete Spectra -/

section ParametricIntegralFamilies

/-- Vertex count of `chainGraph ![1, m] ![m, n - 2 * m - 1]` when `2 * m + 1 ≤ n`. -/
theorem card_one_m_m {n m : ℕ} (hn : 2 * m + 1 ≤ n) :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, m] ![m, n - 2 * m - 1]) = n := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, Fin.sum_univ_two, Fin.sum_univ_two,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

/-- Factored Seidel characteristic polynomial of the `n`-vertex chain graph
`0 1^m 0^m 1^{n - 2m - 1}` (`1 ≤ m`, `2m + 2 ≤ n`), exhibiting eigenvalues `-1` (multiplicity
`n - 3`), `2m - 1`, and `-(m + 1) + (n ± √((n - 2m)(n + 6m))) / 2`. -/
theorem charpoly_seidelMatrix_one_m_m {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) :
    ((chainGraph ![1, m] ![m, n - 2 * m - 1]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 3) *
        (Polynomial.X - Polynomial.C (2 * (m : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (-((m : ℝ) + 1) +
          ((n : ℝ) + Real.sqrt (((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ))) / 2)) *
        (Polynomial.X - Polynomial.C (-((m : ℝ) + 1) +
          ((n : ℝ) - Real.sqrt (((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ))) / 2)) := by
  have hb : 1 ≤ n - 2 * m - 1 := by omega
  let Δ : ℝ := ((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ)
  have hΔ : 0 ≤ Δ := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
  have hsub1 : ((n - 2 * m : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub2 : ((n - 2 * m - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), hsub1]; norm_num
  refine charpoly_one_a_a_b_factored hm hb (by omega) rfl ?_ ?_
  · rw [hsub2]; ring
  · change (-((m : ℝ) + 1) + ((n : ℝ) + Real.sqrt Δ) / 2) *
        (-((m : ℝ) + 1) + ((n : ℝ) - Real.sqrt Δ) / 2) = _
    calc (-((m : ℝ) + 1) + ((n : ℝ) + Real.sqrt Δ) / 2) *
          (-((m : ℝ) + 1) + ((n : ℝ) - Real.sqrt Δ) / 2)
      _ = (-((m : ℝ) + 1) + (n : ℝ) / 2) ^ 2 - (Real.sqrt Δ * Real.sqrt Δ) / 4 := by ring
      _ = (-((m : ℝ) + 1) + (n : ℝ) / 2) ^ 2 - Δ / 4 := by rw [hsq]
      _ = -(((n - 2 * m - 1 : ℕ) : ℝ) +
            2 * (m : ℝ) * (((n - 2 * m - 1 : ℕ) : ℝ) + 1)) := by
        simp only [Δ, hsub1, hsub2]; push_cast; ring

/-- Perfect-square discriminant criterion: if `(n - 2m)(n + 6m) = q^2` for `q : ℕ` (`1 ≤ m`,
`2m + 2 ≤ n`), then `0 1^m 0^m 1^{n - 2m - 1}` is Seidel integral. -/
theorem isSeidelIntegral_one_m_m_of_sq {n m q : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n)
    (hsq : (n - 2 * m) * (n + 6 * m) = q ^ 2) :
    IsSeidelIntegral (chainGraph ![1, m] ![m, n - 2 * m - 1]) := by
  have h1 : ((n - 2 * m) * (n + 6 * m)) % 2 = ((n % 2) * (n % 2)) % 2 := by
    rw [Nat.mul_mod, show (n - 2 * m) % 2 = n % 2 by omega, show (n + 6 * m) % 2 = n % 2 by omega]
  have h2 : (q ^ 2) % 2 = ((q % 2) * (q % 2)) % 2 := by rw [sq, Nat.mul_mod]
  have hparity : n % 2 = q % 2 := by
    have h3 : ((n % 2) * (n % 2)) % 2 = ((q % 2) * (q % 2)) % 2 := by rw [← h1, hsq, h2]
    rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
      rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2 <;> simp_all
  let d : ℕ := (n + q) / 2
  have hd : 2 * d = n + q := by omega
  have hdR : 2 * (d : ℝ) = (n : ℝ) + (q : ℝ) := by exact_mod_cast hd
  have hsqrt : Real.sqrt (((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ)) = (q : ℝ) := by
    have hcast : ((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
      exact_mod_cast hsq
    rw [hcast, Real.sqrt_sq (Nat.cast_nonneg q)]
  have hcp := charpoly_seidelMatrix_one_m_m hm hn
  rw [hsqrt] at hcp
  refine isSeidelIntegral_of_charpoly_four hcp
    ⟨2 * (m : ℤ) - 1, by push_cast; ring⟩
    ⟨-((m : ℤ) + 1) + (d : ℤ), by push_cast; linarith⟩
    ⟨-((m : ℤ) + 1) + (d : ℤ) - (q : ℤ), by push_cast; linarith⟩

/-- For `2 ≤ r`, the `(3r)`-vertex chain graph `0 1^r 0^r 1^{r - 1}` is Seidel integral. -/
theorem isSeidelIntegral_three_r_r {r : ℕ} (hr : 2 ≤ r) :
    IsSeidelIntegral (chainGraph ![1, r] ![r, 3 * r - 2 * r - 1]) := by
  refine isSeidelIntegral_one_m_m_of_sq (q := 3 * r) (by omega) (by omega) ?_
  rw [show 3 * r - 2 * r = r by omega]
  ring

/-- For `2 ≤ r`, the `(13r)`-vertex chain graph `0 1^{6r} 0^{6r} 1^{r - 1}` is Seidel integral. -/
theorem isSeidelIntegral_thirteen_r_six_r {r : ℕ} (hr : 2 ≤ r) :
    IsSeidelIntegral (chainGraph ![1, 6 * r] ![6 * r, 13 * r - 2 * (6 * r) - 1]) := by
  refine isSeidelIntegral_one_m_m_of_sq (q := 7 * r) (by omega) (by omega) ?_
  rw [show 13 * r - 2 * (6 * r) = r by omega]
  ring

/-- For `2 ≤ r`, the `(13r)`-vertex chain graph `0 1^{2r} 0^{2r} 1^{9r - 1}` is Seidel integral. -/
theorem isSeidelIntegral_thirteen_r_two_r {r : ℕ} (hr : 2 ≤ r) :
    IsSeidelIntegral (chainGraph ![1, 2 * r] ![2 * r, 13 * r - 2 * (2 * r) - 1]) := by
  refine isSeidelIntegral_one_m_m_of_sq (q := 15 * r) (by omega) (by omega) ?_
  rw [show 13 * r - 2 * (2 * r) = 9 * r by omega]
  ring

/-- For `1 ≤ r`, the `(2r^2 + 2r + 2)`-vertex chain graph with `m = r^2 + r` is Seidel integral. -/
theorem isSeidelIntegral_quad_one {r : ℕ} (hr : 1 ≤ r) :
    IsSeidelIntegral
      (chainGraph ![1, r ^ 2 + r] ![r ^ 2 + r, (2 * r ^ 2 + 2 * r + 2) - 2 * (r ^ 2 + r) - 1]) := by
  have hm : 1 ≤ r ^ 2 + r := by nlinarith
  refine isSeidelIntegral_one_m_m_of_sq (q := 4 * r + 2) hm (by omega) ?_
  rw [show 2 * r ^ 2 + 2 * r + 2 - 2 * (r ^ 2 + r) = 2 by omega]
  ring

/-- For `3 ≤ r`, the `(4r^2 - 2r + 1)`-vertex chain graph with `m = r` is Seidel integral. -/
theorem isSeidelIntegral_quad_two {r : ℕ} (hr : 3 ≤ r) :
    IsSeidelIntegral (chainGraph ![1, r] ![r, (4 * r ^ 2 - 2 * r + 1) - 2 * r - 1]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hn1 : 4 * (3 + k) ^ 2 - 2 * (3 + k) + 1 = 4 * k ^ 2 + 22 * k + 31 := by
    have : 2 * (3 + k) ≤ 4 * (3 + k) ^ 2 := by nlinarith
    zify [this]; ring
  refine isSeidelIntegral_one_m_m_of_sq (q := 4 * k ^ 2 + 24 * k + 35) (by omega)
    (by rw [hn1]; nlinarith) ?_
  rw [hn1, show 4 * k ^ 2 + 22 * k + 31 - 2 * (3 + k) = 4 * k ^ 2 + 20 * k + 25 by
    have : 2 * (3 + k) ≤ 4 * k ^ 2 + 22 * k + 31 := by nlinarith
    zify [this]; ring]
  ring

/-- For `1 ≤ r`, the `(4r^2 + 4r + 4)`-vertex chain graph with `m = 2r^2 + 2r` is Seidel
integral. -/
theorem isSeidelIntegral_quad_three {r : ℕ} (hr : 1 ≤ r) :
    IsSeidelIntegral (chainGraph ![1, 2 * r ^ 2 + 2 * r]
      ![2 * r ^ 2 + 2 * r, (4 * r ^ 2 + 4 * r + 4) - 2 * (2 * r ^ 2 + 2 * r) - 1]) := by
  have hm : 1 ≤ 2 * r ^ 2 + 2 * r := by nlinarith
  refine isSeidelIntegral_one_m_m_of_sq (q := 8 * r + 4) hm (by omega) ?_
  rw [show 4 * r ^ 2 + 4 * r + 4 - 2 * (2 * r ^ 2 + 2 * r) = 4 by omega]
  ring

/-- Unified parametric Seidel integrality theorem for `0 1^m 0^m 1^{n - 2m - 1}` across all five
case rows: `(3r, r)` (`2 ≤ r`), `(13r, 6r)` or `(13r, 2r)` (`2 ≤ r`),
`(2r^2 + 2r + 2, r^2 + r)` (`1 ≤ r`), `(4r^2 - 2r + 1, r)` (`3 ≤ r`), and
`(4r^2 + 4r + 4, 2r^2 + 2r)` (`1 ≤ r`). -/
theorem isSeidelIntegral_chain_integral_2 {n m : ℕ}
    (h : (∃ r : ℕ, 2 ≤ r ∧ (n, m) = (3 * r, r)) ∨
      (∃ r : ℕ, 2 ≤ r ∧ ((n, m) = (13 * r, 6 * r) ∨ (n, m) = (13 * r, 2 * r))) ∨
      (∃ r : ℕ, 1 ≤ r ∧ (n, m) = (2 * r ^ 2 + 2 * r + 2, r ^ 2 + r)) ∨
      (∃ r : ℕ, 3 ≤ r ∧ (n, m) = (4 * r ^ 2 - 2 * r + 1, r)) ∨
      (∃ r : ℕ, 1 ≤ r ∧ (n, m) = (4 * r ^ 2 + 4 * r + 4, 2 * r ^ 2 + 2 * r))) :
    IsSeidelIntegral (chainGraph ![1, m] ![m, n - 2 * m - 1]) := by
  rcases h with ⟨r, hr, hnm⟩ | ⟨r, hr, hnm | hnm⟩ | ⟨r, hr, hnm⟩ | ⟨r, hr, hnm⟩ | ⟨r, hr, hnm⟩ <;>
    rcases Prod.mk.inj hnm with ⟨rfl, rfl⟩
  · exact isSeidelIntegral_three_r_r hr
  · exact isSeidelIntegral_thirteen_r_six_r hr
  · exact isSeidelIntegral_thirteen_r_two_r hr
  · exact isSeidelIntegral_quad_one hr
  · exact isSeidelIntegral_quad_two hr
  · exact isSeidelIntegral_quad_three hr

/-- Seidel integrality of `0 1^m 0^m 1^{n - 2m - 1}` for the three sporadic pairs
`(n, m) ∈ {(6, 2), (14, 6), (12, 4)}`. -/
theorem isSeidelIntegral_case4_pairs {n m : ℕ}
    (h : (n, m) = (6, 2) ∨ (n, m) = (14, 6) ∨ (n, m) = (12, 4)) :
    IsSeidelIntegral (chainGraph ![1, m] ![m, n - 2 * m - 1]) := by
  rcases h with hnm | hnm | hnm <;> rcases Prod.mk.inj hnm with ⟨rfl, rfl⟩
  · exact isSeidelIntegral_one_m_m_of_sq (q := 6) (by decide) (by decide) (by decide)
  · exact isSeidelIntegral_one_m_m_of_sq (q := 10) (by decide) (by decide) (by decide)
  · exact isSeidelIntegral_one_m_m_of_sq (q := 12) (by decide) (by decide) (by decide)

/-- Minimum Seidel eigenvalue of `0 1^m 0^m 1^{n - 2m - 1}` (`1 ≤ m`, `2m + 2 ≤ n`):
`λ_min = -(m + 1) + (n - √((n - 2m)(n + 6m))) / 2`. -/
theorem minEigenvalue_one_m_m {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) :
    ((chainGraph ![1, m] ![m, n - 2 * m - 1]).isSymm_seidelMatrix ℝ).minEigenvalue =
      -((m : ℝ) + 1) +
        ((n : ℝ) - Real.sqrt (((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ))) / 2 := by
  let Δ : ℝ := ((n - 2 * m : ℕ) : ℝ) * ((n + 6 * m : ℕ) : ℝ)
  have hcp := charpoly_seidelMatrix_one_m_m hm hn
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub_pos : (0 : ℝ) < ((n - 2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2 * m)
  have hlt_add : ((n - 2 * m : ℕ) : ℝ) < ((n + 6 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 2 * m < n + 6 * m)
  have hsq_lt : ((n - 2 * m : ℕ) : ℝ) ^ 2 < Δ := by
    rw [sq]; exact mul_lt_mul_of_pos_left hlt_add hsub_pos
  have hsqrt_gt : (n : ℝ) - 2 * (m : ℝ) < Real.sqrt Δ := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Nat.cast_sub (by omega)] at h1
    push_cast at h1
    exact h1
  have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  refine minEigenvalue_eq_of_mem_roots _ ?_ fun r hr ↦ ?_
  · rw [mem_roots_of_charpoly_four hcp]
    exact Or.inr (Or.inr (Or.inr rfl))
  · rcases (mem_roots_of_charpoly_four hcp).mp hr with ⟨_, rfl⟩ | rfl | rfl | rfl <;> linarith

/-- When `1 ≤ r` and `2m = 3(r + 1)`, the left Seidel-cospectral family member
`0 1^m 0^m 1^{2m + r}` is Seidel integral. -/
theorem isSeidelIntegral_th1_left {m r : ℕ} (hr : 1 ≤ r) (hm : 2 * m = 3 * (r + 1)) :
    IsSeidelIntegral (chainGraph ![1, m] ![m, 2 * m + r]) := by
  have hr2 : 2 ≤ r + 1 := Nat.succ_le_succ hr
  have hm1 : 1 ≤ m := by
    have := Nat.mul_le_mul_left 3 hr2
    omega
  have hn : 2 * m + 2 ≤ 4 * m + r + 1 := by
    have := Nat.add_le_add_left hr2 (2 * m)
    omega
  have hrew : (4 * m + r + 1) - 2 * m - 1 = 2 * m + r := by omega
  rw [← hrew]
  refine isSeidelIntegral_one_m_m_of_sq (q := 8 * (r + 1)) hm1 hn ?_
  have h1 : 4 * m + r + 1 - 2 * m = 4 * (r + 1) := by omega
  have h2 : 4 * m + r + 1 + 6 * m = 16 * (r + 1) := by omega
  rw [h1, h2]
  ring

/-- When `1 ≤ r` and `2m = 3(r + 1)`, the right Seidel-cospectral family member
`0 1^{2m} 0^{2m} 1^r` is Seidel integral. -/
theorem isSeidelIntegral_th1_right {m r : ℕ} (hr : 1 ≤ r) (hm : 2 * m = 3 * (r + 1)) :
    IsSeidelIntegral (chainGraph ![1, 2 * m] ![2 * m, r]) := by
  have hr2 : 2 ≤ r + 1 := Nat.succ_le_succ hr
  have hm1 : 1 ≤ 2 * m := by
    have := Nat.mul_le_mul_left 3 hr2
    omega
  have hn : 2 * (2 * m) + 2 ≤ 4 * m + r + 1 := by
    have := Nat.add_le_add_left hr2 (4 * m)
    omega
  have hrew : (4 * m + r + 1) - 2 * (2 * m) - 1 = r := by omega
  rw [← hrew]
  refine isSeidelIntegral_one_m_m_of_sq (q := 5 * (r + 1)) hm1 hn ?_
  have h1 : 4 * m + r + 1 - 2 * (2 * m) = r + 1 := by omega
  have h2 : 4 * m + r + 1 + 6 * (2 * m) = 25 * (r + 1) := by omega
  rw [h1, h2]
  ring

end ParametricIntegralFamilies

/-! ### 3. Concrete Seidel Integral Chain Graph Spectra -/

section ConcreteIntegralSpectra

/-- Exact Seidel characteristic polynomials and Seidel integrality for `0^s 1^{2s} 0^{2s} 1^s` at
`s = 1, 2, 3, 4, 5`. -/
theorem charpoly_and_isSeidelIntegral_lhs_one_to_five :
    (((chainGraph ![1, 2] ![2, 1]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 3 * (Polynomial.X + 3) * (Polynomial.X - 3) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![1, 2] ![2, 1])) ∧
    (((chainGraph ![2, 4] ![4, 2]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 9 * (Polynomial.X + 5) * (Polynomial.X - 7) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![2, 4] ![4, 2])) ∧
    (((chainGraph ![3, 6] ![6, 3]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 15 * (Polynomial.X + 7) * (Polynomial.X - 11) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![3, 6] ![6, 3])) ∧
    (((chainGraph ![4, 8] ![8, 4]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 21 * (Polynomial.X + 9) * (Polynomial.X - 15) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![4, 8] ![8, 4])) ∧
    (((chainGraph ![5, 10] ![10, 5]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 27 * (Polynomial.X + 11) * (Polynomial.X - 19) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![5, 10] ![10, 5])) := by
  refine ⟨⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 1) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 2) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 3) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 4) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 5) (by decide)⟩⟩
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 1) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 2) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 3) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 4) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 5) (by decide)]
    norm_num; simp only [map_ofNat]

/-- Exact Seidel characteristic polynomials and Seidel integrality for `0^s 1^{2s} 0^{2s} 1^s` at
`s = 6, 7, 8, 9, 10`. -/
theorem charpoly_and_isSeidelIntegral_lhs_six_to_ten :
    (((chainGraph ![6, 12] ![12, 6]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 33 * (Polynomial.X + 13) * (Polynomial.X - 23) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![6, 12] ![12, 6])) ∧
    (((chainGraph ![7, 14] ![14, 7]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 39 * (Polynomial.X + 15) * (Polynomial.X - 27) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![7, 14] ![14, 7])) ∧
    (((chainGraph ![8, 16] ![16, 8]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 45 * (Polynomial.X + 17) * (Polynomial.X - 31) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![8, 16] ![16, 8])) ∧
    (((chainGraph ![9, 18] ![18, 9]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 51 * (Polynomial.X + 19) * (Polynomial.X - 35) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![9, 18] ![18, 9])) ∧
    (((chainGraph ![10, 20] ![20, 10]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 57 * (Polynomial.X + 21) * (Polynomial.X - 39) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![10, 20] ![20, 10])) := by
  refine ⟨⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 6) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 7) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 8) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 9) (by decide)⟩,
    ⟨?_, isSeidelIntegral_s_twoS_twoS_s (s := 10) (by decide)⟩⟩
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 6) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 7) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 8) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 9) (by decide)]
    norm_num; simp only [map_ofNat]
  · rw [charpoly_seidelMatrix_s_twoS_twoS_s (s := 10) (by decide)]
    norm_num; simp only [map_ofNat]

private lemma concrete_one_a_a_b_entry {a b k : ℕ} {z₁ z₂ z₃ : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 * a + b - 2 = k)
    (hr₁ : (z₁ : ℝ) = 2 * (a : ℝ) - 1)
    (hsum : (z₂ : ℝ) + (z₃ : ℝ) = (b : ℝ) - 1)
    (hprod : (z₂ : ℝ) * (z₃ : ℝ) = -((b : ℝ) + 2 * (a : ℝ) * ((b : ℝ) + 1))) :
    ((chainGraph ![1, a] ![a, b]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ k * (Polynomial.X - Polynomial.C (z₁ : ℝ)) *
        (Polynomial.X - Polynomial.C (z₂ : ℝ)) * (Polynomial.X - Polynomial.C (z₃ : ℝ)) ∧
      IsSeidelIntegral (chainGraph ![1, a] ![a, b]) := by
  have hcp := charpoly_one_a_a_b_factored ha hb hk hr₁ hsum hprod
  exact ⟨hcp, isSeidelIntegral_of_charpoly_four hcp ⟨z₁, rfl⟩ ⟨z₂, rfl⟩ ⟨z₃, rfl⟩⟩

/-- Exact Seidel characteristic polynomials and Seidel integrality for the five chain graphs
`0 1^3 0^3 1^2`, `0 1^3 0^3 1^{24}`, `0 1^4 0^4 1^{48}`, `0 1^6 0^6 1`, and `0 1^5 0^5 1^{80}`. -/
theorem charpoly_and_isSeidelIntegral_rhs_first_five :
    (((chainGraph ![1, 3] ![3, 2]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 6 * (Polynomial.X + 4) * (Polynomial.X - 5) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![1, 3] ![3, 2])) ∧
    (((chainGraph ![1, 3] ![3, 24]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 28 * (Polynomial.X + 6) * (Polynomial.X - 5) *
          (Polynomial.X - 29) ∧
      IsSeidelIntegral (chainGraph ![1, 3] ![3, 24])) ∧
    (((chainGraph ![1, 4] ![4, 48]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 54 * (Polynomial.X + 8) * (Polynomial.X - 7) *
          (Polynomial.X - 55) ∧
      IsSeidelIntegral (chainGraph ![1, 4] ![4, 48])) ∧
    (((chainGraph ![1, 6] ![6, 1]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 11 * (Polynomial.X + 5) * (Polynomial.X - 5) *
          (Polynomial.X - 11) ∧
      IsSeidelIntegral (chainGraph ![1, 6] ![6, 1])) ∧
    (((chainGraph ![1, 5] ![5, 80]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 88 * (Polynomial.X + 10) * (Polynomial.X - 9) *
          (Polynomial.X - 89) ∧
      IsSeidelIntegral (chainGraph ![1, 5] ![5, 80])) := by
  have h1 := concrete_one_a_a_b_entry (a := 3) (b := 2) (k := 6) (z₁ := 5) (z₂ := -4) (z₃ := 5)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h2 := concrete_one_a_a_b_entry (a := 3) (b := 24) (k := 28) (z₁ := 5) (z₂ := -6) (z₃ := 29)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h3 := concrete_one_a_a_b_entry (a := 4) (b := 48) (k := 54) (z₁ := 7) (z₂ := -8) (z₃ := 55)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h4 := concrete_one_a_a_b_entry (a := 6) (b := 1) (k := 11) (z₁ := 11) (z₂ := -5) (z₃ := 5)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h5 := concrete_one_a_a_b_entry (a := 5) (b := 80) (k := 88) (z₁ := 9) (z₂ := -10) (z₃ := 89)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, h1.2⟩, ⟨?_, h2.2⟩, ⟨?_, h3.2⟩, ⟨?_, h4.2⟩, ⟨?_, h5.2⟩⟩
  · rw [h1.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h2.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h3.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h4.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h5.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring

/-- Exact Seidel characteristic polynomials and Seidel integrality for the five chain graphs
`0 1^4 0^4 1^3`, `0 1^{12} 0^{12} 1`, `0 1^4 0^4 1^{17}`, `0 1^5 0^5 1^4`, and
`0 1^6 0^6 1^{26}`. -/
theorem charpoly_and_isSeidelIntegral_rhs_second_five :
    (((chainGraph ![1, 4] ![4, 3]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 9 * (Polynomial.X + 5) * (Polynomial.X - 7) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![1, 4] ![4, 3])) ∧
    (((chainGraph ![1, 12] ![12, 1]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 23 * (Polynomial.X + 7) * (Polynomial.X - 7) *
          (Polynomial.X - 23) ∧
      IsSeidelIntegral (chainGraph ![1, 12] ![12, 1])) ∧
    (((chainGraph ![1, 4] ![4, 17]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 23 * (Polynomial.X + 7) * (Polynomial.X - 7) *
          (Polynomial.X - 23) ∧
      IsSeidelIntegral (chainGraph ![1, 4] ![4, 17])) ∧
    (((chainGraph ![1, 5] ![5, 4]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 12 * (Polynomial.X + 6) * (Polynomial.X - 9) ^ 2 ∧
      IsSeidelIntegral (chainGraph ![1, 5] ![5, 4])) ∧
    (((chainGraph ![1, 6] ![6, 26]).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) ^ 36 * (Polynomial.X + 10) * (Polynomial.X - 11) *
          (Polynomial.X - 35) ∧
      IsSeidelIntegral (chainGraph ![1, 6] ![6, 26])) := by
  have h1 := concrete_one_a_a_b_entry (a := 4) (b := 3) (k := 9) (z₁ := 7) (z₂ := -5) (z₃ := 7)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h2 := concrete_one_a_a_b_entry (a := 12) (b := 1) (k := 23) (z₁ := 23) (z₂ := -7) (z₃ := 7)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h3 := concrete_one_a_a_b_entry (a := 4) (b := 17) (k := 23) (z₁ := 7) (z₂ := -7) (z₃ := 23)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h4 := concrete_one_a_a_b_entry (a := 5) (b := 4) (k := 12) (z₁ := 9) (z₂ := -6) (z₃ := 9)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  have h5 := concrete_one_a_a_b_entry (a := 6) (b := 26) (k := 36) (z₁ := 11) (z₂ := -10) (z₃ := 35)
    (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, h1.2⟩, ⟨?_, h2.2⟩, ⟨?_, h3.2⟩, ⟨?_, h4.2⟩, ⟨?_, h5.2⟩⟩
  · rw [h1.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h2.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h3.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h4.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring
  · rw [h5.1]; simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]; ring

end ConcreteIntegralSpectra

/-! ### 4. Regular and Biregular Seidel Switchings on `0 1^r 0^r 1^{r - 1}` and `0 1^5 0^5 1^4` -/

section SwitchingRegularityAndCounterexamples

/-- Switching subset of `0 1^r 0^r 1^{r - 1}` selecting the first two blocks `V_{s_0} ∪ V_{t_0}`
(`1 + r` vertices). -/
def firstTwoBlocksSwitchFinset (r : ℕ) :
    Finset (SimpleGraph.DoubleNestedVert ![1, r] ![r, r - 1]) :=
  Finset.univ.filter fun x ↦
    (match x with
      | .inl ⟨i, _⟩ => decide (i = 0)
      | .inr ⟨j, _⟩ => decide (j = 0)) = true

@[simp]
theorem mem_firstTwoBlocksSwitchFinset {r : ℕ}
    {x : SimpleGraph.DoubleNestedVert ![1, r] ![r, r - 1]} :
    x ∈ firstTwoBlocksSwitchFinset r ↔
      match x with
      | .inl ⟨i, _⟩ => i = 0
      | .inr ⟨j, _⟩ => j = 0 := by
  rcases x with ⟨i, a⟩ | ⟨j, b⟩ <;>
    simp only [firstTwoBlocksSwitchFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]

private lemma firstTwoBlocksSwitchFinset_eq_blockThreshold (r : ℕ) :
    firstTwoBlocksSwitchFinset r =
      blockThresholdFinset (s₀ := 1) (s₁ := r) (t₀ := r) (t₁ := r - 1) 1 0 r 0 := by
  ext x
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a
    · have ha : a.val < 1 := a.isLt
      simp [Fin.isValue]; omega
    · simp [Fin.isValue]
  · revert b
    fin_cases j <;> intro b
    · have hb : b.val < r := b.isLt
      simp [Fin.isValue, hb]
    · simp [Fin.isValue]

/-- `firstTwoBlocksSwitchFinset r` contains `r + 1` vertices. -/
theorem card_firstTwoBlocksSwitchFinset (r : ℕ) :
    (firstTwoBlocksSwitchFinset r).card = r + 1 := by
  rw [firstTwoBlocksSwitchFinset_eq_blockThreshold,
    card_blockThresholdFinset (Nat.le_refl 1) (Nat.zero_le r) (Nat.le_refl r)
      (Nat.zero_le (r - 1))]
  omega

/-- For every `2 ≤ r`, switching `0 1^r 0^r 1^{r - 1}` on `firstTwoBlocksSwitchFinset r` produces
a `(2r)`-regular graph. -/
theorem isRegularOfDegree_two_mul_switch_one_r_r_pred {r : ℕ} (hr : 2 ≤ r) :
    ((chainGraph ![1, r] ![r, r - 1]).seidelSwitch
      (firstTwoBlocksSwitchFinset r : Set _)).IsRegularOfDegree (2 * r) := by
  intro x
  rw [degree_seidelSwitch_congr _ (firstTwoBlocksSwitchFinset_eq_blockThreshold r),
    degree_seidelSwitch_blockThreshold (Nat.le_refl 1) (Nat.zero_le r) (Nat.le_refl r)
      (Nat.zero_le (r - 1))]
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a
    · have ha : a.val < 1 := a.isLt
      simp [Fin.isValue, ha]; omega
    · simp [Fin.isValue]; omega
  · revert b
    fin_cases j <;> intro b
    · have hb : b.val < r := b.isLt
      simp [Fin.isValue, hb]; omega
    · simp [Fin.isValue]; omega

/-- For every `2 ≤ r`, `0 1^r 0^r 1^{r - 1}` contains a regular graph in its Seidel switching
class. -/
theorem hasRegularInSwitchingClass_one_r_r_pred {r : ℕ} (hr : 2 ≤ r) :
    HasRegularInSwitchingClass (chainGraph ![1, r] ![r, r - 1]) := by
  rw [hasRegularInSwitchingClass_iff]
  exact ⟨firstTwoBlocksSwitchFinset r, 2 * r,
    isRegularOfDegree_congr_inst _ _ (isRegularOfDegree_two_mul_switch_one_r_r_pred hr)⟩

/-- Converse witness for the `(3s)`-regular `3`-eigenvalue classification: the `9`-vertex chain
graph `0 1^3 0^3 1^2` is Seidel integral, has exactly `3` distinct Seidel eigenvalues, contains a
`6`-regular (`3 * 2`) graph in its switching class, and is not isomorphic to
`0^s 1^{2s} 0^{2s} 1^s` for any `s : ℕ`. -/
theorem counterexample_remark_th2_classify :
    IsSeidelIntegral (chainGraph ![1, 3] ![3, 2]) ∧
      distinctSeidelEigenvalues (chainGraph ![1, 3] ![3, 2]) = 3 ∧
      (∃ U : Finset (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 2]),
        ((chainGraph ![1, 3] ![3, 2]).seidelSwitch (U : Set _)).IsRegularOfDegree (3 * 2)) ∧
      ∀ s : ℕ, IsEmpty (chainGraph ![1, 3] ![3, 2] ≃g chainGraph ![s, 2 * s] ![2 * s, s]) := by
  have h1 := charpoly_and_isSeidelIntegral_rhs_first_five.1
  refine ⟨h1.2, ?_, ⟨firstTwoBlocksSwitchFinset 3, ?_⟩, fun s ↦ ⟨fun e ↦ ?_⟩⟩
  · refine distinctSeidelEigenvalues_eq_three_of_charpoly_sq (k := 6) (a := -4) (b := 5)
      (by decide) ?_ (by norm_num) (by norm_num) (by norm_num)
    rw [h1.1]; simp only [map_neg, map_ofNat]; ring
  · simpa using isRegularOfDegree_two_mul_switch_one_r_r_pred (r := 3) (by decide)
  · have hcard := Fintype.card_congr e.toEquiv
    have hL : Fintype.card (SimpleGraph.DoubleNestedVert ![1, 3] ![3, 2]) = 9 :=
      card_one_m_m (n := 9) (m := 3) (by decide)
    have hR : Fintype.card (SimpleGraph.DoubleNestedVert ![s, 2 * s] ![2 * s, s]) = 6 * s := by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, Fin.sum_univ_two,
        Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
    omega

/-- The chain graph `0 1^5 0^5 1^4` has `15` vertices. -/
theorem card_cor4 :
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 5] ![5, 4]) = 15 := by
  exact card_one_m_m (n := 15) (m := 5) (by decide)

/-- Seidel characteristic polynomial of the `15`-vertex chain graph `0 1^5 0^5 1^4`:
`(X + 1)^{12} (X + 6) (X - 9)^2`. -/
theorem charpoly_cor4 :
    ((chainGraph ![1, 5] ![5, 4]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 12 * (Polynomial.X + 6) * (Polynomial.X - 9) ^ 2 := by
  exact charpoly_and_isSeidelIntegral_rhs_second_five.2.2.2.1.1

/-- The chain graph `0 1^5 0^5 1^4` is Seidel integral. -/
theorem isSeidelIntegral_cor4 : IsSeidelIntegral (chainGraph ![1, 5] ![5, 4]) := by
  exact charpoly_and_isSeidelIntegral_rhs_second_five.2.2.2.1.2

/-- The chain graph `0 1^5 0^5 1^4` has `3` distinct Seidel eigenvalues (`-1`, `-6`, and `9`). -/
theorem distinctSeidelEigenvalues_cor4 :
    distinctSeidelEigenvalues (chainGraph ![1, 5] ![5, 4]) = 3 := by
  refine distinctSeidelEigenvalues_eq_three_of_charpoly_sq (k := 12) (a := -6) (b := 9)
      (by decide) ?_ (by norm_num) (by norm_num) (by norm_num)
  rw [charpoly_cor4]; simp only [map_neg, map_ofNat]; ring

/-- Seven-vertex switching subset of `0 1^5 0^5 1^4` selecting `2` vertices from `1^5`
(`j = 0, b < 2`), `3` vertices from `0^5` (`i = 1, a < 3`), and `2` vertices from `1^4`
(`j = 1, b < 2`). -/
def biregularSevenSwitchFinset :
    Finset (SimpleGraph.DoubleNestedVert ![1, 5] ![5, 4]) :=
  Finset.univ.filter fun x ↦
    (match x with
      | .inl ⟨i, a⟩ => decide (i = 1 ∧ a.val < 3)
      | .inr ⟨j, b⟩ => decide ((j = 0 ∧ b.val < 2) ∨ (j = 1 ∧ b.val < 2))) = true

@[simp]
theorem mem_biregularSevenSwitchFinset
    {x : SimpleGraph.DoubleNestedVert ![1, 5] ![5, 4]} :
    x ∈ biregularSevenSwitchFinset ↔
      match x with
      | .inl ⟨i, a⟩ => i = 1 ∧ a.val < 3
      | .inr ⟨j, b⟩ => (j = 0 ∧ b.val < 2) ∨ (j = 1 ∧ b.val < 2) := by
  rcases x with ⟨i, a⟩ | ⟨j, b⟩ <;>
    simp only [biregularSevenSwitchFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]

private lemma biregularSevenSwitchFinset_eq_blockThreshold :
    biregularSevenSwitchFinset =
      blockThresholdFinset (s₀ := 1) (s₁ := 5) (t₀ := 5) (t₁ := 4) 0 3 2 2 := by
  ext x
  rcases x with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a <;> simp [Fin.isValue]
  · revert b
    fin_cases j <;> intro b <;> simp [Fin.isValue]

/-- `biregularSevenSwitchFinset` has cardinality `7`. -/
theorem card_biregularSevenSwitchFinset : biregularSevenSwitchFinset.card = 7 := by
  rw [biregularSevenSwitchFinset_eq_blockThreshold,
    card_blockThresholdFinset (by decide) (by decide) (by decide) (by decide)]

/-- Switching `0 1^5 0^5 1^4` on `biregularSevenSwitchFinset` produces a `{7, 8}`-biregular graph:
every vertex has degree `7` or `8`. -/
theorem degree_seidelSwitch_biregularSevenSwitchFinset
    (v : SimpleGraph.DoubleNestedVert ![1, 5] ![5, 4]) :
    ((chainGraph ![1, 5] ![5, 4]).seidelSwitch
        (biregularSevenSwitchFinset : Set _)).degree v = 7 ∨
      ((chainGraph ![1, 5] ![5, 4]).seidelSwitch
        (biregularSevenSwitchFinset : Set _)).degree v = 8 := by
  rw [degree_seidelSwitch_congr _ biregularSevenSwitchFinset_eq_blockThreshold,
    degree_seidelSwitch_blockThreshold (by decide) (by decide) (by decide) (by decide)]
  rcases v with ⟨i, a⟩ | ⟨j, b⟩
  · revert a
    fin_cases i <;> intro a
    · simp [Fin.isValue]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; split_ifs <;> omega
  · revert b
    fin_cases j <;> intro b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; split_ifs <;> omega
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; split_ifs <;> omega

/-- Both degrees `7` and `8` are attained when switching `0 1^5 0^5 1^4` on
`biregularSevenSwitchFinset`. -/
theorem exists_degree_seven_and_eight_cor4 :
    (∃ v, ((chainGraph ![1, 5] ![5, 4]).seidelSwitch
        (biregularSevenSwitchFinset : Set _)).degree v = 7) ∧
      (∃ w, ((chainGraph ![1, 5] ![5, 4]).seidelSwitch
        (biregularSevenSwitchFinset : Set _)).degree w = 8) := by
  refine ⟨⟨.inr ⟨0, ⟨0, by decide⟩⟩, ?_⟩, ⟨.inl ⟨0, ⟨0, by decide⟩⟩, ?_⟩⟩ <;>
    rw [degree_seidelSwitch_congr _ biregularSevenSwitchFinset_eq_blockThreshold,
      degree_seidelSwitch_blockThreshold (by decide) (by decide) (by decide) (by decide)] <;>
    simp [Fin.isValue]

/-- Switching `0 1^5 0^5 1^4` on the `6`-vertex subset `firstTwoBlocksSwitchFinset 5` produces a
`10`-regular graph. -/
theorem isRegularOfDegree_ten_switch_cor4 :
    ((chainGraph ![1, 5] ![5, 4]).seidelSwitch
      (firstTwoBlocksSwitchFinset 5 : Set _)).IsRegularOfDegree 10 := by
  simpa using isRegularOfDegree_two_mul_switch_one_r_r_pred (r := 5) (by decide)

/-- The `15`-vertex chain graph `0 1^5 0^5 1^4` contains a regular graph (`10`-regular) in its
Seidel switching class, refuting `¬ HasRegularInSwitchingClass (chainGraph ![1, 5] ![5, 4])`. -/
theorem counterexample_cor4_hasRegularInSwitchingClass :
    HasRegularInSwitchingClass (chainGraph ![1, 5] ![5, 4]) := by
  rw [hasRegularInSwitchingClass_iff]
  exact ⟨firstTwoBlocksSwitchFinset 5, 10,
    isRegularOfDegree_congr_inst _ _ isRegularOfDegree_ten_switch_cor4⟩

/-- Joint standing-hypothesis witness and literal refutation of the negative claim on
`0 1^5 0^5 1^4`: `chainGraph ![1, 5] ![5, 4]` is a connected finite chain graph on `15`
vertices that is Seidel integral with exactly `3` distinct Seidel eigenvalues and nonetheless
contains a regular (`10`-regular) graph in its Seidel switching class. -/
theorem cor4_standing_hypotheses_and_refutation :
    (chainGraph ![1, 5] ![5, 4]).IsChainGraph ∧
    (chainGraph ![1, 5] ![5, 4]).Connected ∧
    Fintype.card (SimpleGraph.DoubleNestedVert ![1, 5] ![5, 4]) = 15 ∧
    IsSeidelIntegral (chainGraph ![1, 5] ![5, 4]) ∧
    distinctSeidelEigenvalues (chainGraph ![1, 5] ![5, 4]) = 3 ∧
    HasRegularInSwitchingClass (chainGraph ![1, 5] ![5, 4]) := by
  refine ⟨isChainGraph_chainGraph _ _,
    connected_chainGraph _ _ (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide),
    card_cor4, isSeidelIntegral_cor4, distinctSeidelEigenvalues_cor4,
    counterexample_cor4_hasRegularInSwitchingClass⟩

/-- Literal refutation of the negative switching-class claim for `0 1^5 0^5 1^4`: it is false
that the switching class of `chainGraph ![1, 5] ![5, 4]` contains no regular graph. -/
theorem disproof_cor4_no_regular_switching :
    ¬ (¬ HasRegularInSwitchingClass (chainGraph ![1, 5] ![5, 4])) :=
  not_not.mpr counterexample_cor4_hasRegularInSwitchingClass

end SwitchingRegularityAndCounterexamples

end Papers.arxiv_2308_00340
