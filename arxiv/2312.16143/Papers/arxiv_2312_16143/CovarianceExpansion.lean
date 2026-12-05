module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.WithoutReplacement
public import Papers.arxiv_2312_16143.ChainExpectation

import Mathlib.Data.Nat.Choose.Basic

/-!
# Centered Covariance Expansion Under Without-Replacement Sampling (`cor:chain_cond_exp_var`)

This module formalizes the centered-deviation `Finpartition` expansion and quantitative
covariance approximation from Pierfrancesco Beneventano, *"On the Trajectories of SGD Without
Replacement"* (`arXiv:2312.16143v1`, Corollary `cor:chain_cond_exp_var`):

- `empCov`: empirical scalar covariance,
- `wrTupleExpectation_centered_finpartition`: exact cancellation of all partitions with singleton
  blocks after centering around empirical averages,
- `wrTupleExpectation_prod_approx_cov`, `wrTupleExpectation_prod_approx_cov_of_two_mul_le`:
  quantitative `O(1 / (n - k)^2)` and `O(1 / n^2)` covariance approximation bounds,
- `cor_chain_cond_exp_var_proof_counterexample`: counterexample to the combinatorial
  matching-count identity in the paper's proof.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2312_16143

/-! ### Centered Covariance Expansion -/

section CovarianceExpansion

variable {Z : Type*}

/-- Empirical scalar covariance `E_{z ∈ D}[(f(z) - E[f])(g(z) - E[g])]`. -/
def empCov (D : Finset Z) (f g : Z → ℝ) : ℝ :=
  empAvg D fun z => (f z - empAvg D f) * (g z - empAvg D g)

/-- Defining formula for `empCov`. -/
theorem empCov_def (D : Finset Z) (f g : Z → ℝ) :
    empCov D f g = empAvg D fun z => (f z - empAvg D f) * (g z - empAvg D g) := rfl

/-- Exact centered-deviation `Finpartition` identity: expanding each factor as
`f i x = empAvg D (f i) + (f i x - empAvg D (f i))` eliminates every partition containing a
singleton block, leaving only partitions of `A ⊆ Finset.univ` with parts of size at least `2`. -/
theorem wrTupleExpectation_centered_finpartition [DecidableEq Z]
    {D : Finset Z} {k : ℕ} (hk : k ≤ D.card) (f : Fin k → Z → ℝ) :
    wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) =
      ∑ A : Finset (Fin k),
        (∏ i ∈ Finset.univ \ A, empAvg D (f i)) *
          ((∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) *
            ∑ P ∈ (Finset.univ : Finset (Finpartition A)).filter
                (fun P => ∀ B ∈ P.parts, 2 ≤ B.card),
              ∏ B ∈ P.parts,
                (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
                  empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i)))) := by
  classical
  let μ : Fin k → ℝ := fun i => empAvg D (f i)
  let g : Fin k → Z → ℝ := fun i x => f i x - μ i
  have hexp : ∀ z : Fin k → Z, (∏ i : Fin k, f i (z i)) =
      ∑ A : Finset (Fin k), (∏ i ∈ Finset.univ \ A, μ i) * (∏ i ∈ A, g i (z i)) := fun z => by
    simp_rw [fun i => show f i (z i) = g i (z i) + μ i from (sub_add_cancel _ _).symm]
    rw [Finset.prod_add]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum : wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) =
      ∑ A : Finset (Fin k),
        (∏ i ∈ Finset.univ \ A, μ i) * wrTupleExpectation D k (fun z => ∏ i ∈ A, g i (z i)) := by
    simp_rw [hexp, wrTupleExpectation_def, empAvg_def, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]; ring
  rw [hsum]; refine Finset.sum_congr rfl fun A _ => ?_
  congr 1; rw [wrTupleExpectation_prod_subset hk A g]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun P : Finpartition A => ∀ B ∈ P.parts, 2 ≤ B.card)]
  have hzero : ∑ P ∈ (Finset.univ : Finset (Finpartition A)).filter
      (fun P => ¬ ∀ B ∈ P.parts, 2 ≤ B.card),
        ∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
          empAvg D (fun x => ∏ i ∈ B, g i x) = 0 := by
    refine Finset.sum_eq_zero fun P hP => ?_
    rw [Finset.mem_filter] at hP; push Not at hP; obtain ⟨B₀, hB₀, hlt⟩ := hP.2
    have h1 : 1 ≤ B₀.card := (P.nonempty_of_mem_parts hB₀).card_pos
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (by omega : B₀.card = 1)
    have hD_ne : D.Nonempty := Finset.card_pos.mp <| lt_of_lt_of_le
      (Finset.card_pos.mpr ⟨i₀, P.le hB₀ (Finset.mem_singleton_self i₀)⟩)
      ((by simpa using Finset.card_le_univ A : A.card ≤ k).trans hk)
    have h0 : empAvg D (g i₀) = 0 := empAvg_sub_empAvg D hD_ne (f i₀)
    exact Finset.prod_eq_zero hB₀ (by simp [h0])
  rw [hzero, add_zero]

private theorem abs_empAvg_le {D : Finset Z} {g : Z → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x ∈ D, |g x| ≤ M) : |empAvg D g| ≤ M := by
  by_cases hD : D.Nonempty
  · have hpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
    rw [empAvg_def, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs g D).trans
      (Finset.sum_le_sum hg)) (by positivity)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
  · rw [Finset.not_nonempty_iff_eq_empty] at hD; subst hD; simpa [empAvg_empty] using hM

/-- Uniform upper bound on the without-replacement falling-factorial ratio times `n⁻¹ ^ (m - p)`
for partitions with blocks of size at least 2. -/
theorem centered_coeff_le {n k m p : ℕ} (hk : k < n) (hmk : m ≤ k) (hpm : p ≤ m)
    (hmp : 2 ≤ m - p) :
    (n : ℝ)⁻¹ ^ (m - p) * (∏ i ∈ Finset.range m, (n : ℝ) / ((n : ℝ) - i)) ≤
      ((n : ℝ) / ((n : ℝ) - k)) ^ k * ((n : ℝ) - k)⁻¹ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) - k := by
    have : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hsplit : ∏ i ∈ Finset.range m, (n : ℝ) / ((n : ℝ) - i) =
      (∏ i ∈ Finset.range p, (n : ℝ) / ((n : ℝ) - i)) *
        ∏ i ∈ Finset.range (m - p), (n : ℝ) / ((n : ℝ) - (p + i : ℕ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hpm, Finset.prod_range_add]
  have hcancel : (n : ℝ)⁻¹ ^ (m - p) *
        ∏ i ∈ Finset.range (m - p), (n : ℝ) / ((n : ℝ) - (p + i : ℕ)) =
      ∏ i ∈ Finset.range (m - p), ((n : ℝ) - (p + i : ℕ))⁻¹ := by
    conv_lhs => arg 1; rw [← Finset.card_range (m - p), ← Finset.prod_const (b := (n : ℝ)⁻¹)]
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hpk : p ≤ k := hpm.trans hmk
  have hpi : ∀ i ∈ Finset.range (m - p), ((p + i : ℕ) : ℝ) ≤ k := fun i hi => by
    have := Finset.mem_range.mp hi; exact_mod_cast (by omega : p + i ≤ k)
  have hip : ∀ i ∈ Finset.range p, (i : ℝ) ≤ k := fun i hi => by
    exact_mod_cast ((Finset.mem_range.mp hi).trans_le hpk).le
  have h1_le : ∏ i ∈ Finset.range p, (n : ℝ) / ((n : ℝ) - i) ≤
      ((n : ℝ) / ((n : ℝ) - k)) ^ k := by
    refine (Finset.prod_le_prod₀ (fun i hi => div_nonneg hn_pos.le (by linarith [hip i hi]))
      fun i hi => div_le_div_of_nonneg_left hn_pos.le hnk_pos (by linarith [hip i hi])).trans ?_
    rw [Finset.prod_const, Finset.card_range]
    exact pow_le_pow_right₀ ((one_le_div hnk_pos).mpr (by linarith)) hpk
  have h2_le : ∏ i ∈ Finset.range (m - p), ((n : ℝ) - (p + i : ℕ))⁻¹ ≤ ((n : ℝ) - k)⁻¹ ^ 2 := by
    refine (Finset.prod_le_prod₀ (fun i hi => inv_nonneg.mpr (by linarith [hpi i hi]))
      fun i hi => inv_anti₀ hnk_pos (by linarith [hpi i hi])).trans ?_
    rw [Finset.prod_const, Finset.card_range]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hnk_ge1) hmp
  rw [hsplit, mul_left_comm, hcancel]
  exact mul_le_mul h1_le h2_le
    (Finset.prod_nonneg fun i hi => inv_nonneg.mpr (by linarith [hpi i hi])) (by positivity)

/-- Quantitative `O(1 / (n - k)^2)` covariance approximation: when `k < D.card` and
`‖f i x‖ ≤ M` on `D`, `wrTupleExpectation D k (fun z => ∏ i, f i (z i))` agrees with the
mean-plus-pair-covariance formula up to `((n / (n - k)) ^ k) * (k! * (3 * M)^k) / (n - k)^2`. -/
theorem wrTupleExpectation_prod_approx_cov [DecidableEq Z]
    {D : Finset Z} {k : ℕ} (hk : k < D.card) (f : Fin k → Z → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i : Fin k, ∀ x ∈ D, ‖f i x‖ ≤ M) :
    ‖wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) -
      ((∏ i : Fin k, empAvg D (f i)) -
        ((D.card : ℝ) - 1)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          empCov D (f i) (f j) *
            ∏ m ∈ (Finset.univ \ ({i, j} : Finset (Fin k))), empAvg D (f m))‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        ((k.factorial : ℝ) * (3 * M) ^ k) / ((D.card : ℝ) - k) ^ 2 := by
  classical
  have hD_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  have hD_ne : (D.card : ℝ) ≠ 0 := hD_pos.ne'
  have hnk_pos : (0 : ℝ) < (D.card : ℝ) - k := by
    have : (k + 1 : ℝ) ≤ D.card := by exact_mod_cast hk
    linarith
  let term : Finset (Fin k) → ℝ := fun A =>
    (∏ i ∈ Finset.univ \ A, empAvg D (f i)) *
      ((∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) *
        ∑ P ∈ (Finset.univ : Finset (Finpartition A)).filter
            (fun P => ∀ B ∈ P.parts, 2 ≤ B.card),
          ∏ B ∈ P.parts,
            (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
              empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i))))
  have h0 : term ∅ = ∏ i : Fin k, empAvg D (f i) := by
    have hf0 : (Finset.univ : Finset (Finpartition (∅ : Finset (Fin k)))).filter
        (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = {Finpartition.empty _} := by
      ext P; simp [finpartition_empty_eq P]
    simp [term, hf0]
  have h1 : ∀ A : Finset (Fin k), A.card = 1 → term A = 0 := fun A hA => by
    have hf1 : (Finset.univ : Finset (Finpartition A)).filter
        (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun P _ hP => by
        obtain ⟨B, hB⟩ := P.parts_nonempty (Finset.card_pos.mp (by omega : 0 < A.card)).ne_empty
        have := hP B hB; have := Finset.card_le_card (P.le hB); omega
    simp [term, hf1]
  have h2_term : ∀ A : Finset (Fin k), A.card = 2 →
      term A = -((D.card : ℝ) - 1)⁻¹ *
        (empAvg D (fun x => ∏ i ∈ A, (f i x - empAvg D (f i))) *
          ∏ m ∈ Finset.univ \ A, empAvg D (f m)) := fun A hA => by
    have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
    have hne : A ≠ ∅ := (Finset.card_pos.mp (by omega : 0 < A.card)).ne_empty
    let P₀ : Finpartition A := Finpartition.indiscrete hne
    have hf2 : (Finset.univ : Finset (Finpartition A)).filter
        (fun P => ∀ B ∈ P.parts, 2 ≤ B.card) = {P₀} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hP => ?_, fun h B hB => by
        rw [h] at hB; simp only [P₀, Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
        rw [hB, hA]⟩
      have hcard : 2 * P.parts.card ≤ 2 := by
        simpa [Finset.sum_const, mul_comm] using
          (Finset.sum_le_sum hP).trans_eq (P.sum_card_parts.trans hA)
      have hP1 : P.parts.card = 1 := by have := (P.parts_nonempty hne).card_pos; omega
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hP1
      have hBA : B = A := by have := P.sup_parts; rwa [hB, Finset.sup_singleton, id_eq] at this
      ext p; simp [P₀, hB, hBA]
    have hpref : ∏ i ∈ Finset.range 2, (D.card : ℝ) / ((D.card : ℝ) - i) =
        (D.card : ℝ) / ((D.card : ℝ) - 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]; simp [div_self hD_ne]
    have hc : (D.card : ℝ) / ((D.card : ℝ) - 1) * -((D.card : ℝ)⁻¹) = -((D.card : ℝ) - 1)⁻¹ := by
      have hDm1 : (D.card : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ D.card := by exact_mod_cast (by omega : 2 ≤ D.card)
        linarith
      field_simp
    dsimp only [term]; rw [hf2, Finset.sum_singleton, hA, hpref]
    simp only [P₀, Finpartition.indiscrete_parts, Finset.prod_singleton, hA]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
    calc _ = ((D.card : ℝ) / ((D.card : ℝ) - 1) * -((D.card : ℝ)⁻¹)) *
            (empAvg D (fun x => ∏ i ∈ A, (f i x - empAvg D (f i))) *
              ∏ m ∈ Finset.univ \ A, empAvg D (f m)) := by ring
      _ = _ := by rw [hc]
  have h2_sum :
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card = 2), term A =
        -((D.card : ℝ) - 1)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          empCov D (f i) (f j) *
            ∏ m ∈ (Finset.univ \ ({i, j} : Finset (Fin k))), empAvg D (f m) := by
    have hpair :
        ∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card = 2), term A =
          ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            term ({i, j} : Finset (Fin k)) := by
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin k))
        (fun i => Finset.univ.filter (fun j => i < j)) (fun p => term {p.1, p.2})]; symm
      refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin k)))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.ne⟩)
        (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq => by
          have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have hm : ∀ x, x = i₁ ∨ x = j₁ ↔ x = i₂ ∨ x = j₂ := fun x => by
            simpa using Finset.ext_iff.mp heq x
          rcases (hm i₁).mp (Or.inl rfl) with rfl | rfl
          · rcases (hm j₁).mp (Or.inr rfl) with rfl | rfl
            · exact (hij₁.ne rfl).elim
            · rfl
          · rcases (hm i₂).mpr (Or.inl rfl) with rfl | rfl
            · exact (hij₂.ne rfl).elim
            · exact (lt_asymm hij₁ hij₂).elim)
        (fun A hA => by
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hA).2
          rcases lt_or_gt_of_ne hxy with hlt | hlt
          · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
          · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, Finset.pair_comm y x⟩)
        (fun _ _ => rfl)
    have hcov : ∀ i : Fin k, ∀ j ∈ Finset.univ.filter (fun j => i < j),
        term ({i, j} : Finset (Fin k)) =
          -((D.card : ℝ) - 1)⁻¹ * (empCov D (f i) (f j) *
            ∏ m ∈ Finset.univ \ ({i, j} : Finset (Fin k)), empAvg D (f m)) := fun i j hj => by
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [h2_term ({i, j}) (Finset.card_pair hij.ne)]
      congr 2; rw [empCov_def]; congr 1; ext x; rw [Finset.prod_pair hij.ne]
    rw [hpair]; simp_rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hcov i)),
      ← Finset.mul_sum]
  have hdiff_eq :
      wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) -
        ((∏ i : Fin k, empAvg D (f i)) -
          ((D.card : ℝ) - 1)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            empCov D (f i) (f j) *
              ∏ m ∈ (Finset.univ \ ({i, j} : Finset (Fin k))), empAvg D (f m)) =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card), term A := by
    rw [wrTupleExpectation_centered_finpartition (le_of_lt hk) f]
    change (∑ A : Finset (Fin k), term A) - _ = _
    have hsplit3 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun A : Finset (Fin k) => 3 ≤ A.card) term).symm
    have hlt3 : (Finset.univ : Finset (Finset (Fin k))).filter (fun A => ¬ 3 ≤ A.card) =
        (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card = 2) ∪
          (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card ≤ 1) := by
      ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj2 : Disjoint ((Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card = 2))
        ((Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card ≤ 1)) :=
      Finset.disjoint_left.mpr fun A h2 h1' => by simp only [Finset.mem_filter] at h2 h1'; omega
    have hle1 : ∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card ≤ 1),
        term A = term ∅ := by
      let S1 : Finset (Finset (Fin k)) :=
        (Finset.univ : Finset (Finset (Fin k))).filter (fun A => A.card ≤ 1)
      have hmem0 : (∅ : Finset (Fin k)) ∈ S1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      have hrem : ∑ A ∈ S1.erase ∅, term A = 0 := Finset.sum_eq_zero fun A hA => by
        rw [Finset.mem_erase, Finset.mem_filter] at hA
        have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA.1)
        exact h1 A (by omega)
      change ∑ A ∈ S1, term A = term ∅
      rw [← Finset.add_sum_erase S1 term hmem0, hrem, add_zero]
    rw [hsplit3, hlt3, Finset.sum_union hdisj2, hle1, h0, h2_sum]; ring
  rw [hdiff_eq, Real.norm_eq_abs]
  have hμ : ∀ i : Fin k, |empAvg D (f i)| ≤ M := fun i =>
    abs_empAvg_le hM fun x hx => by simpa [Real.norm_eq_abs] using hf i x hx
  have hg : ∀ i : Fin k, ∀ x ∈ D, |f i x - empAvg D (f i)| ≤ 2 * M := fun i x hx =>
    (abs_sub _ _).trans
      ((add_le_add (by simpa [Real.norm_eq_abs] using hf i x hx) (hμ i)).trans_eq (by ring))
  have hterm_le : ∀ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card),
      |term A| ≤ ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
        ((k.factorial : ℝ) * (2 * M) ^ A.card * M ^ (k - A.card)) := fun A hA => by
    have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
    have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
    let filt := (Finset.univ : Finset (Finpartition A)).filter (fun P => ∀ B ∈ P.parts, 2 ≤ B.card)
    have hleft : |∏ i ∈ Finset.univ \ A, empAvg D (f i)| ≤ M ^ (k - A.card) := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hμ i).trans_eq
        (by rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_fin])
    have hpref_nn : 0 ≤ ∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i) :=
      Finset.prod_nonneg fun i hi => by
        have : (i : ℝ) < D.card := by
          have := Finset.mem_range.mp hi; exact_mod_cast (this.trans_le (hAk.trans hk.le))
        exact div_nonneg hD_pos.le (by linarith)
    have hP_le : ∀ P ∈ filt,
        |∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
            empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i)))| *
          (∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) ≤
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
          ((2 * M) ^ A.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := fun P hP => by
      have hP2 : ∀ B ∈ P.parts, 2 ≤ B.card := (Finset.mem_filter.mp hP).2
      have hp_2le : 2 * P.parts.card ≤ A.card := by
        simpa [Finset.sum_const, mul_comm] using (Finset.sum_le_sum hP2).trans_eq P.sum_card_parts
      have havg_B : ∀ B ∈ P.parts,
          |empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i)))| ≤ (2 * M) ^ B.card :=
        fun B _ => abs_empAvg_le (by positivity) fun x hx => by
          rw [Finset.abs_prod]
          exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hg i x hx).trans_eq
            (by simp)
      have hsum_sub : ∑ B ∈ P.parts, (B.card - 1) = A.card - P.parts.card := by
        have hsum1 := Finset.sum_add_distrib (s := P.parts) (f := fun B => B.card - 1)
          (g := fun _ => 1)
        have hadd : ∑ B ∈ P.parts, (B.card - 1 + 1) = A.card :=
          (Finset.sum_congr rfl fun B hB => Nat.sub_add_cancel (by have := hP2 B hB; omega)).trans
            P.sum_card_parts
        rw [hadd, Finset.sum_const, smul_eq_mul, mul_one] at hsum1; omega
      have hprod_B :
          (∏ B ∈ P.parts, |(-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
              empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i)))|) ≤
            (D.card : ℝ)⁻¹ ^ (A.card - P.parts.card) *
              (2 * M) ^ A.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ) := by
        refine (Finset.prod_le_prod₀
          (g := fun B =>
            (D.card : ℝ)⁻¹ ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) * (2 * M) ^ B.card)
          (fun _ _ => abs_nonneg _) fun B hB => ?_).trans_eq ?_
        · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Nat.abs_cast]
          gcongr; exact havg_B B hB
        · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum, hsum_sub, P.sum_card_parts]; ring
      have hcoeff := centered_coeff_le hk hAk (by omega : P.parts.card ≤ A.card) (by omega)
      rw [Finset.abs_prod]
      calc _ ≤ ((D.card : ℝ)⁻¹ ^ (A.card - P.parts.card) * (2 * M) ^ A.card *
                ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) *
              (∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) := by gcongr
        _ = ((D.card : ℝ)⁻¹ ^ (A.card - P.parts.card) *
              (∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i))) *
            ((2 * M) ^ A.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have hsum_fac :
        (∑ P ∈ filt, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) ≤ (k.factorial : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _).trans ?_
      have hcast : (∑ P : Finpartition A, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) =
          (A.card.factorial : ℝ) := by exact_mod_cast sum_finpartition_factorial A
      rw [hcast]; exact_mod_cast Nat.factorial_le hAk
    have hmid : |((∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) *
          ∑ P ∈ filt, ∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) *
            ((B.card - 1).factorial : ℝ) *
            empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i))))| ≤
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
          ((2 * M) ^ A.card * (k.factorial : ℝ)) := by
      rw [mul_comm, Finset.sum_mul]
      calc |∑ P ∈ filt, _|
          ≤ ∑ P ∈ filt, |∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) *
                ((B.card - 1).factorial : ℝ) *
                empAvg D (fun x => ∏ i ∈ B, (f i x - empAvg D (f i)))| *
              (∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun P _ => by rw [abs_mul, abs_of_nonneg hpref_nn])
        _ ≤ ∑ P ∈ filt, ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
              ((2 * M) ^ A.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) :=
            Finset.sum_le_sum hP_le
        _ = ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
              ((2 * M) ^ A.card * ∑ P ∈ filt, ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ _ := by gcongr
    change |(∏ i ∈ Finset.univ \ A, empAvg D (f i)) * _| ≤ _
    rw [abs_mul]
    exact (mul_le_mul hleft hmid (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbinom : (∑ A : Finset (Fin k), (2 * M) ^ A.card * M ^ (k - A.card)) = (3 * M) ^ k := by
    have h3 : (3 * M) ^ k = ∏ _i : Fin k, (2 * M + M) := by
      rw [Finset.prod_const, Finset.card_fin]; ring
    rw [h3, Finset.prod_add]; exact Finset.sum_congr rfl fun A _ => by
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_fin]
  calc |∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card), term A|
      ≤ ∑ A ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun A => 3 ≤ A.card), |term A| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : Finset (Fin k), ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
            ((k.factorial : ℝ) * (2 * M) ^ A.card * M ^ (k - A.card)) :=
        (Finset.sum_le_sum hterm_le).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    _ = ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k * ((D.card : ℝ) - k)⁻¹ ^ 2 *
          ((k.factorial : ℝ) * ∑ A : Finset (Fin k), (2 * M) ^ A.card * M ^ (k - A.card)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = _ := by rw [hbinom, div_eq_mul_inv, inv_pow]; ring

/-- Explicit `O(1 / D.card ^ 2)` corollary of `wrTupleExpectation_prod_approx_cov` when
`2 * k ≤ D.card` and `1 ≤ D.card`. -/
theorem wrTupleExpectation_prod_approx_cov_of_two_mul_le [DecidableEq Z]
    {D : Finset Z} {k : ℕ} (hD : 1 ≤ D.card) (hk : 2 * k ≤ D.card) (f : Fin k → Z → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i : Fin k, ∀ x ∈ D, ‖f i x‖ ≤ M) :
    ‖wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) -
      ((∏ i : Fin k, empAvg D (f i)) -
        ((D.card : ℝ) - 1)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          empCov D (f i) (f j) *
            ∏ m ∈ (Finset.univ \ ({i, j} : Finset (Fin k))), empAvg D (f m))‖ ≤
      (2 : ℝ) ^ (k + 2) * ((k.factorial : ℝ) * (3 * M) ^ k) / (D.card : ℝ) ^ 2 := by
  have hD_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD
  have h2k : (2 : ℝ) * k ≤ D.card := by exact_mod_cast hk
  have hnk_pos : (0 : ℝ) < (D.card : ℝ) - k := by linarith
  have hratio : (D.card : ℝ) / ((D.card : ℝ) - k) ≤ 2 := (div_le_iff₀ hnk_pos).mpr (by linarith)
  have hinv : ((D.card : ℝ) - k)⁻¹ ≤ 2 / (D.card : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hnk_pos hD_pos]; linarith
  refine (wrTupleExpectation_prod_approx_cov (by omega : k < D.card) f hM hf).trans ?_
  have h1 : ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hratio k
  have h2 : (((D.card : ℝ) - k) ^ 2)⁻¹ ≤ (2 / (D.card : ℝ)) ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
  rw [div_eq_mul_inv]
  calc _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * (3 * M) ^ k) * (2 / (D.card : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [pow_add, div_pow]; ring

/-- Counterexample to the combinatorial matching-count identity: for `k = 2` and `n = 4`,
`∏_{i=0}^k n / (n - i) = 8 / 3` (and `4 / 3` for `i < k`), whereas
`∑_{i=0}^{k/2} (∏_{j=0}^i choose (k - 2j) 2) * (-n⁻¹)^i = 1`. -/
theorem cor_chain_cond_exp_var_proof_counterexample :
    let k : ℕ := 2
    let n : ℝ := 4
    let lhsInclusive : ℝ := ∏ i ∈ Finset.range (k + 1), n / (n - i)
    let lhsExclusive : ℝ := ∏ i ∈ Finset.range k, n / (n - i)
    let rhs : ℝ :=
      ∑ i ∈ Finset.range (k / 2 + 1),
        ((∏ j ∈ Finset.range (i + 1), Nat.choose (k - 2 * j) 2 : ℕ) : ℝ) * (-n⁻¹) ^ i
    lhsInclusive = 8 / 3 ∧ lhsExclusive = 4 / 3 ∧ rhs = 1 ∧
      lhsInclusive ≠ rhs ∧ lhsExclusive ≠ rhs := by
  dsimp only
  have hl1 : (∏ i ∈ Finset.range (2 + 1), (4 : ℝ) / ((4 : ℝ) - i)) = 8 / 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have hl2 : (∏ i ∈ Finset.range 2, (4 : ℝ) / ((4 : ℝ) - i)) = 4 / 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have hr : (∑ i ∈ Finset.range (2 / 2 + 1),
      ((∏ j ∈ Finset.range (i + 1), Nat.choose (2 - 2 * j) 2 : ℕ) : ℝ) * (-(4 : ℝ)⁻¹) ^ i) = 1 := by
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
  refine ⟨hl1, hl2, hr, ?_, ?_⟩ <;> rw [hr] <;> [rw [hl1]; rw [hl2]] <;> norm_num

end CovarianceExpansion

end Papers.arxiv_2312_16143
