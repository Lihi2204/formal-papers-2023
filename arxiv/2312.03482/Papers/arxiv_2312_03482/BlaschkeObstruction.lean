/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.BlaschkeTailDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Infinite Blaschke Product Obstruction and Full Composition Operator Characterization

This module formalizes Section 5 (`\label{all symbols}`: Theorem 5.1 `\label{example without ED}`)
and Section 1 Theorem 1.2 of Pascal Lefèvre, Daniel Li, Hervé
Queffélec, and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all
composition operators are bounded* (`arXiv:2312.03482`):

- Recursive construction of an infinite Blaschke product $\varphi(z) = \prod_{k} T_{a_k}(z^{n_k})$
  whose composition operator $C_\varphi$ is unbounded on $H^2(\beta)$ whenever $\beta$ is slowly
  oscillating but not essentially decreasing, using circle Parseval identities and Cauchy
  coefficient bounds without boundary-value machinery.
- Complete characterization of weighted Hardy spaces $H^2(\beta)$ on which all composition
  operators are bounded: `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`, together with
  separating witnesses (`hardyWeight`, `dirichletWeight`, `dyadicOscillatingWeight`,
  `factorialStepWeight 1`).

## Main declarations

- `isEssentiallyDecreasing_of_forall_mapsToWeightedHardy_of_nonconstant`,
  `isEssentiallyDecreasing_of_forall_mapsToWeightedHardy`,
  `isEssentiallyDecreasing_of_forall_exists_compositionCLM`: Theorem 5.1, necessity of
  `Complex.IsEssentiallyDecreasing β` for boundedness
  of all composition operators on `WeightedHardySpace β`.
- `mapsToWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `mapsToWeightedHardy_of_pos_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `all_compositionCLM_tfae`,
  `forall_mapsToWeightedHardy_of_nonconstant_iff`,
  `forall_mapsToWeightedHardy_iff`,
  `forall_exists_compositionCLM_iff`,
  `exists_isDiscWeight_forall_mapsToWeightedHardy_iff`: Theorem 1.2, full equivalence between
  boundedness of all composition
  operators on $H^2(\beta)$ and `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`.
- `hardyWeight_all_compositionCLM_witness`,
  `not_forall_mapsToWeightedHardy_dirichletWeight`,
  `not_forall_mapsToWeightedHardy_dyadicOscillatingWeight`,
  `not_forall_mapsToWeightedHardy_factorialStepWeight_one`: positive and negative
  separating witnesses for Theorem 1.2.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{example without ED}`,
  `\label{three stars}` (Theorem 5.1, lines 1886–2175):
  `isEssentiallyDecreasing_of_forall_mapsToWeightedHardy_of_nonconstant`,
  `isEssentiallyDecreasing_of_forall_mapsToWeightedHardy`,
  `isEssentiallyDecreasing_of_forall_exists_compositionCLM`.
- `\label{full characterization}` (Theorem 1.2, lines 258–261 and 1896–1906):
  `mapsToWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `mapsToWeightedHardy_of_pos_of_isEssentiallyDecreasing_of_isSlowlyOscillating`,
  `all_compositionCLM_tfae`,
  `forall_mapsToWeightedHardy_of_nonconstant_iff`,
  `forall_mapsToWeightedHardy_iff`,
  `forall_exists_compositionCLM_iff`,
  `exists_isDiscWeight_forall_mapsToWeightedHardy_iff`.

## Formalization Notes

- In the proof of Theorem `\label{example without ED}` (line 1982 of `main.tex`), the inductive
  step writes $n_l \ge N_{l-1} m_l$; in fact, to prevent the $z^{n_k + N_{k-1} m_k}$ term of
  $g_1 \phi_k^{m_k}$ from colliding with the $O(z^{2 n_k})$ remainder of $\phi_k^{m_k}$ on line
  2152, one needs strict inequality $n_k + N_{k-1} m_k < 2 n_k$, i.e., $N_{k-1} m_k < n_k$.
  Choosing $n_k \ge (N_{k-1} + 1) m_k$ (with $m_k \ge 4$) ensures $n_k + N_{k-1} m_k < 2 n_k$
  cleanly.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

private structure PartialSeq (β : ℕ → ℝ) (k : ℕ) where
  m : ℕ → ℕ
  n : ℕ → ℕ
  N : ℕ → ℕ
  hm4 : ∀ j ≤ k, 4 ≤ m j
  hm_step : ∀ j < k, 4 * m j ≤ m (j + 1)
  hn4 : ∀ j ≤ k, 4 ≤ n j
  hn_step : ∀ j < k, 4 * n j ≤ n (j + 1)
  hN_pos : ∀ j ≤ k, 1 ≤ N j
  hn_N : ∀ j ≤ k, (N j + 1) * m j ≤ n j
  hβ_ratio : ∀ j ≤ k, (2 : ℝ) ^ (j + 1) * β (m j) ≤ β (n j)
  hN_tail : ∀ j < k, ∀ p : ℕ, 1 ≤ p →
    Summable (fun i : ℕ ↦ ‖taylorCoeffAtZero
      (fun z : ℂ ↦ (∏ l ∈ Finset.range (j + 1),
        blaschkeTerm (1 - (m l : ℝ)⁻¹) (n l) z) ^ p)
      (N (j + 1) * p + i)‖ ^ 2) ∧
    ∑' i : ℕ, ‖taylorCoeffAtZero
      (fun z : ℂ ↦ (∏ l ∈ Finset.range (j + 1),
        blaschkeTerm (1 - (m l : ℝ)⁻¹) (n l) z) ^ p)
      (N (j + 1) * p + i)‖ ^ 2 ≤ (2⁻¹ : ℝ) ^ 15

private noncomputable def buildPartialSeqZero {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (hnotED : ¬ IsEssentiallyDecreasing β) : PartialSeq β 0 :=
  let hex := exists_large_ratio_indices_of_not_isEssentiallyDecreasing hpos hSO hnotED 4 4 2
  { m := fun _ ↦ hex.choose
    n := fun _ ↦ hex.choose_spec.choose
    N := fun _ ↦ 1
    hm4 := fun _ _ ↦ hex.choose_spec.choose_spec.1
    hm_step := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
    hn4 := fun _ _ ↦ by
      have h1 := hex.choose_spec.choose_spec.1
      have h2 := hex.choose_spec.choose_spec.2.1
      omega
    hn_step := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
    hN_pos := fun _ _ ↦ le_rfl
    hn_N := fun _ _ ↦ by
      have h2 := hex.choose_spec.choose_spec.2.1
      omega
    hβ_ratio := fun j hj ↦ by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simpa using hex.choose_spec.choose_spec.2.2
    hN_tail := fun _ hj ↦ absurd hj (Nat.not_lt_zero _) }

private noncomputable def buildPartialSeqStep {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (hnotED : ¬ IsEssentiallyDecreasing β) (k : ℕ)
    (P : PartialSeq β k) : PartialSeq β (k + 1) :=
  let aP : ℕ → ℝ := fun l ↦ 1 - (P.m l : ℝ)⁻¹
  have haP : ∀ l < k + 1, 0 < aP l ∧ aP l < 1 := fun l hl ↦ by
    have hm4 : (4 : ℝ) ≤ (P.m l : ℝ) := by exact_mod_cast P.hm4 l (Nat.lt_succ_iff.mp hl)
    have hinv_pos : 0 < (P.m l : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : (P.m l : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact ⟨by dsimp [aP]; linarith, by dsimp [aP]; linarith⟩
  let u : ℂ → ℂ := fun z ↦ ∏ l ∈ Finset.range (k + 1), blaschkeTerm (aP l) (P.n l) z
  have hu_diff : DifferentiableOn ℂ u (blaschkeDenomSet aP P.n (k + 1)) :=
    differentiableOn_finset_prod_blaschkeTerm aP P.n (k + 1)
  let hexN := exists_tsum_tail_taylorCoeff_pow_sq_le
    (isOpen_blaschkeDenomSet aP P.n (k + 1)) (closedBall_subset_blaschkeDenomSet haP)
    hu_diff (by norm_num : (0 : ℝ) < (2⁻¹ : ℝ) ^ 15)
  let N_next : ℕ := hexN.choose
  let hexIdx := exists_large_ratio_indices_of_not_isEssentiallyDecreasing hpos hSO hnotED
    (4 * P.m k) (4 * P.n k + N_next + 1) ((2 : ℝ) ^ (k + 2))
  let m_next : ℕ := hexIdx.choose
  let n_next : ℕ := hexIdx.choose_spec.choose
  let m' : ℕ → ℕ := fun j ↦ if j ≤ k then P.m j else m_next
  let n' : ℕ → ℕ := fun j ↦ if j ≤ k then P.n j else n_next
  let N' : ℕ → ℕ := fun j ↦ if j ≤ k then P.N j else N_next
  have hm_next4 : 4 ≤ m_next := by
    have h1 := P.hm4 k le_rfl
    have h2 := hexIdx.choose_spec.choose_spec.1
    omega
  have hn_next_bd : (4 * P.n k + N_next + 1) * m_next ≤ n_next :=
    hexIdx.choose_spec.choose_spec.2.1
  { m := m'
    n := n'
    N := N'
    hm4 := fun j _ ↦ by
      dsimp [m']; split_ifs with hjk
      · exact P.hm4 j hjk
      · exact hm_next4
    hm_step := fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjk_eq
      · simp only [m', hlt.le, show j + 1 ≤ k by omega, ↓reduceIte]
        exact P.hm_step j hlt
      · subst j
        simp only [m', le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
        exact hexIdx.choose_spec.choose_spec.1
    hn4 := fun j _ ↦ by
      dsimp [n']; split_ifs with hjk
      · exact P.hn4 j hjk
      · have h1 := P.hn4 k le_rfl
        have h2 : 4 * P.n k * 1 ≤ (4 * P.n k + N_next + 1) * m_next :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    hn_step := fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjk_eq
      · simp only [n', hlt.le, show j + 1 ≤ k by omega, ↓reduceIte]
        exact P.hn_step j hlt
      · subst j
        simp only [n', le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
        have h2 : 4 * P.n k * 1 ≤ (4 * P.n k + N_next + 1) * m_next :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    hN_pos := fun j _ ↦ by
      dsimp [N']; split_ifs with hjk
      · exact P.hN_pos j hjk
      · exact hexN.choose_spec.1
    hn_N := fun j _ ↦ by
      dsimp [m', n', N']; split_ifs with hjk
      · exact P.hn_N j hjk
      · have h2 : (N_next + 1) * m_next ≤ (4 * P.n k + N_next + 1) * m_next :=
          Nat.mul_le_mul_right m_next (by omega)
        exact h2.trans hn_next_bd
    hβ_ratio := fun j hj ↦ by
      rcases lt_or_eq_of_le hj with hlt | hjk_eq
      · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
        simp only [m', n', hjk, ↓reduceIte]; exact P.hβ_ratio j hjk
      · subst j
        simp only [m', n', show ¬ k + 1 ≤ k by omega, ↓reduceIte]
        rw [show k + 1 + 1 = k + 2 by omega]
        exact hexIdx.choose_spec.choose_spec.2.2
    hN_tail := fun j hj p hp ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hjk_eq
      · have hj1_le : j + 1 ≤ k := hlt
        have hprod_eq : (fun z : ℂ ↦ (∏ l ∈ Finset.range (j + 1),
            blaschkeTerm (1 - (m' l : ℝ)⁻¹) (n' l) z) ^ p) =
            fun z : ℂ ↦ (∏ l ∈ Finset.range (j + 1),
              blaschkeTerm (1 - (P.m l : ℝ)⁻¹) (P.n l) z) ^ p := by
          ext z; congr 1
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlk : l ≤ k := (Finset.mem_range.mp hl).le.trans hj1_le
          simp only [m', n', hlk, ↓reduceIte]
        have hN_eq : N' (j + 1) = P.N (j + 1) := by simp only [N', hj1_le, ↓reduceIte]
        rw [hprod_eq, hN_eq]
        exact P.hN_tail j hlt p hp
      · subst j
        have hprod_eq : (fun z : ℂ ↦ (∏ l ∈ Finset.range (k + 1),
            blaschkeTerm (1 - (m' l : ℝ)⁻¹) (n' l) z) ^ p) =
            fun z : ℂ ↦ u z ^ p := by
          ext z; dsimp [u, aP]; congr 1
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp only [m', n', hlk, ↓reduceIte]
        have hN_eq : N' (k + 1) = N_next := by
          simp [N', show ¬ k + 1 ≤ k by omega]
        rw [hprod_eq, hN_eq]
        exact hexN.choose_spec.2 p hp }

private noncomputable def buildPartialSeq {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (hnotED : ¬ IsEssentiallyDecreasing β) (k : ℕ) :
    PartialSeq β k :=
  Nat.rec (buildPartialSeqZero hpos hSO hnotED) (buildPartialSeqStep hpos hSO hnotED) k

private lemma buildPartialSeq_agree {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (hnotED : ¬ IsEssentiallyDecreasing β) (k j : ℕ) (hjk : j ≤ k) :
    (buildPartialSeq hpos hSO hnotED k).m j = (buildPartialSeq hpos hSO hnotED j).m j ∧
      (buildPartialSeq hpos hSO hnotED k).n j = (buildPartialSeq hpos hSO hnotED j).n j ∧
      (buildPartialSeq hpos hSO hnotED k).N j = (buildPartialSeq hpos hSO hnotED j).N j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact ⟨rfl, rfl, rfl⟩
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨ih1, ih2, ih3⟩ := ih hjk'
      have hstep : buildPartialSeq hpos hSO hnotED (k + 1) =
          buildPartialSeqStep hpos hSO hnotED k (buildPartialSeq hpos hSO hnotED k) := rfl
      rw [hstep]
      dsimp [buildPartialSeqStep]
      split_ifs
      exact ⟨ih1, ih2, ih3⟩

private lemma tail_sum_succ_le_tail_sum {f : ℕ → ℝ} (hf : Summable f)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (M : ℕ) :
    ∑' i : ℕ, f (i + (M + 1)) ≤ ∑' i : ℕ, f (M + i) := by
  have htail_sum := ((summable_nat_add_iff M).mpr hf).congr fun i ↦ by rw [add_comm]
  have hsplit1 := htail_sum.tsum_eq_zero_add
  have heq : (fun i : ℕ ↦ f (M + (i + 1))) = fun i : ℕ ↦ f (i + (M + 1)) :=
    funext fun i ↦ by congr 1; omega
  rw [← heq]
  linarith [hf0 (M + 0)]

private lemma exp_neg_one_le_one_sub_inv_pow {m : ℕ} (hm : 4 ≤ m) :
    Real.exp (-1) ≤ (1 - (m : ℝ)⁻¹) ^ (m - 1) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h1m_pos : 0 < 1 - (m : ℝ)⁻¹ := by
    have : (m : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hm_pos (by norm_num)]; linarith
    linarith
  have hinv_eq : (1 - (m : ℝ)⁻¹)⁻¹ = 1 + ((m : ℝ) - 1)⁻¹ := by
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  have hlog : -Real.log (1 - (m : ℝ)⁻¹) ≤ ((m : ℝ) - 1)⁻¹ := by
    rw [← Real.log_inv, hinv_eq]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have hmul : -1 ≤ ((m - 1 : ℕ) : ℝ) * Real.log (1 - (m : ℝ)⁻¹) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hmul' := mul_le_mul_of_nonneg_left hlog hm1_pos.le
    rw [mul_inv_cancel₀ hm1_pos.ne'] at hmul'
    linarith
  calc
    Real.exp (-1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * Real.log (1 - (m : ℝ)⁻¹)) :=
      Real.exp_le_exp.mpr hmul
    _ = (1 - (m : ℝ)⁻¹) ^ (m - 1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1m_pos]
      congr 1; ring

private lemma four_pow_succ_le_of_step {m : ℕ → ℕ} (hm0 : 4 ≤ m 0)
    (hm_step : ∀ k : ℕ, 4 * m k ≤ m (k + 1)) (k : ℕ) : 4 ^ (k + 1) ≤ m k := by
  induction k with
  | zero => simpa using hm0
  | succ k ih =>
    calc
      4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      _ ≤ 4 * m k := Nat.mul_le_mul_left 4 ih
      _ ≤ m (k + 1) := hm_step k

private lemma four_pow_mul_le_of_step {m : ℕ → ℕ} (hm_step : ∀ k : ℕ, 4 * m k ≤ m (k + 1))
    (k j : ℕ) : 4 ^ (j + 1) * m k ≤ m (k + 1 + j) := by
  induction j with
  | zero => simpa using hm_step k
  | succ j ih =>
    calc
      4 ^ (j + 2) * m k = 4 * (4 ^ (j + 1) * m k) := by ring
      _ ≤ 4 * m (k + 1 + j) := Nat.mul_le_mul_left 4 ih
      _ ≤ m (k + 1 + (j + 1)) := by
          rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]; exact hm_step _

private lemma summable_four_inv_pow_succ : Summable (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ (k + 1)) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (4⁻¹ : ℝ)
  exact h.congr fun k ↦ by rw [pow_succ']

private lemma tsum_four_inv_pow_succ : ∑' k : ℕ, (4⁻¹ : ℝ) ^ (k + 1) = 1 / 3 := by
  have heq : (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k :=
    funext fun k ↦ by rw [pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma exp_neg_two_thirds_le_tail_prod_pow {m : ℕ → ℕ} (hm4 : ∀ k : ℕ, 4 ≤ m k)
    (hm_step : ∀ k : ℕ, 4 * m k ≤ m (k + 1)) (k : ℕ) :
    Real.exp (-(2 / 3 : ℝ)) ≤ ‖∏' j : ℕ, ((1 - (m (k + 1 + j) : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ (m k) := by
  let a : ℕ → ℝ := fun l ↦ 1 - (m l : ℝ)⁻¹
  have ha_pos : ∀ l : ℕ, 0 < a l := fun l ↦ by
    have : (4 : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hm4 l
    have : (m l : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp [a]; linarith
  have ha_ge_half : ∀ l : ℕ, 1 / 2 ≤ a l := fun l ↦ by
    have : (4 : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hm4 l
    have : (m l : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp [a]; linarith
  have ha_le1 : ∀ l : ℕ, a l ≤ 1 := fun l ↦ by
    have : 0 ≤ (m l : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    dsimp [a]; linarith
  have hlog_ge : ∀ j : ℕ, -2 * (1 - a (k + 1 + j)) ≤ Real.log (a (k + 1 + j)) := fun j ↦ by
    have hpos := ha_pos (k + 1 + j)
    have hhalf := ha_ge_half (k + 1 + j)
    have hle1 := ha_le1 (k + 1 + j)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hfrac : (a (k + 1 + j))⁻¹ - 1 ≤ 2 * (1 - a (k + 1 + j)) := by
      have hid : (a (k + 1 + j))⁻¹ - 1 = (1 - a (k + 1 + j)) / a (k + 1 + j) := by
        field_simp [hpos.ne']
      rw [hid, div_le_iff₀ hpos]
      nlinarith
    linarith
  have hterm_le : ∀ j : ℕ, (m k : ℝ) * (1 - a (k + 1 + j)) ≤ (4⁻¹ : ℝ) ^ (j + 1) := fun j ↦ by
    have hpow := four_pow_mul_le_of_step hm_step k j
    have hpowR : ((4 ^ (j + 1) : ℕ) : ℝ) * (m k : ℝ) ≤ (m (k + 1 + j) : ℝ) := by
      exact_mod_cast hpow
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by have := hm4 k; omega)
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (j + 1) := by positivity
    have hinv : (m (k + 1 + j) : ℝ)⁻¹ ≤ ((4 : ℝ) ^ (j + 1) * (m k : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by simpa using hpowR)
    have h1a : 1 - a (k + 1 + j) = (m (k + 1 + j) : ℝ)⁻¹ := by dsimp [a]; ring
    rw [h1a]
    calc
      (m k : ℝ) * (m (k + 1 + j) : ℝ)⁻¹
          ≤ (m k : ℝ) * ((4 : ℝ) ^ (j + 1) * (m k : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hmk_pos.le
      _ = ((4 : ℝ) ^ (j + 1))⁻¹ := by field_simp [hmk_pos.ne', h4_pos.ne']
      _ = (4⁻¹ : ℝ) ^ (j + 1) := (inv_pow 4 (j + 1)).symm
  have hsum_1a : Summable (fun j : ℕ ↦ 1 - a (k + 1 + j)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ sub_nonneg.mpr (ha_le1 _)) (fun j ↦ ?_)
      summable_four_inv_pow_succ
    have h1 : (1 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (by have := hm4 k; omega : 1 ≤ m k)
    calc
      1 - a (k + 1 + j) ≤ (m k : ℝ) * (1 - a (k + 1 + j)) :=
        le_mul_of_one_le_left (sub_nonneg.mpr (ha_le1 _)) h1
      _ ≤ (4⁻¹ : ℝ) ^ (j + 1) := hterm_le j
  have hsum_log : Summable (fun j : ℕ ↦ Real.log (a (k + 1 + j))) := by
    refine Summable.of_norm_bounded (hsum_1a.mul_left 2) fun j ↦ ?_
    rw [Real.norm_of_nonpos (Real.log_nonpos (ha_pos _).le (ha_le1 _))]
    linarith [hlog_ge j]
  have hnorm_eq : ‖∏' j : ℕ, ((a (k + 1 + j) : ℝ) : ℂ)‖ =
      Real.exp (∑' j : ℕ, Real.log (a (k + 1 + j))) := by
    have hmulC : Multipliable (fun j : ℕ ↦ ((a (k + 1 + j) : ℝ) : ℂ)) := by
      have hcongr : (fun j : ℕ ↦ ((a (k + 1 + j) : ℝ) : ℂ)) =
          fun j : ℕ ↦ 1 + (((a (k + 1 + j) - 1 : ℝ) : ℂ)) := funext fun j ↦ by push_cast; ring
      rw [hcongr]
      refine multipliable_one_add_of_summable (hsum_1a.congr fun j ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (ha_le1 _)), neg_sub]
    rw [Multipliable.norm_tprod hmulC]
    have hprod_norm : (∏' j : ℕ, ‖((a (k + 1 + j) : ℝ) : ℂ)‖) = ∏' j : ℕ, a (k + 1 + j) :=
      tprod_congr fun j ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (ha_pos _).le]
    rw [hprod_norm, ← Real.rexp_tsum_eq_tprod (fun j ↦ ha_pos (k + 1 + j)) hsum_log]
  have htsum_bound : -(2 / 3 : ℝ) ≤ (m k : ℝ) * ∑' j : ℕ, Real.log (a (k + 1 + j)) := by
    have h1 : -2 * ((m k : ℝ) * ∑' j : ℕ, (1 - a (k + 1 + j))) ≤
        (m k : ℝ) * ∑' j : ℕ, Real.log (a (k + 1 + j)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      exact ((hsum_1a.mul_left (m k : ℝ)).mul_left (-2)).tsum_le_tsum
        (fun j ↦ by have := hlog_ge j; nlinarith [Nat.cast_nonneg (α := ℝ) (m k)])
        (hsum_log.mul_left (m k : ℝ))
    have h2 : (m k : ℝ) * ∑' j : ℕ, (1 - a (k + 1 + j)) ≤ 1 / 3 := by
      rw [← tsum_mul_left]
      exact ((hsum_1a.mul_left (m k : ℝ)).tsum_le_tsum hterm_le summable_four_inv_pow_succ).trans_eq
        tsum_four_inv_pow_succ
    linarith
  change Real.exp (-(2 / 3 : ℝ)) ≤ ‖∏' j : ℕ, ((a (k + 1 + j) : ℝ) : ℂ)‖ ^ (m k)
  rw [hnorm_eq, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr htsum_bound

private lemma half_norm_sq_sub_norm_sq_le_norm_add_sq (x y : ℂ) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa using norm_sub_le (x + y) y
  nlinarith [htri, sq_nonneg (‖x + y‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg y, norm_nonneg x]

private lemma exp_neg_ten_thirds_gt_inv_eighty_one : (1 / 81 : ℝ) ≤ Real.exp (-10 / 3) := by
  have hexp4 : Real.exp (10 / 3) ≤ 81 := by
    calc
      Real.exp (10 / 3) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
      _ = 81 := by norm_num
  have hpos : 0 < Real.exp (10 / 3) := Real.exp_pos _
  have hinv := inv_anti₀ hpos hexp4
  rw [← Real.exp_neg] at hinv
  simpa [show -(10 / 3 : ℝ) = -10 / 3 by ring] using hinv

private lemma blaschke_tail_rem_bound {m : ℕ → ℕ} {n : ℕ → ℕ} (hm4 : ∀ k : ℕ, 4 ≤ m k)
    (hm_step : ∀ k : ℕ, 4 * m k ≤ m (k + 1)) (hn1 : ∀ k : ℕ, 1 ≤ n k)
    (hn_step : ∀ k : ℕ, 4 * n k ≤ n (k + 1)) (k : ℕ) :
    let a : ℕ → ℝ := fun l ↦ 1 - (m l : ℝ)⁻¹
    let G : ℂ → ℂ := fun z ↦ ∏' j : ℕ, blaschkeTerm (a (k + 1 + j)) (n (k + 1 + j)) z
    let cG : ℂ := ∏' j : ℕ, ((a (k + 1 + j) : ℝ) : ℂ)
    G 0 = cG ∧ ‖cG‖ ≤ 1 ∧ ∃ CG : ℝ, 0 ≤ CG ∧ ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      ‖G z ^ m k - cG ^ m k‖ ≤ CG * ‖z‖ ^ (n (k + 1)) := by
  intro a G cG
  have ha0 : ∀ l : ℕ, 0 < a l := fun l ↦ by
    have : (4 : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hm4 l
    have : (m l : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp [a]; linarith
  have ha1 : ∀ l : ℕ, a l < 1 := fun l ↦ by
    have : 0 < (m l : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by have := hm4 l; omega))
    dsimp [a]; linarith
  have hsum_1a : Summable (fun l : ℕ ↦ 1 - a l) := by
    refine Summable.of_nonneg_of_le (fun l ↦ sub_nonneg.mpr (ha1 l).le) (fun l ↦ ?_)
      summable_four_inv_pow_succ
    have hpow := four_pow_succ_le_of_step (hm4 0) hm_step l
    have hpowR : ((4 ^ (l + 1) : ℕ) : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hpow
    have hinv : (m l : ℝ)⁻¹ ≤ ((4 : ℝ) ^ (l + 1))⁻¹ :=
      inv_anti₀ (by positivity) (by simpa using hpowR)
    simpa [a, inv_pow] using hinv
  have hshift : Summable (fun j : ℕ ↦ 1 - a (k + 1 + j)) :=
    ((summable_nat_add_iff (k + 1)).mpr hsum_1a).congr fun j ↦ by rw [add_comm]
  have hn_le : ∀ j : ℕ, n (k + 1) ≤ n (k + 1 + j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hst := hn_step (k + 1 + j)
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]; omega
  have hG0 : G 0 = cG := tprod_congr fun j ↦ blaschkeTerm_zero (a (k + 1 + j)) (hn1 (k + 1 + j))
  have hcG_le1 : ‖cG‖ ≤ 1 := by
    rw [← hG0]; exact norm_tprod_blaschke_tail_le_one ha0 ha1 hn1 hsum_1a (k + 1)
      (mem_ball_self zero_lt_one)
  refine ⟨hG0, hcG_le1, (m k : ℝ) * (4 / 3 : ℝ), by positivity, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans (by norm_num))
  have hGz_le1 : ‖G z‖ ≤ 1 := norm_tprod_blaschke_tail_le_one ha0 ha1 hn1 hsum_1a (k + 1) hz_ball
  have hsum_diff : Summable (fun j : ℕ ↦
      ‖blaschkeTerm (a (k + 1 + j)) (n (k + 1 + j)) z - ((a (k + 1 + j) : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_blaschkeTerm_sub_ofReal_le (ha0 _) (ha1 _) (hn1 _) (hn_le j) hz).trans_eq
        (by ring)) (hshift.mul_left (4 * ‖z‖ ^ (n (k + 1))))
  have hmul_G := multipliable_tprod_blaschke_tail ha0 ha1 hn1 hsum_1a (k + 1) hz_ball
  have hmul_cG : Multipliable (fun j : ℕ ↦ ((a (k + 1 + j) : ℝ) : ℂ)) := by
    have hcongr : (fun j : ℕ ↦ ((a (k + 1 + j) : ℝ) : ℂ)) =
        fun j : ℕ ↦ 1 + (((a (k + 1 + j) - 1 : ℝ) : ℂ)) := funext fun j ↦ by push_cast; ring
    rw [hcongr]
    refine multipliable_one_add_of_summable (hshift.congr fun j ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (ha1 _).le), neg_sub]
  have h1 := norm_tprod_sub_tprod_le
    (fun j ↦ (norm_blaschkeTerm_lt_one (ha0 _) (ha1 _) (hn1 _) hz_ball).le)
    (fun j ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (ha0 _).le]; exact (ha1 _).le)
    hmul_G hmul_cG hsum_diff
  have h2 : ∑' j : ℕ, ‖blaschkeTerm (a (k + 1 + j)) (n (k + 1 + j)) z -
      ((a (k + 1 + j) : ℝ) : ℂ)‖ ≤ (4 * ‖z‖ ^ (n (k + 1))) * ∑' j : ℕ, (1 - a (k + 1 + j)) := by
    rw [← tsum_mul_left]
    exact hsum_diff.tsum_le_tsum (fun j ↦
      (norm_blaschkeTerm_sub_ofReal_le (ha0 _) (ha1 _) (hn1 _) (hn_le j) hz).trans_eq (by ring))
      (hshift.mul_left _)
  have h3 : ∑' j : ℕ, (1 - a (k + 1 + j)) ≤ 1 / 3 := by
    have hle_geom : ∑' j : ℕ, (1 - a (k + 1 + j)) ≤ ∑' j : ℕ, (4⁻¹ : ℝ) ^ (j + 1) := by
      refine hshift.tsum_le_tsum (fun j ↦ ?_) summable_four_inv_pow_succ
      have hpow := four_pow_succ_le_of_step (hm4 0) hm_step (k + 1 + j)
      have hpowR : ((4 ^ (k + 1 + j + 1) : ℕ) : ℝ) ≤ (m (k + 1 + j) : ℝ) := by
        exact_mod_cast hpow
      have hinv : (m (k + 1 + j) : ℝ)⁻¹ ≤ ((4 : ℝ) ^ (k + 1 + j + 1))⁻¹ :=
        inv_anti₀ (by positivity) (by simpa using hpowR)
      have hinv2 : ((4 : ℝ) ^ (k + 1 + j + 1))⁻¹ ≤ ((4 : ℝ) ^ (j + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      simpa [a, inv_pow] using hinv.trans hinv2
    exact hle_geom.trans_eq tsum_four_inv_pow_succ
  have hGz_sub : ‖G z - cG‖ ≤ (4 / 3 : ℝ) * ‖z‖ ^ (n (k + 1)) := by
    calc
      ‖G z - cG‖ ≤ (4 * ‖z‖ ^ (n (k + 1))) * ∑' j : ℕ, (1 - a (k + 1 + j)) := h1.trans h2
      _ ≤ (4 * ‖z‖ ^ (n (k + 1))) * (1 / 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (4 / 3 : ℝ) * ‖z‖ ^ (n (k + 1)) := by ring
  exact (norm_pow_sub_pow_le hGz_le1 hcG_le1 (m k)).trans
    ((mul_le_mul_of_nonneg_left hGz_sub (Nat.cast_nonneg _)).trans_eq (by ring))

private lemma blaschke_coeff_window_lower_bound {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (hnotED : ¬ IsEssentiallyDecreasing β) :
    ∃ (m n : ℕ → ℕ) (φ : ℂ → ℂ),
      IsNonconstantDiscSymbol φ ∧
      (∀ k : ℕ, 4 ≤ m k) ∧
      (∀ k : ℕ, (2 : ℝ) ^ (k + 1) * β (m k) ≤ β (n k)) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ,
        c₁ ≤ ∑ j ∈ Finset.Icc (n k) (2 * n k),
          ‖taylorCoeffAtZero (fun z : ℂ ↦ φ z ^ m k) j‖ ^ 2 := by
  let seq := buildPartialSeq hpos hSO hnotED
  let m : ℕ → ℕ := fun k ↦ (seq k).m k
  let n : ℕ → ℕ := fun k ↦ (seq k).n k
  let N : ℕ → ℕ := fun k ↦ (seq k).N k
  have hm4 : ∀ k : ℕ, 4 ≤ m k := fun k ↦ (seq k).hm4 k le_rfl
  have hm_step : ∀ k : ℕ, 4 * m k ≤ m (k + 1) := fun k ↦ by
    have h1 := (seq (k + 1)).hm_step k (Nat.lt_succ_self k)
    have h2 := (buildPartialSeq_agree hpos hSO hnotED (k + 1) k (Nat.le_succ k)).1
    dsimp [m]; rwa [← h2]
  have hn4 : ∀ k : ℕ, 4 ≤ n k := fun k ↦ (seq k).hn4 k le_rfl
  have hn_step : ∀ k : ℕ, 4 * n k ≤ n (k + 1) := fun k ↦ by
    have h1 := (seq (k + 1)).hn_step k (Nat.lt_succ_self k)
    have h2 := (buildPartialSeq_agree hpos hSO hnotED (k + 1) k (Nat.le_succ k)).2.1
    dsimp [n]; rwa [← h2]
  have hn_N : ∀ k : ℕ, (N k + 1) * m k ≤ n k := fun k ↦ (seq k).hn_N k le_rfl
  have hβ_ratio : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) * β (m k) ≤ β (n k) :=
    fun k ↦ (seq k).hβ_ratio k le_rfl
  let a : ℕ → ℝ := fun k ↦ 1 - (m k : ℝ)⁻¹
  have ha0 : ∀ k : ℕ, 0 < a k := fun k ↦ by
    have : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm4 k
    have : (m k : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp [a]; linarith
  have ha1 : ∀ k : ℕ, a k < 1 := fun k ↦ by
    have : 0 < (m k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by have := hm4 k; omega))
    dsimp [a]; linarith
  have hn1 : ∀ k : ℕ, 1 ≤ n k := fun k ↦ by have := hn4 k; omega
  have hsum_1a : Summable (fun k : ℕ ↦ 1 - a k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (ha1 k).le) (fun k ↦ ?_)
      summable_four_inv_pow_succ
    have hpow := four_pow_succ_le_of_step (hm4 0) hm_step k
    have hpowR : ((4 ^ (k + 1) : ℕ) : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hpow
    have hinv : (m k : ℝ)⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ :=
      inv_anti₀ (by positivity) (by simpa using hpowR)
    simpa [a, inv_pow] using hinv
  let φ : ℂ → ℂ := fun z ↦ ∏' k : ℕ, blaschkeTerm (a k) (n k) z
  have hφ_nc := isNonconstantDiscSymbol_tprod_blaschke ha0 ha1 hn1 hsum_1a
  let c₁ : ℝ := (1 / 2 : ℝ) * (1 - (2⁻¹ : ℝ) ^ 15) * (1 / 81) - (2⁻¹ : ℝ) ^ 15
  have hc₁ : 0 < c₁ := by dsimp [c₁]; norm_num
  refine ⟨m, n, φ, hφ_nc, hm4, hβ_ratio, c₁, hc₁, fun k ↦ ?_⟩
  let v : ℂ → ℂ := fun z ↦ ∏ l ∈ Finset.range k, blaschkeTerm (a l) (n l) z
  let G : ℂ → ℂ := fun z ↦ ∏' j : ℕ, blaschkeTerm (a (k + 1 + j)) (n (k + 1 + j)) z
  obtain ⟨Rv, hRv_gt1, hRv_sub⟩ :=
    exists_closedBall_gt_one_subset_open (isOpen_blaschkeDenomSet a n k)
      (closedBall_subset_blaschkeDenomSet fun l _ ↦ ⟨ha0 l, ha1 l⟩)
  have hv_diff_R : DifferentiableOn ℂ v (Metric.closedBall (0 : ℂ) Rv) :=
    (differentiableOn_finset_prod_blaschkeTerm a n k).mono hRv_sub
  have hv_diff_ball : DifferentiableOn ℂ v (Metric.ball (0 : ℂ) 1) :=
    hv_diff_R.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hRv_gt1.le))
  have hv_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖v ζ ^ m k‖ = 1 := fun ζ hζ ↦ by
    rw [norm_pow, norm_prod]
    rw [Finset.prod_eq_one fun l _ ↦ norm_blaschkeTerm_eq_one (ha0 l) (ha1 l) (n l) hζ, one_pow]
  have hvm_sum_one : ∑' i : ℕ, ‖taylorCoeffAtZero (fun z : ℂ ↦ v z ^ m k) i‖ ^ 2 = 1 :=
    tsum_norm_sq_taylorCoeffAtZero_eq_one_of_norm_sphere hRv_gt1 (hv_diff_R.pow (m k)) hv_sphere
  have hvm_summable : Summable (fun i : ℕ ↦ ‖taylorCoeffAtZero (fun z : ℂ ↦ v z ^ m k) i‖ ^ 2) :=
    (tsum_norm_sq_taylorCoeffAtZero_eq_circleAverage hRv_gt1 (hv_diff_R.pow (m k))).1
  have hvm_tail : ∑' i : ℕ, ‖taylorCoeffAtZero (fun z : ℂ ↦ v z ^ m k) (N k * m k + i)‖ ^ 2 ≤
      (2⁻¹ : ℝ) ^ 15 := by
    rcases k with _ | k₀
    · have hzero : ∀ i : ℕ, taylorCoeffAtZero (fun z : ℂ ↦ v z ^ m 0) (N 0 * m 0 + i) = 0 := by
        intro i
        have hv0 : (fun z : ℂ ↦ v z ^ m 0) = fun _ : ℂ ↦ (1 : ℂ) := by ext z; simp [v]
        have hne : N 0 * m 0 + i ≠ 0 := by
          have hm0 : 4 ≤ m 0 := hm4 0
          have hN0 : N 0 = 1 := rfl
          rw [hN0, one_mul]; omega
        rw [hv0, taylorCoeffAtZero_def, iteratedDeriv_const,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_div]
      simp [hzero]
    · have htail := (seq (k₀ + 1)).hN_tail k₀ (Nat.lt_succ_self k₀) (m (k₀ + 1))
        (by have := hm4 (k₀ + 1); omega)
      have hprod_eq : (fun z : ℂ ↦ (∏ l ∈ Finset.range (k₀ + 1),
          blaschkeTerm (1 - ((seq (k₀ + 1)).m l : ℝ)⁻¹) ((seq (k₀ + 1)).n l) z) ^ m (k₀ + 1)) =
          fun z : ℂ ↦ v z ^ m (k₀ + 1) := by
        ext z; dsimp [v, a]; congr 1
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hle : l ≤ k₀ + 1 := (Finset.mem_range.mp hl).le
        have hag := buildPartialSeq_agree hpos hSO hnotED (k₀ + 1) l hle
        rw [hag.1, hag.2.1]
      have hN_eq : (seq (k₀ + 1)).N (k₀ + 1) = N (k₀ + 1) := rfl
      rw [hprod_eq, hN_eq] at htail
      exact htail.2
  let M_trunc : ℕ := N k * m k
  have hvm_head : 1 - (2⁻¹ : ℝ) ^ 15 ≤
      ∑ i ∈ Finset.range (M_trunc + 1), ‖taylorCoeffAtZero (fun z : ℂ ↦ v z ^ m k) i‖ ^ 2 := by
    have hsplit := hvm_summable.sum_add_tsum_nat_add (M_trunc + 1)
    have htail_le := tail_sum_succ_le_tail_sum hvm_summable (fun _ ↦ sq_nonneg _) M_trunc
    linarith [hvm_sum_one]
  let g₁ : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range (M_trunc + 1), taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i * z ^ i
  let g₂ : ℂ → ℂ := fun z ↦ v z ^ m k - g₁ z
  have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_finset_sum _ _ fun i _ ↦ (differentiableOn_id.pow i).const_mul _
  have hvm_diff : DifferentiableOn ℂ (fun z : ℂ ↦ v z ^ m k) (Metric.ball (0 : ℂ) 1) :=
    hv_diff_ball.pow (m k)
  have hg₂_diff : DifferentiableOn ℂ g₂ (Metric.ball (0 : ℂ) 1) := hvm_diff.sub hg₁_diff
  have hg₁_coeff : ∀ i : ℕ, taylorCoeffAtZero g₁ i =
      if i ≤ M_trunc then taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i else 0 := fun i ↦ by
    dsimp [g₁]
    rw [taylorCoeffAtZero_finset_sum (Finset.range (M_trunc + 1))
      (fun j (z : ℂ) ↦ taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) j * z ^ j) zero_lt_one
      fun j _ ↦ (differentiableOn_id.pow j).const_mul _]
    simp_rw [taylorCoeffAtZero_const_mul, taylorCoeffAtZero_pow_nat]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot)]
      simp
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hji]
  have hg₂_coeff : ∀ i : ℕ, taylorCoeffAtZero g₂ i =
      if i ≤ M_trunc then 0 else taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i := fun i ↦ by
    dsimp [g₂]
    rw [taylorCoeffAtZero_sub zero_lt_one hvm_diff hg₁_diff, hg₁_coeff i]
    split_ifs <;> ring
  have hg₂_sum_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Real.circleAverage (fun w : ℂ ↦ ‖g₂ w‖ ^ 2) 0 r ≤ (2⁻¹ : ℝ) ^ 15 := by
    intro r hr
    obtain ⟨hsum_g₂, havg_g₂⟩ := circleAverage_norm_sq_eq_tsum_of_ball hg₂_diff hr
    have hsum_plain : Summable (fun i : ℕ ↦ ‖taylorCoeffAtZero g₂ i‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hvm_summable
      rw [hg₂_coeff i]; split_ifs <;> simp
    have hle1 : ∑' i : ℕ, ‖taylorCoeffAtZero g₂ i‖ ^ 2 * r ^ (2 * i) ≤
        ∑' i : ℕ, ‖taylorCoeffAtZero g₂ i‖ ^ 2 :=
      hsum_g₂.tsum_le_tsum (fun i ↦ mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ hr.1.le hr.2.le)) hsum_plain
    have hle2 : ∑' i : ℕ, ‖taylorCoeffAtZero g₂ i‖ ^ 2 ≤ (2⁻¹ : ℝ) ^ 15 := by
      have hsplit := hsum_plain.sum_add_tsum_nat_add (M_trunc + 1)
      have hhead0 : ∑ i ∈ Finset.range (M_trunc + 1), ‖taylorCoeffAtZero g₂ i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hle : i ≤ M_trunc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hg₂_coeff i, hle]
      have htail_eq : ∑' i : ℕ, ‖taylorCoeffAtZero g₂ (i + (M_trunc + 1))‖ ^ 2 =
          ∑' i : ℕ, ‖taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) (i + (M_trunc + 1))‖ ^ 2 := by
        refine tsum_congr fun i ↦ ?_
        have hnot : ¬ (i + (M_trunc + 1) ≤ M_trunc) := by omega
        simp [hg₂_coeff (i + (M_trunc + 1)), hnot]
      have htail_le := tail_sum_succ_le_tail_sum hvm_summable (fun _ ↦ sq_nonneg _) M_trunc
      linarith
    exact havg_g₂.trans_le (hle1.trans hle2)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_tprod_blaschke_tail ha0 ha1 hn1 hsum_1a (k + 1)
  have hφk_diff : DifferentiableOn ℂ (blaschkeTerm (a k) (n k)) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeTerm_ball (ha0 k) (ha1 k) (n k)
  let Q : ℂ → ℂ := fun z ↦ blaschkeTerm (a k) (n k) z ^ m k * G z ^ m k
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball (0 : ℂ) 1) :=
    (hφk_diff.pow (m k)).mul (hG_diff.pow (m k))
  let F₁ : ℂ → ℂ := fun z ↦ g₁ z * Q z
  let F₂ : ℂ → ℂ := fun z ↦ g₂ z * Q z
  have hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball (0 : ℂ) 1) := hg₁_diff.mul hQ_diff
  have hF₂_diff : DifferentiableOn ℂ F₂ (Metric.ball (0 : ℂ) 1) := hg₂_diff.mul hQ_diff
  have hφ_pow_eq : Set.EqOn (fun z : ℂ ↦ φ z ^ m k) (fun z : ℂ ↦ F₁ z + F₂ z)
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hmul_k1 : Multipliable (fun j : ℕ ↦ blaschkeTerm (a (j + 1 + k)) (n (j + 1 + k)) z) := by
      have hm := multipliable_tprod_blaschke_tail ha0 ha1 hn1 hsum_1a (k + 1) hz
      exact hm.congr fun j ↦ by rw [show k + 1 + j = j + 1 + k by omega]
    have hmul_k : Multipliable (fun j : ℕ ↦ blaschkeTerm (a (j + k)) (n (j + k)) z) := by
      have hm := multipliable_tprod_blaschke_tail ha0 ha1 hn1 hsum_1a k hz
      exact hm.congr fun j ↦ by rw [show k + j = j + k by omega]
    have hsplit1 :=
      (hmul_k.prod_mul_tprod_nat_mul' (f := fun i : ℕ ↦ blaschkeTerm (a i) (n i) z)).symm
    have hsplit2 : ∏' j : ℕ, blaschkeTerm (a (j + k)) (n (j + k)) z =
        blaschkeTerm (a k) (n k) z * G z := by
      rw [tprod_eq_zero_mul' (f := fun j : ℕ ↦ blaschkeTerm (a (j + k)) (n (j + k)) z) hmul_k1]
      simp only [zero_add]
      congr 1
      exact tprod_congr fun j ↦ by rw [show j + 1 + k = k + 1 + j by omega]
    have hφ_fac : φ z = v z * (blaschkeTerm (a k) (n k) z * G z) := by
      dsimp [φ, v]; rw [hsplit1, hsplit2]
    dsimp [F₁, F₂, Q, g₂]
    rw [hφ_fac, mul_pow, mul_pow]
    ring
  have hF₂_tail : ∑ j ∈ Finset.Icc (n k) (n k + M_trunc),
      ‖taylorCoeffAtZero F₂ j‖ ^ 2 ≤ (2⁻¹ : ℝ) ^ 15 := by
    refine finset_sum_norm_sq_taylorCoeffAtZero_le_of_circleAverage_le hF₂_diff _ fun r hr ↦ ?_
    have hsp_sub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw; rw [mem_sphere_zero_iff_norm, abs_of_pos hr.1] at hw
      exact mem_ball_zero_iff.mpr (hw.trans_lt hr.2)
    have hF₂_int : CircleIntegrable (fun w : ℂ ↦ ‖F₂ w‖ ^ 2) 0 r :=
      ((hF₂_diff.continuousOn.norm.pow 2).mono hsp_sub).circleIntegrable'
    have hg₂_int : CircleIntegrable (fun w : ℂ ↦ ‖g₂ w‖ ^ 2) 0 r :=
      ((hg₂_diff.continuousOn.norm.pow 2).mono hsp_sub).circleIntegrable'
    refine (Real.circleAverage_mono hF₂_int hg₂_int fun w hw ↦ ?_).trans (hg₂_sum_le r hr)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hsp_sub hw
    have hQ_le : ‖Q w‖ ≤ 1 := by
      dsimp [Q]
      rw [norm_mul, norm_pow, norm_pow]
      have h1 : ‖blaschkeTerm (a k) (n k) w‖ ^ m k ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_blaschkeTerm_lt_one (ha0 k) (ha1 k) (hn1 k) hw_ball).le
      have h2 : ‖G w‖ ^ m k ≤ 1 := pow_le_one₀ (norm_nonneg _)
        (norm_tprod_blaschke_tail_le_one ha0 ha1 hn1 hsum_1a (k + 1) hw_ball)
      nlinarith [pow_nonneg (norm_nonneg (blaschkeTerm (a k) (n k) w)) (m k)]
    dsimp [F₂]
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hQ_le) 2
  let cG : ℂ := ∏' j : ℕ, ((a (k + 1 + j) : ℝ) : ℂ)
  obtain ⟨hG0, _, CG, _, hG_bd⟩ := blaschke_tail_rem_bound hm4 hm_step hn1 hn_step k
  have hGm_diff : DifferentiableOn ℂ (fun z : ℂ ↦ G z ^ m k) (Metric.ball (0 : ℂ) 1) :=
    hG_diff.pow (m k)
  have hφm_diff : DifferentiableOn ℂ (fun z : ℂ ↦ blaschkeTerm (a k) (n k) z ^ m k)
      (Metric.ball (0 : ℂ) 1) :=
    hφk_diff.pow (m k)
  have hGm_coeff : ∀ q < n (k + 1),
      taylorCoeffAtZero (fun z : ℂ ↦ G z ^ m k) q = if q = 0 then cG ^ m k else 0 := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [taylorCoeffAtZero_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact congrArg (· ^ m k) hG0
    · have hdiff_half : DifferentiableOn ℂ (fun z : ℂ ↦ G z ^ m k - cG ^ m k)
          (Metric.ball (0 : ℂ) (1 / 2)) :=
        (hGm_diff.mono (ball_subset_ball (by norm_num))).sub
          (differentiableOn_const (cG ^ m k))
      have hzero := taylorCoeffAtZero_eq_zero_of_norm_le_pow (by norm_num : (0 : ℝ) < 1 / 2)
        hdiff_half hq hG_bd
      rw [taylorCoeffAtZero_sub (by norm_num : (0 : ℝ) < 1 / 2)
        (hGm_diff.mono (ball_subset_ball (by norm_num)))
        (differentiableOn_const (cG ^ m k))] at hzero
      have hc_zero : taylorCoeffAtZero (fun _ : ℂ ↦ cG ^ m k) q = 0 := by
        rw [taylorCoeffAtZero_def, iteratedDeriv_const,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq0, zero_div]
      rw [hc_zero, sub_zero] at hzero
      rw [hzero, ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
  let α_k : ℂ := ((m k : ℂ) * (a k : ℂ) ^ (m k - 1) * (1 - (a k : ℂ) ^ 2))
  have hφm_coeff : ∀ q < 2 * n k,
      taylorCoeffAtZero (fun z : ℂ ↦ blaschkeTerm (a k) (n k) z ^ m k) q =
        if q = 0 then (a k : ℂ) ^ m k else if q = n k then α_k else 0 := by
    intro q hq
    obtain ⟨Cφ, _, hφ_bd⟩ :=
      norm_blaschkeTerm_pow_sub_linear_le (ha0 k) (ha1 k) (m := m k) (n := n k)
        (by have := hm4 k; omega) (hn1 k)
    let lin : ℂ → ℂ := fun z ↦ (a k : ℂ) ^ m k + α_k * z ^ n k
    have hlin_diff : DifferentiableOn ℂ lin (Metric.ball (0 : ℂ) (1 / 2)) :=
      (differentiableOn_const _).add ((differentiableOn_id.pow (n k)).const_mul _)
    have hsub_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ blaschkeTerm (a k) (n k) z ^ m k - lin z) (Metric.ball (0 : ℂ) (1 / 2)) :=
      (hφm_diff.mono (ball_subset_ball (by norm_num))).sub hlin_diff
    have hzero := taylorCoeffAtZero_eq_zero_of_norm_le_pow (by norm_num : (0 : ℝ) < 1 / 2)
      hsub_diff hq hφ_bd
    rw [taylorCoeffAtZero_sub (by norm_num : (0 : ℝ) < 1 / 2)
      (hφm_diff.mono (ball_subset_ball (by norm_num))) hlin_diff, sub_eq_zero] at hzero
    rw [hzero]
    dsimp [lin]
    have hmon_diff : DifferentiableOn ℂ (fun z : ℂ ↦ α_k * z ^ n k) (Metric.ball (0 : ℂ) (1 / 2)) :=
      (differentiableOn_id.pow (n k)).const_mul _
    rw [taylorCoeffAtZero_add (by norm_num : (0 : ℝ) < 1 / 2) (differentiableOn_const _)
      hmon_diff, taylorCoeffAtZero_const_mul, taylorCoeffAtZero_pow_nat]
    have hn_ne0 : n k ≠ 0 := (zero_lt_one.trans_le (hn1 k)).ne'
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [hn_ne0.symm]
    · have hc0 : taylorCoeffAtZero (fun _ : ℂ ↦ (a k : ℂ) ^ m k) q = 0 := by
        rw [taylorCoeffAtZero_def, iteratedDeriv_const,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq0, zero_div]
      rw [hc0, zero_add]; split_ifs <;> simp
  have hQ_coeff : ∀ q < 2 * n k,
      taylorCoeffAtZero Q q =
        (if q = 0 then (a k : ℂ) ^ m k else if q = n k then α_k else 0) * cG ^ m k := by
    intro q hq
    have hq_lt_nk1 : q < n (k + 1) := hq.trans_le (by have := hn_step k; omega)
    dsimp [Q]
    rw [taylorCoeffAtZero_mul zero_lt_one hφm_diff hGm_diff]
    rw [Finset.sum_eq_single q]
    · rw [Nat.sub_self, hGm_coeff 0 (by have := hn4 (k + 1); omega)]; simp [hφm_coeff q hq]
    · intro r hr hrq
      have hr_le : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hqr_pos : q - r ≠ 0 := by omega
      have hqr_lt : q - r < n (k + 1) := by omega
      rw [hGm_coeff (q - r) hqr_lt, ite_eq_right_iff.mpr fun h ↦ absurd h hqr_pos, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hnot
  have hF₁_coeff : ∀ i ≤ M_trunc,
      taylorCoeffAtZero F₁ (n k + i) =
        taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i * (α_k * cG ^ m k) := by
    intro i hi
    have hnk_pos : 0 < n k := by have := hn4 k; omega
    have hM_lt_nk : M_trunc < n k := by
      have h1 := hn_N k
      have hm_pos : 0 < m k := by have := hm4 k; omega
      dsimp [M_trunc]; nlinarith
    dsimp [F₁]
    rw [taylorCoeffAtZero_mul zero_lt_one hg₁_diff hQ_diff]
    rw [Finset.sum_eq_single i]
    · have hsub : n k + i - i = n k := Nat.add_sub_cancel (n k) i
      have hg₁_i : taylorCoeffAtZero g₁ i = taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i := by
        rw [hg₁_coeff i, ite_eq_left_iff]; intro h; exact absurd hi h
      have hQ_nk : taylorCoeffAtZero Q (n k) = α_k * cG ^ m k := by
        rw [hQ_coeff (n k) (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hnk_pos.ne',
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hsub, hg₁_i, hQ_nk, mul_assoc]
    · intro r hr hri
      have hr_le : r ≤ n k + i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hrM : r ≤ M_trunc
      · have hq_gt0 : n k + i - r ≠ 0 := by omega
        have hq_ne_nk : n k + i - r ≠ n k := by omega
        have hq_lt : n k + i - r < 2 * n k := by omega
        have hQ_zero : taylorCoeffAtZero Q (n k + i - r) = 0 := by
          rw [hQ_coeff (n k + i - r) hq_lt, ite_eq_right_iff.mpr fun h ↦ absurd h hq_gt0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne_nk, zero_mul]
        rw [hQ_zero, mul_zero]
      · have hg₁_zero : taylorCoeffAtZero g₁ r = 0 := by
          rw [hg₁_coeff r, ite_eq_right_iff.mpr fun h ↦ absurd h hrM]
        rw [hg₁_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hα_cG_norm : (1 / 81 : ℝ) ≤ ‖α_k * cG ^ m k‖ ^ 2 := by
    have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by have := hm4 k; omega)
    have h1a2_eq : (m k : ℝ) * (1 - a k ^ 2) = 1 + a k := by
      dsimp [a]; field_simp [hmk_pos.ne']; ring
    have h1a2_ge1 : (1 : ℝ) ≤ (m k : ℝ) * (1 - a k ^ 2) := by
      rw [h1a2_eq]; linarith [ha0 k]
    have hpow_a : Real.exp (-1) ≤ a k ^ (m k - 1) := exp_neg_one_le_one_sub_inv_pow (hm4 k)
    have hpow_cG : Real.exp (-(2 / 3 : ℝ)) ≤ ‖cG‖ ^ m k :=
      exp_neg_two_thirds_le_tail_prod_pow hm4 hm_step k
    have hα_ge : Real.exp (-1) ≤ ‖α_k‖ := by
      dsimp [α_k]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (ha0 k).le]
      have h1a2_C : ‖(1 : ℂ) - (a k : ℂ) ^ 2‖ = 1 - a k ^ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith [ha0 k, ha1 k])]
      rw [h1a2_C]
      calc
        Real.exp (-1) = 1 * Real.exp (-1) := (one_mul _).symm
        _ ≤ ((m k : ℝ) * (1 - a k ^ 2)) * a k ^ (m k - 1) :=
          mul_le_mul h1a2_ge1 hpow_a (Real.exp_pos _).le (by positivity)
        _ = (m k : ℝ) * a k ^ (m k - 1) * (1 - a k ^ 2) := by ring
    have hprod_ge : Real.exp (-(5 / 3 : ℝ)) ≤ ‖α_k * cG ^ m k‖ := by
      rw [norm_mul, norm_pow]
      calc
        Real.exp (-(5 / 3 : ℝ)) = Real.exp (-1) * Real.exp (-(2 / 3 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ ‖α_k‖ * ‖cG‖ ^ m k :=
          mul_le_mul hα_ge hpow_cG (Real.exp_pos _).le (norm_nonneg _)
    calc
      (1 / 81 : ℝ) ≤ Real.exp (-10 / 3) := exp_neg_ten_thirds_gt_inv_eighty_one
      _ = (Real.exp (-(5 / 3 : ℝ))) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ‖α_k * cG ^ m k‖ ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hprod_ge 2
  have hF₁_sum : (1 - (2⁻¹ : ℝ) ^ 15) * (1 / 81) ≤
      ∑ j ∈ Finset.Icc (n k) (n k + M_trunc), ‖taylorCoeffAtZero F₁ j‖ ^ 2 := by
    have himg : Finset.Icc (n k) (n k + M_trunc) =
        (Finset.range (M_trunc + 1)).image (fun i ↦ n k + i) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j - n k, by omega, by omega⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩; omega
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
    calc
      (1 - (2⁻¹ : ℝ) ^ 15) * (1 / 81)
          ≤ (∑ i ∈ Finset.range (M_trunc + 1),
              ‖taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i‖ ^ 2) * ‖α_k * cG ^ m k‖ ^ 2 :=
            mul_le_mul hvm_head hα_cG_norm (by norm_num) (by positivity)
      _ = ∑ i ∈ Finset.range (M_trunc + 1),
            ‖taylorCoeffAtZero (fun w : ℂ ↦ v w ^ m k) i * (α_k * cG ^ m k)‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [norm_mul, mul_pow]
      _ = ∑ i ∈ Finset.range (M_trunc + 1), ‖taylorCoeffAtZero F₁ (n k + i)‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hF₁_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hsub_Icc : Finset.Icc (n k) (n k + M_trunc) ⊆ Finset.Icc (n k) (2 * n k) := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    have hM_le : M_trunc ≤ n k := by
      have := hn_N k; dsimp [M_trunc]; nlinarith
    exact ⟨hj.1, by omega⟩
  calc
    c₁ = (1 / 2 : ℝ) * ((1 - (2⁻¹ : ℝ) ^ 15) * (1 / 81)) - (2⁻¹ : ℝ) ^ 15 := by dsimp [c₁]; ring
    _ ≤ (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc (n k) (n k + M_trunc), ‖taylorCoeffAtZero F₁ j‖ ^ 2) -
          (∑ j ∈ Finset.Icc (n k) (n k + M_trunc), ‖taylorCoeffAtZero F₂ j‖ ^ 2) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hF₁_sum (by norm_num)) hF₂_tail
    _ = ∑ j ∈ Finset.Icc (n k) (n k + M_trunc),
          ((1 / 2 : ℝ) * ‖taylorCoeffAtZero F₁ j‖ ^ 2 - ‖taylorCoeffAtZero F₂ j‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ Finset.Icc (n k) (n k + M_trunc),
          ‖taylorCoeffAtZero F₁ j + taylorCoeffAtZero F₂ j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ half_norm_sq_sub_norm_sq_le_norm_add_sq _ _
    _ = ∑ j ∈ Finset.Icc (n k) (n k + M_trunc),
          ‖taylorCoeffAtZero (fun z : ℂ ↦ φ z ^ m k) j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← taylorCoeffAtZero_add zero_lt_one hF₁_diff hF₂_diff,
            taylorCoeffAtZero_congr (Filter.eventuallyEq_of_mem
              (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ hφ_pow_eq hz) j]
    _ ≤ ∑ j ∈ Finset.Icc (n k) (2 * n k),
          ‖taylorCoeffAtZero (fun z : ℂ ↦ φ z ^ m k) j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ sq_nonneg _

/-- Necessity of essential decreasingness: if `β` is a positive disc weight and every
nonconstant holomorphic disc symbol induces a bounded composition operator on
`WeightedHardySpace β`, then `β` is essentially decreasing. -/
theorem isEssentiallyDecreasing_of_forall_mapsToWeightedHardy_of_nonconstant (β : ℕ → ℝ)
    [IsDiscWeight β]
    (hall : ∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → MapsToWeightedHardy β φ) :
    IsEssentiallyDecreasing β := by
  have hSO : IsSlowlyOscillating β :=
    isSlowlyOscillating_of_forall_mapsToWeightedHardy_of_nonconstant β hall
  by_contra hnotED
  obtain ⟨m, n, φ, hφ_nc, _, hβ_ratio, c₁, hc₁, hwin⟩ :=
    blaschke_coeff_window_lower_bound IsDiscWeight.pos hSO hnotED
  have hφ : IsDiscSelfMap φ := hφ_nc.1
  have hmap : MapsToWeightedHardy β φ := hall φ hφ_nc
  let T := WeightedHardySpace.compositionCLM β hφ hmap
  let M : ℝ := ‖T‖
  obtain ⟨c_SO, _, hc_SO_pos, _, _, hSO_bd⟩ := hSO
  have hk_bound : ∀ k : ℕ, c₁ * c_SO * (2 : ℝ) ^ (k + 1) ≤ M ^ 2 := by
    intro k
    have hβ_mk_pos : 0 < β (m k) := IsDiscWeight.pos (m k)
    have hβ_nk_pos : 0 < β (n k) := IsDiscWeight.pos (n k)
    let f := WeightedHardySpace.monomial β (m k)
    have hupper : ‖T f‖ ^ 2 ≤ M ^ 2 * β (m k) := by
      have h1 : ‖T f‖ ≤ M * ‖f‖ := T.le_opNorm f
      rw [WeightedHardySpace.norm_monomial] at h1
      calc
        ‖T f‖ ^ 2 ≤ (M * Real.sqrt (β (m k))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M ^ 2 * β (m k) := by rw [mul_pow, Real.sq_sqrt hβ_mk_pos.le]
    have hcoeff_eq : ∀ j : ℕ, (T f).coeff j = taylorCoeffAtZero (fun z : ℂ ↦ φ z ^ m k) j :=
      fun j ↦ by
        dsimp [f, T]
        rw [WeightedHardySpace.coeff_compositionCLM_monomial, taylorCoeffAtZero_def]
    have hlower : c₁ * c_SO * (2 : ℝ) ^ (k + 1) * β (m k) ≤ ‖T f‖ ^ 2 := by
      rw [(T f).norm_sq_eq_tsum]
      have hsum_le : ∑ j ∈ Finset.Icc (n k) (2 * n k), ‖(T f).coeff j‖ ^ 2 * β j ≤
          ∑' j : ℕ, ‖(T f).coeff j‖ ^ 2 * β j :=
        (T f).summable_norm_sq_mul.sum_le_tsum _ fun j _ ↦
          mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg j)
      have hβ_win : ∀ j ∈ Finset.Icc (n k) (2 * n k), c_SO * β (n k) ≤ β j := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hlo : (n k : ℝ) / 2 ≤ (j : ℝ) := by
          linarith [(Nat.cast_le (α := ℝ)).mpr hj.1, Nat.cast_nonneg (α := ℝ) (n k)]
        have hhi : (j : ℝ) ≤ 2 * (n k : ℝ) := by exact_mod_cast hj.2
        exact (le_div_iff₀ hβ_nk_pos).mp (hSO_bd j (n k) hlo hhi).1
      calc
        c₁ * c_SO * (2 : ℝ) ^ (k + 1) * β (m k)
            ≤ c₁ * (c_SO * β (n k)) := by
              have h1 := mul_le_mul_of_nonneg_left (hβ_ratio k) (mul_nonneg hc₁.le hc_SO_pos.le)
              linarith
        _ ≤ (∑ j ∈ Finset.Icc (n k) (2 * n k),
              ‖taylorCoeffAtZero (fun z : ℂ ↦ φ z ^ m k) j‖ ^ 2) * (c_SO * β (n k)) :=
              mul_le_mul_of_nonneg_right (hwin k) (by positivity)
        _ = ∑ j ∈ Finset.Icc (n k) (2 * n k),
              ‖(T f).coeff j‖ ^ 2 * (c_SO * β (n k)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_eq j]
        _ ≤ ∑ j ∈ Finset.Icc (n k) (2 * n k), ‖(T f).coeff j‖ ^ 2 * β j :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hβ_win j hj) (sq_nonneg _)
        _ ≤ ∑' j : ℕ, ‖(T f).coeff j‖ ^ 2 * β j := hsum_le
    exact le_of_mul_le_mul_right (hlower.trans hupper) hβ_mk_pos
  have hc_prod_pos : 0 < c₁ * c_SO := mul_pos hc₁ hc_SO_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (M ^ 2 / (c₁ * c_SO))
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans (Nat.pow_lt_pow_right one_lt_two (by omega))
  have h1 : M ^ 2 < c₁ * c_SO * (k : ℝ) := ((div_lt_iff₀ hc_prod_pos).mp hk).trans_eq (mul_comm _ _)
  have h2 : c₁ * c_SO * (k : ℝ) < c₁ * c_SO * (2 : ℝ) ^ (k + 1) :=
    mul_lt_mul_of_pos_left hk_lt_pow hc_prod_pos
  linarith [hk_bound k]

/-- Necessity of essential decreasingness (disc self-map form): if every holomorphic self-map of
`Metric.ball (0 : ℂ) 1` induces a bounded composition operator on `WeightedHardySpace β`, then
`β` is essentially decreasing. -/
theorem isEssentiallyDecreasing_of_forall_mapsToWeightedHardy (β : ℕ → ℝ) [IsDiscWeight β]
    (hall : ∀ φ : ℂ → ℂ, IsDiscSelfMap φ → MapsToWeightedHardy β φ) :
    IsEssentiallyDecreasing β :=
  isEssentiallyDecreasing_of_forall_mapsToWeightedHardy_of_nonconstant β fun φ hφ ↦ hall φ hφ.1

/-- Necessity of essential decreasingness (bounded linear operator form): if every holomorphic disc
self-map induces a bounded linear composition operator on `WeightedHardySpace β`, then `β` is
essentially decreasing. -/
theorem isEssentiallyDecreasing_of_forall_exists_compositionCLM (β : ℕ → ℝ) [IsDiscWeight β]
    (hall : ∀ φ : ℂ → ℂ, IsDiscSelfMap φ →
      ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
        ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f (φ z)) :
    IsEssentiallyDecreasing β :=
  isEssentiallyDecreasing_of_forall_mapsToWeightedHardy β fun φ hφ ↦
    (WeightedHardySpace.mapsToWeightedHardy_iff_exists_clm β hφ).mpr (hall φ hφ)

/-! ### Section 4: Complete Characterization and Witnesses -/

/-- Sufficiency for boundedness of all composition operators: if `β` is an essentially decreasing
and slowly oscillating disc weight, then every holomorphic disc self-map induces a bounded
composition operator on `WeightedHardySpace β`. -/
theorem mapsToWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating {β : ℕ → ℝ}
    [IsDiscWeight β] (hED : IsEssentiallyDecreasing β) (hSO : IsSlowlyOscillating β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) : MapsToWeightedHardy β φ := by
  have hφ0_ball : φ 0 ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr hφ.norm_apply_zero_lt_one
  have haut : MapsToWeightedHardy β (discAutMap (φ 0)) :=
    mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO hφ0_ball
  have horig : MapsToWeightedHardy β (Complex.originFactor φ) :=
    hED.mapsToWeightedHardy_of_map_zero hφ.originFactor (Complex.originFactor_zero φ)
  exact (WeightedHardySpace.mapsToWeightedHardy_congr
    (fun _ hz ↦ (hφ.eq_discAutMap_originFactor hz).symm)).mp
    (WeightedHardySpace.mapsToWeightedHardy_comp hφ.originFactor.2 haut horig)

/-- Positive-sequence sufficiency for all composition operators without `[IsDiscWeight β]`
instance (since `IsSlowlyOscillating β` implies `IsDiscWeight β` for positive sequences). -/
theorem mapsToWeightedHardy_of_pos_of_isEssentiallyDecreasing_of_isSlowlyOscillating
    {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (hED : IsEssentiallyDecreasing β)
    (hSO : IsSlowlyOscillating β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    @MapsToWeightedHardy β (hSO.isDiscWeight hpos) φ := by
  let hdisc := hSO.isDiscWeight hpos
  exact @mapsToWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating β hdisc
    hED hSO φ hφ

/-- Four-way characterization of boundedness of all composition operators: for any disc weight
`β`, boundedness of all composition operators on `WeightedHardySpace β` (whether for all
nonconstant disc symbols, for all disc self-maps, or via bounded linear operators) is equivalent
to `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`. -/
theorem all_compositionCLM_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → MapsToWeightedHardy β φ,
       ∀ φ : ℂ → ℂ, IsDiscSelfMap φ → MapsToWeightedHardy β φ,
       ∀ φ : ℂ → ℂ, IsDiscSelfMap φ →
         ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
           ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f (φ z),
       IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β] := by
  tfae_have 1 → 4 := fun hall ↦
    ⟨isEssentiallyDecreasing_of_forall_mapsToWeightedHardy_of_nonconstant β hall,
      isSlowlyOscillating_of_forall_mapsToWeightedHardy_of_nonconstant β hall⟩
  tfae_have 4 → 2 := fun ⟨hED, hSO⟩ _ hφ ↦
    mapsToWeightedHardy_of_isEssentiallyDecreasing_of_isSlowlyOscillating hED hSO hφ
  tfae_have 2 → 1 := fun hall φ hφ ↦ hall φ hφ.1
  tfae_have 2 ↔ 3 := forall₂_congr fun φ hφ ↦
    WeightedHardySpace.mapsToWeightedHardy_iff_exists_clm β hφ
  tfae_finish

/-- Characterization over nonconstant disc symbols: every nonconstant disc symbol preserves
`WeightedHardySpace β` iff `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`. -/
theorem forall_mapsToWeightedHardy_of_nonconstant_iff (β : ℕ → ℝ) [IsDiscWeight β] :
    (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → MapsToWeightedHardy β φ) ↔
      IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β :=
  (all_compositionCLM_tfae β).out 1 4

/-- Characterization over all holomorphic disc self-maps: every holomorphic disc self-map preserves
`WeightedHardySpace β` iff `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`. -/
theorem forall_mapsToWeightedHardy_iff (β : ℕ → ℝ) [IsDiscWeight β] :
    (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → MapsToWeightedHardy β φ) ↔
      IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β :=
  (all_compositionCLM_tfae β).out 2 4

/-- Characterization via bounded linear composition operators: every holomorphic disc self-map
induces a continuous linear composition operator on `WeightedHardySpace β` iff
`IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`. -/
theorem forall_exists_compositionCLM_iff (β : ℕ → ℝ) [IsDiscWeight β] :
    (∀ φ : ℂ → ℂ, IsDiscSelfMap φ →
      ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
        ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f (φ z)) ↔
      IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β :=
  (all_compositionCLM_tfae β).out 3 4

/-- Positive-sequence characterization without pre-assumed `IsDiscWeight`: for
any positive sequence `β : ℕ → ℝ`, `β` is a disc weight for which all composition operators on
`H^2(β)` are bounded iff `IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β`. -/
theorem exists_isDiscWeight_forall_mapsToWeightedHardy_iff {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) :
    (∃ hdisc : IsDiscWeight β, ∀ φ : ℂ → ℂ, IsDiscSelfMap φ → @MapsToWeightedHardy β hdisc φ) ↔
      IsEssentiallyDecreasing β ∧ IsSlowlyOscillating β := by
  refine ⟨fun ⟨hdisc, hall⟩ ↦ (@forall_mapsToWeightedHardy_iff β hdisc).mp hall,
    fun ⟨hED, hSO⟩ ↦ ⟨hSO.isDiscWeight hpos, fun _ hφ ↦
      mapsToWeightedHardy_of_pos_of_isEssentiallyDecreasing_of_isSlowlyOscillating hpos hED hSO
        hφ⟩⟩

/-- Positive witness: on the classical Hardy space
`WeightedHardySpace hardyWeight`, the space is nontrivial, `hardyWeight` is both essentially
decreasing and slowly oscillating, and every holomorphic disc self-map induces a bounded
composition operator. -/
theorem hardyWeight_all_compositionCLM_witness :
    Nontrivial (WeightedHardySpace hardyWeight) ∧
      IsEssentiallyDecreasing hardyWeight ∧
      IsSlowlyOscillating hardyWeight ∧
      ∀ φ : ℂ → ℂ, IsDiscSelfMap φ → MapsToWeightedHardy hardyWeight φ := by
  have hED : IsEssentiallyDecreasing hardyWeight :=
    Antitone.isEssentiallyDecreasing fun _ _ _ ↦ le_rfl
  have hSO : IsSlowlyOscillating hardyWeight :=
    ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, fun m n _ _ ↦ by
      rw [hardyWeight_apply, hardyWeight_apply, div_self one_ne_zero]; norm_num⟩
  exact ⟨inferInstance, hED, hSO,
    (forall_mapsToWeightedHardy_iff hardyWeight).mpr ⟨hED, hSO⟩⟩

/-- Negative witness (Dirichlet space): on the Dirichlet space
`WeightedHardySpace dirichletWeight`, `dirichletWeight` is slowly oscillating (so all Möbius
automorphisms are bounded) but not essentially decreasing, hence not all nonconstant disc symbols
induce bounded composition operators. -/
theorem not_forall_mapsToWeightedHardy_dirichletWeight :
    IsSlowlyOscillating dirichletWeight ∧
      ¬ IsEssentiallyDecreasing dirichletWeight ∧
      ¬ (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → MapsToWeightedHardy dirichletWeight φ) := by
  have hnotED : ¬ IsEssentiallyDecreasing dirichletWeight := fun hED ↦ by
    obtain ⟨C, _, hle⟩ := hED
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h0 := hle (Nat.zero_le n)
    rw [dirichletWeight_apply, dirichletWeight_apply] at h0
    simp only [Nat.cast_zero, zero_add, mul_one] at h0
    linarith
  exact ⟨isSlowlyOscillating_dirichletWeight, hnotED, fun hall ↦
    hnotED ((forall_mapsToWeightedHardy_of_nonconstant_iff dirichletWeight).mp hall).1⟩

/-- Negative witness (dyadic oscillating weight): `dyadicOscillatingWeight` is a bounded, slowly
oscillating disc weight (so all Möbius automorphisms induce bounded composition operators on
`WeightedHardySpace dyadicOscillatingWeight`), yet it is not essentially decreasing, hence not
all nonconstant disc symbols induce bounded composition operators. -/
theorem not_forall_mapsToWeightedHardy_dyadicOscillatingWeight :
    let hdisc := dyadicOscillatingWeight_separates.1
    BddAbove (Set.range dyadicOscillatingWeight) ∧
      IsSlowlyOscillating dyadicOscillatingWeight ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 1,
        @MapsToWeightedHardy dyadicOscillatingWeight hdisc (discAutMap a)) ∧
      ¬ IsEssentiallyDecreasing dyadicOscillatingWeight ∧
      ¬ (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ →
        @MapsToWeightedHardy dyadicOscillatingWeight hdisc φ) := by
  intro hdisc
  obtain ⟨_, _, hbdd, hSO, hnotED⟩ := dyadicOscillatingWeight_separates
  exact ⟨hbdd, hSO, fun _ ha ↦ @mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating
    dyadicOscillatingWeight hdisc hSO _ ha, hnotED, fun hall ↦
    hnotED ((@forall_mapsToWeightedHardy_of_nonconstant_iff dyadicOscillatingWeight hdisc).mp
      hall).1⟩

/-- Negative witness (factorial-step weight): `factorialStepWeight 1` is an antitone (essentially
decreasing) disc weight with polynomial decay (so all origin-fixing symbols induce bounded
composition operators), yet it is not slowly oscillating, hence not all nonconstant disc symbols
induce bounded composition operators. -/
theorem not_forall_mapsToWeightedHardy_factorialStepWeight_one :
    let hdisc := (factorialStepWeight_separates zero_lt_one).1
    IsEssentiallyDecreasing (factorialStepWeight 1) ∧
      ¬ IsSlowlyOscillating (factorialStepWeight 1) ∧
      ¬ (∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ →
        @MapsToWeightedHardy (factorialStepWeight 1) hdisc φ) := by
  intro hdisc
  obtain ⟨_, _, hED, _, _, hnotSO⟩ := factorialStepWeight_separates zero_lt_one
  exact ⟨hED, hnotSO, fun hall ↦
    hnotSO ((@forall_mapsToWeightedHardy_of_nonconstant_iff (factorialStepWeight 1) hdisc).mp
      hall).2⟩

end Papers.arxiv_2312_03482

end
