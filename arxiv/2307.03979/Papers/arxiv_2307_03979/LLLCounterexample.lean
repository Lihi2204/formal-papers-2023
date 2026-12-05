module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_03979.LatticeBallBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Concrete Counterexample to Section 3 Line 376 and Equation (3.4)

This module constructs an explicit `7`-dimensional lower-triangular integer lattice basis `B7`
(`lllCounterexampleBasis`) that is `3/4`-LLL-reduced and satisfies Hypothesis (2)
(`s(L) > (1/2) * det(L)^(1/7)`), while strictly violating both `main.tex:376`
(`4 ‖b_i*‖^2 ≥ 2 ‖b_{i-1}*‖^2 ≥ ‖b_{i-1}‖^2 ≥ s(L)^2`) and Equation (3.4) (`main.tex:379-380`,
`(1/4) * det(L)^(1/(n+1)) ≤ ‖b_i*‖`) at index `5`.

## Main definitions

* `Papers.arxiv_2307_03979.lllCounterexampleBasis`: the concrete `7 × 7` lower-triangular
  integer basis `B7`.

## Main results

* `Papers.arxiv_2307_03979.lll_line_376_and_eq_3_4_counterexample`: simultaneous disproof of
  `main.tex:376` and Equation (3.4) (`main.tex:379-380`) under `3/4`-LLL reduction and
  Hypothesis (2).
-/

public section

namespace Papers.arxiv_2307_03979

open Cslib.Algorithms.LatticeReduction InnerProductSpace
open scoped Matrix

/-- Lower-triangular `7 × 7` integer basis `B7` that is `3/4`-LLL-reduced, satisfies the
shortest-vector hypothesis `s(L) > (1/2) * det(L)^(1/7)` (`s(L) = √608 > 24.003`), and violates
both `main.tex:376` (`4 ‖b_5*‖^2 = 576 < 608 = s(L)^2` and `2 ‖b_5*‖^2 = 288 < 1738 = ‖b_5‖^2`)
and Equation (3.4) (`‖b_5*‖ = 12 < 12.0014 < (1/4) det(L)^(1/7)`). -/
def lllCounterexampleBasis : Vector (Vector ℤ 7) 7 :=
  #v[
    #v[56,   0,   0,   0,  0,  0,    0],
    #v[-28, 40,   0,   0,  0,  0,    0],
    #v[-28, 20,  30,   0,  0,  0,    0],
    #v[28, -20, -15,  22,  0,  0,    0],
    #v[28,   0,   0, -11, 16,  0,    0],
    #v[28, -20,  15,  11,  8, 12,    0],
    #v[0,    0,   0,   0,  0,  0, 2070]
  ]

private theorem b7_low_zero : ∀ a b : Fin 7, a < b → lllCounterexampleBasis[a][b] = 0 := by
  decide

private theorem b7_diag_ne_zero : ∀ a : Fin 7, lllCounterexampleBasis[a][a] ≠ 0 := by
  decide

private theorem b7_size_le :
    ∀ a b : Fin 7, b < a → 2 * |lllCounterexampleBasis[a][b]| ≤ |lllCounterexampleBasis[b][b]| := by
  decide

private theorem b7_lovasz_le :
    ∀ a b : Fin 7, b.val = a.val + 1 →
      3 * lllCounterexampleBasis[a][a] ^ 2 ≤
        4 * lllCounterexampleBasis[b][b] ^ 2 + 4 * lllCounterexampleBasis[b][a] ^ 2 := by
  decide

private theorem linearIndependent_lowerTriangular {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hlow : ∀ i j : Fin m, i < j → (b i).ofLp j = 0)
    (hdiag : ∀ i : Fin m, (b i).ofLp i ≠ 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∀ k : ℕ, ∀ i : Fin m, m - 1 - i.val < k → g i = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hlt : m - 1 - i.val < k
      · exact ih i hlt
      · have hcoord := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp) hg) i
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
        have hsingle : ∑ j : Fin m, g j * (b j).ofLp i = g i * (b i).ofLp i := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rcases lt_or_gt_of_ne hji with hjlt | hjgt
            · rw [hlow j i hjlt, mul_zero]
            · have hgj : g j = 0 := ih j (by
                have : i.val < j.val := hjgt
                omega)
              rw [hgj, zero_mul]
          · intro hi'
            exact (hi' (Finset.mem_univ i)).elim
        rw [hsingle] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_right (hdiag i)
  intro i
  exact hzero m i (by omega)

private theorem gramSchmidt_lowerTriangular {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hlow : ∀ i j : Fin m, i < j → (b i).ofLp j = 0)
    (hdiag : ∀ i : Fin m, (b i).ofLp i ≠ 0) :
    ∀ i : Fin m, gramSchmidt ℝ b i = (b i).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  have hrec : ∀ k : ℕ, ∀ i : Fin m, i.val < k →
      gramSchmidt ℝ b i = (b i).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [gramSchmidt_def]
      have hcoeff : ∀ j : Fin m, j < i →
          (ℝ ∙ gramSchmidt ℝ b j).starProjection (b i) =
            (b i).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        intro j hj
        have hj_eq := ih j (by
          have : j.val < i.val := hj
          omega)
        rw [Submodule.starProjection_singleton, hj_eq]
        have hinner : inner ℝ ((b j).ofLp j • EuclideanSpace.single j (1 : ℝ)) (b i) =
            (b j).ofLp j * (b i).ofLp j := by
          rw [inner_smul_left, EuclideanSpace.inner_single_left]
          simp
        have hnorm : ‖(b j).ofLp j • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
            ((b j).ofLp j) ^ 2 := by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        rw [hinner, hnorm, smul_smul]
        congr 1
        have hne : (b j).ofLp j ≠ 0 := hdiag j
        field_simp
      have hsum : ∑ j ∈ Finset.Iio i, (ℝ ∙ gramSchmidt ℝ b j).starProjection (b i) =
          ∑ j ∈ Finset.Iio i, (b i).ofLp j • EuclideanSpace.single j (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => hcoeff j (Finset.mem_Iio.mp hj)
      rw [hsum]
      ext l
      simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      by_cases hli : l < i
      · have hsingle :
            ∑ j ∈ Finset.Iio i, (b i).ofLp j * (if l = j then (1 : ℝ) else 0) = (b i).ofLp l := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro j _ hjl
            simp [hjl.symm]
          · intro hl
            exact (hl (Finset.mem_Iio.mpr hli)).elim
        rw [hsingle]
        simp only [hli.ne, ↓reduceIte]
        ring
      · have hsum0 :
            ∑ j ∈ Finset.Iio i, (b i).ofLp j * (if l = j then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : l ≠ j := fun h => hli (h ▸ Finset.mem_Iio.mp hj)
          simp [hne]
        rw [hsum0, sub_zero]
        by_cases hleq : l = i
        · subst hleq
          simp
        · have hil : i < l := lt_of_le_of_ne (not_lt.mp hli) (Ne.symm hleq)
          rw [hlow i l hil]
          simp only [hleq, ↓reduceIte, mul_zero]
  intro i
  exact hrec m i i.isLt

private theorem gramSchmidtCoeff_lowerTriangular {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hlow : ∀ i j : Fin m, i < j → (b i).ofLp j = 0)
    (hdiag : ∀ i : Fin m, (b i).ofLp i ≠ 0) {i j : Fin m} :
    gramSchmidtCoeff ℝ b i j = (b i).ofLp j / (b j).ofLp j := by
  rw [gramSchmidtCoeff, gramSchmidt_lowerTriangular b hlow hdiag j]
  have hinner : inner ℝ ((b j).ofLp j • EuclideanSpace.single j (1 : ℝ)) (b i) =
      (b j).ofLp j * (b i).ofLp j := by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hnorm : ‖(b j).ofLp j • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = ((b j).ofLp j) ^ 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hinner, hnorm]
  have hne : (b j).ofLp j ≠ 0 := hdiag j
  field_simp

private theorem b7_short_vector_nonneg_c5 (c0 c1 c2 c3 c4 c5 : ℤ) (hc5_nn : 0 ≤ c5)
    (hlt :
      (56 * c0 - 28 * c1 - 28 * c2 + 28 * c3 + 28 * c4 + 28 * c5) ^ 2 +
      (40 * c1 + 20 * c2 - 20 * c3 - 20 * c5) ^ 2 +
      (30 * c2 - 15 * c3 + 15 * c5) ^ 2 +
      (22 * c3 - 11 * c4 + 11 * c5) ^ 2 +
      (16 * c4 + 8 * c5) ^ 2 +
      (12 * c5) ^ 2 < 608) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
  have hsum :
      784 * (2 * c0 - c1 - c2 + c3 + c4 + c5) ^ 2 +
      400 * (2 * c1 + c2 - c3 - c5) ^ 2 +
      225 * (2 * c2 - c3 + c5) ^ 2 +
      121 * (2 * c3 - c4 + c5) ^ 2 +
      64 * (2 * c4 + c5) ^ 2 +
      144 * c5 ^ 2 < 608 := by
    linarith
  clear hlt
  have hk0 : 2 * c0 - c1 - c2 + c3 + c4 + c5 = 0 := by nlinarith
  have hc5_le : c5 ≤ 2 := by nlinarith
  interval_cases c5
  · have hc4_lo : -1 ≤ c4 := by nlinarith
    have hc4_hi : c4 ≤ 1 := by nlinarith
    interval_cases c4
    · have hk1 : 2 * c1 + c2 - c3 = 0 := by nlinarith
      have hk3_lo : -1 ≤ 2 * c3 + 1 := by nlinarith
      have hk3_hi : 2 * c3 + 1 ≤ 1 := by nlinarith
      have hc3_lo : -1 ≤ c3 := by omega
      have hc3_hi : c3 ≤ 0 := by omega
      interval_cases c3
      · have hk2_lo : -1 ≤ 2 * c2 + 1 := by nlinarith
        have hk2_hi : 2 * c2 + 1 ≤ 1 := by nlinarith
        have hc2_lo : -1 ≤ c2 := by omega
        have hc2_hi : c2 ≤ 0 := by omega
        interval_cases c2 <;> omega
      · have hk2_lo : -1 ≤ 2 * c2 := by nlinarith
        have hk2_hi : 2 * c2 ≤ 1 := by nlinarith
        omega
    · have hc3_lo : -1 ≤ c3 := by nlinarith
      have hc3_hi : c3 ≤ 1 := by nlinarith
      interval_cases c3
      · have hk2 : 2 * c2 + 1 = 0 := by nlinarith
        omega
      · have hc2 : c2 = 0 := by nlinarith
        have hc1 : c1 = 0 := by nlinarith
        omega
      · have hk2 : 2 * c2 - 1 = 0 := by nlinarith
        omega
    · have hk1 : 2 * c1 + c2 - c3 = 0 := by nlinarith
      have hk3_lo : -1 ≤ 2 * c3 - 1 := by nlinarith
      have hk3_hi : 2 * c3 - 1 ≤ 1 := by nlinarith
      have hc3_lo : 0 ≤ c3 := by omega
      have hc3_hi : c3 ≤ 1 := by omega
      interval_cases c3
      · have hk2_lo : -1 ≤ 2 * c2 := by nlinarith
        have hk2_hi : 2 * c2 ≤ 1 := by nlinarith
        omega
      · have hk2_lo : -1 ≤ 2 * c2 - 1 := by nlinarith
        have hk2_hi : 2 * c2 - 1 ≤ 1 := by nlinarith
        have hc2_lo : 0 ≤ c2 := by omega
        have hc2_hi : c2 ≤ 1 := by omega
        interval_cases c2 <;> omega
  · have hk4_lo : -2 ≤ 2 * c4 + 1 := by nlinarith
    have hk4_hi : 2 * c4 + 1 ≤ 2 := by nlinarith
    have hc4_lo : -1 ≤ c4 := by omega
    have hc4_hi : c4 ≤ 0 := by omega
    interval_cases c4
    · have hk1 : 2 * c1 + c2 - c3 - 1 = 0 := by nlinarith
      have hk3_lo : -1 ≤ 2 * c3 + 2 := by nlinarith
      have hk3_hi : 2 * c3 + 2 ≤ 1 := by nlinarith
      have hc3 : c3 = -1 := by omega
      subst hc3
      have hk2_lo : -1 ≤ 2 * c2 + 2 := by nlinarith
      have hk2_hi : 2 * c2 + 2 ≤ 1 := by nlinarith
      omega
    · have hk1 : 2 * c1 + c2 - c3 - 1 = 0 := by nlinarith
      have hk3_lo : -1 ≤ 2 * c3 + 1 := by nlinarith
      have hk3_hi : 2 * c3 + 1 ≤ 1 := by nlinarith
      have hc3_lo : -1 ≤ c3 := by omega
      have hc3_hi : c3 ≤ 0 := by omega
      interval_cases c3
      · have hk2_lo : -1 ≤ 2 * c2 + 2 := by nlinarith
        have hk2_hi : 2 * c2 + 2 ≤ 1 := by nlinarith
        omega
      · have hk2_lo : -1 ≤ 2 * c2 + 1 := by nlinarith
        have hk2_hi : 2 * c2 + 1 ≤ 1 := by nlinarith
        have hc2_lo : -1 ≤ c2 := by omega
        have hc2_hi : c2 ≤ 0 := by omega
        interval_cases c2 <;> omega
  · have hrem : 64 * (2 * c4 + 2) ^ 2 + 121 * (2 * c3 - c4 + 2) ^ 2 < 32 := by
      linarith [sq_nonneg (2 * c0 - c1 - c2 + c3 + c4 + 2),
        sq_nonneg (2 * c1 + c2 - c3 - 2), sq_nonneg (2 * c2 - c3 + 2)]
    clear hsum
    have hk4_sq : (2 * c4 + 2) ^ 2 < 1 := by
      linarith [sq_nonneg (2 * c3 - c4 + 2)]
    have hk3_sq : (2 * c3 - c4 + 2) ^ 2 < 1 := by
      linarith [sq_nonneg (2 * c4 + 2)]
    have hk4 : 2 * c4 + 2 = 0 := by nlinarith
    have hk3 : 2 * c3 - c4 + 2 = 0 := by nlinarith
    omega

private theorem b7_short_vector_eq_zero (c0 c1 c2 c3 c4 c5 : ℤ)
    (hlt :
      (56 * c0 - 28 * c1 - 28 * c2 + 28 * c3 + 28 * c4 + 28 * c5) ^ 2 +
      (40 * c1 + 20 * c2 - 20 * c3 - 20 * c5) ^ 2 +
      (30 * c2 - 15 * c3 + 15 * c5) ^ 2 +
      (22 * c3 - 11 * c4 + 11 * c5) ^ 2 +
      (16 * c4 + 8 * c5) ^ 2 +
      (12 * c5) ^ 2 < 608) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
  by_cases hnn : 0 ≤ c5
  · exact b7_short_vector_nonneg_c5 c0 c1 c2 c3 c4 c5 hnn hlt
  · have hneg :
        (56 * (-c0) - 28 * (-c1) - 28 * (-c2) + 28 * (-c3) + 28 * (-c4) + 28 * (-c5)) ^ 2 +
        (40 * (-c1) + 20 * (-c2) - 20 * (-c3) - 20 * (-c5)) ^ 2 +
        (30 * (-c2) - 15 * (-c3) + 15 * (-c5)) ^ 2 +
        (22 * (-c3) - 11 * (-c4) + 11 * (-c5)) ^ 2 +
        (16 * (-c4) + 8 * (-c5)) ^ 2 +
        (12 * (-c5)) ^ 2 < 608 := by
      convert hlt using 1
      ring
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
      b7_short_vector_nonneg_c5 (-c0) (-c1) (-c2) (-c3) (-c4) (-c5) (by omega) hneg
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Disproof of both `main.tex:376` (`4 ‖b_i*‖^2 ≥ 2 ‖b_{i-1}*‖^2 ≥ ‖b_{i-1}‖^2 ≥ s(L)^2`) and
Equation (3.4) (`main.tex:379-380`, `(1/4) det(L)^(1/(n+1)) ≤ ‖b_i*‖`): `lllCounterexampleBasis`
spans a full-rank `7`-dimensional lattice `L` with `3/4`-LLL-reduced basis whose shortest vector
satisfies `s(L) > (1/2) det(L)^(1/7)`, yet at index `5` both `main.tex:376` and Equation (3.4)
fail strictly. -/
theorem lll_line_376_and_eq_3_4_counterexample :
    let B := lllCounterexampleBasis
    let L := Submodule.span ℤ (Set.range (realRows B))
    LinearIndependent ℝ (realRows B) ∧
    IsReduced (3 / 4) (realRows B) ∧
    (∃ (_ : DiscreteTopology L),
      ZLattice.covolume L = 587575296000 ∧
      (1 / 2 : ℝ) * (ZLattice.covolume L) ^ ((1 : ℝ) / 7) < ZLattice.minimum L ∧
      2 * ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ ^ 2 <
        ‖realRows B ⟨5, by omega⟩‖ ^ 2 ∧
      4 * ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ ^ 2 < ZLattice.minimum L ^ 2 ∧
      ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ <
        (1 / 4 : ℝ) * (ZLattice.covolume L) ^ ((1 : ℝ) / 7)) := by
  intro B L
  have hreal : ∀ i j : Fin 7, (realRows B i).ofLp j = (rows B i j : ℝ) := by
    intro i j
    rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply]
    norm_cast
  have hlow : ∀ i j : Fin 7, i < j → (realRows B i).ofLp j = 0 := by
    intro i j hij
    rw [hreal, rows_apply]
    change (lllCounterexampleBasis[i][j] : ℝ) = 0
    rw [b7_low_zero i j hij, Int.cast_zero]
  have hdiag : ∀ i : Fin 7, (realRows B i).ofLp i ≠ 0 := by
    intro i
    rw [hreal, rows_apply]
    exact_mod_cast b7_diag_ne_zero i
  have hli : LinearIndependent ℝ (realRows B) :=
    linearIndependent_lowerTriangular (realRows B) hlow hdiag
  have hgs : ∀ i : Fin 7,
      gramSchmidt ℝ (realRows B) i = (realRows B i).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
    gramSchmidt_lowerTriangular (realRows B) hlow hdiag
  have hgs_norm : ∀ i : Fin 7, ‖gramSchmidt ℝ (realRows B) i‖ = |(realRows B i).ofLp i| := by
    intro i
    rw [hgs i, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have hcoeff : ∀ i j : Fin 7,
      gramSchmidtCoeff ℝ (realRows B) i j = (realRows B i).ofLp j / (realRows B j).ofLp j :=
    fun _ _ => gramSchmidtCoeff_lowerTriangular (realRows B) hlow hdiag
  have hred : IsReduced (3 / 4) (realRows B) := by
    refine ⟨?_, ?_⟩
    · intro i j hji
      rw [hcoeff i j, hreal, hreal, abs_div]
      have hpos : (0 : ℝ) < |(rows B j j : ℝ)| := by
        have hne : (rows B j j : ℝ) ≠ 0 := by simpa only [hreal] using hdiag j
        exact abs_pos.mpr hne
      rw [div_le_iff₀ hpos]
      have hint : 2 * |rows B i j| ≤ |rows B j j| := by
        rw [rows_apply, rows_apply]
        exact b7_size_le i j hji
      have hreal_le : (2 : ℝ) * |(rows B i j : ℝ)| ≤ |(rows B j j : ℝ)| := by
        exact_mod_cast hint
      linarith
    · intro i j hij
      unfold ExchangeCondAt
      have hlt : i < j := Fin.lt_def.mpr (by omega)
      rw [norm_sq_gramSchmidt_add_smul (realRows B) hlt, hgs_norm i, hgs_norm j, hcoeff j i,
        hreal, hreal, hreal, sq_abs, sq_abs]
      have hne : (rows B i i : ℝ) ≠ 0 := by simpa only [hreal] using hdiag i
      have hcancel :
          ((rows B j i : ℝ) / (rows B i i : ℝ)) ^ 2 * (rows B i i : ℝ) ^ 2 =
            (rows B j i : ℝ) ^ 2 := by
        field_simp
      rw [hcancel]
      have hint : 3 * (rows B i i) ^ 2 ≤ 4 * (rows B j j) ^ 2 + 4 * (rows B j i) ^ 2 := by
        rw [rows_apply, rows_apply, rows_apply]
        exact b7_lovasz_le i j hij
      have hreal_le :
          (3 : ℝ) * (rows B i i : ℝ) ^ 2 ≤
            4 * (rows B j j : ℝ) ^ 2 + 4 * (rows B j i : ℝ) ^ 2 := by
        exact_mod_cast hint
      linarith
  let b : Module.Basis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hb_coe : ⇑b = realRows B := by
    ext i j
    simp [b]
  have hL_eq : L = Submodule.span ℤ (Set.range b) := by
    rw [hb_coe]
  have hdisc : DiscreteTopology L := by
    rw [hL_eq]
    infer_instance
  have : DiscreteTopology L := hdisc
  have : IsZLattice ℝ L := ⟨by rw [hL_eq]; exact ZSpan.span_top b⟩
  have hcov : ZLattice.covolume L = 587575296000 := by
    have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det :=
      ZLattice.covolume_span_sq_eq_det_gram b
    let M : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => (b i).ofLp j
    have hgram : Matrix.gram ℝ b = M * Mᵀ := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
    have hMlow : M.IsLowerTriangular := by
      intro i j hij
      change (b i).ofLp j = 0
      rw [hb_coe]
      exact hlow i j hij
    have hdetM : M.det = 587575296000 := by
      rw [Matrix.det_of_isLowerTriangular M hMlow]
      simp only [Fin.prod_univ_seven, M, Matrix.of_apply, hb_coe, hreal]
      norm_num [B, lllCounterexampleBasis, rows_apply]
    have hcov_sq : ZLattice.covolume L ^ 2 = (587575296000 : ℝ) ^ 2 := by
      have hdet_eq : (Matrix.gram ℝ b).det = (587575296000 : ℝ) ^ 2 := by
        rw [hgram, Matrix.det_mul, Matrix.det_transpose, hdetM, sq]
      simpa only [hL_eq] using hsq.trans hdet_eq
    have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L MeasureTheory.volume
    nlinarith
  have hmin_ge : Real.sqrt 608 ≤ ZLattice.minimum L := by
    rw [ZLattice.le_minimum_iff (lattice_ne_bot_of_isZLattice L)]
    intro x hxL hx0
    dsimp only [L] at hxL
    rw [span_realRows, Submodule.mem_map] at hxL
    obtain ⟨v, hv, rfl⟩ := hxL
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have hcoord0 : (∑ i, c i • rows B i) 0 =
        56 * c 0 - 28 * c 1 - 28 * c 2 + 28 * c 3 + 28 * c 4 + 28 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 56 + c 1 * (-28) + c 2 * (-28) + c 3 * 28 + c 4 * 28 + c 5 * 28 + c 6 * 0 = _
      ring
    have hcoord1 : (∑ i, c i • rows B i) 1 = 40 * c 1 + 20 * c 2 - 20 * c 3 - 20 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 40 + c 2 * 20 + c 3 * (-20) + c 4 * 0 + c 5 * (-20) + c 6 * 0 = _
      ring
    have hcoord2 : (∑ i, c i • rows B i) 2 = 30 * c 2 - 15 * c 3 + 15 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 0 + c 2 * 30 + c 3 * (-15) + c 4 * 0 + c 5 * 15 + c 6 * 0 = _
      ring
    have hcoord3 : (∑ i, c i • rows B i) 3 = 22 * c 3 - 11 * c 4 + 11 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 22 + c 4 * (-11) + c 5 * 11 + c 6 * 0 = _
      ring
    have hcoord4 : (∑ i, c i • rows B i) 4 = 16 * c 4 + 8 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 16 + c 5 * 8 + c 6 * 0 = _
      ring
    have hcoord5 : (∑ i, c i • rows B i) 5 = 12 * c 5 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 12 + c 6 * 0 = _
      ring
    have hcoord6 : (∑ i, c i • rows B i) 6 = 2070 * c 6 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, rows_apply]
      change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 + c 6 * 2070 = _
      ring
    have hnorm_sq : ‖intToEuclidean (∑ i, c i • rows B i)‖ ^ 2 =
        (((56 * c 0 - 28 * c 1 - 28 * c 2 + 28 * c 3 + 28 * c 4 + 28 * c 5) ^ 2 +
          (40 * c 1 + 20 * c 2 - 20 * c 3 - 20 * c 5) ^ 2 +
          (30 * c 2 - 15 * c 3 + 15 * c 5) ^ 2 +
          (22 * c 3 - 11 * c 4 + 11 * c 5) ^ 2 +
          (16 * c 4 + 8 * c 5) ^ 2 +
          (12 * c 5) ^ 2 +
          (2070 * c 6) ^ 2 : ℤ) : ℝ) := by
      rw [norm_sq_intToEuclidean]
      congr 1
      rw [dotProduct, Fin.sum_univ_seven]
      rw [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4, hcoord5, hcoord6]
      ring
    have hge608 : (608 : ℤ) ≤
        (56 * c 0 - 28 * c 1 - 28 * c 2 + 28 * c 3 + 28 * c 4 + 28 * c 5) ^ 2 +
        (40 * c 1 + 20 * c 2 - 20 * c 3 - 20 * c 5) ^ 2 +
        (30 * c 2 - 15 * c 3 + 15 * c 5) ^ 2 +
        (22 * c 3 - 11 * c 4 + 11 * c 5) ^ 2 +
        (16 * c 4 + 8 * c 5) ^ 2 +
        (12 * c 5) ^ 2 +
        (2070 * c 6) ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hc6_sq : (2070 * c 6) ^ 2 < 608 := by
        linarith [
          sq_nonneg (56 * c 0 - 28 * c 1 - 28 * c 2 + 28 * c 3 + 28 * c 4 + 28 * c 5),
          sq_nonneg (40 * c 1 + 20 * c 2 - 20 * c 3 - 20 * c 5),
          sq_nonneg (30 * c 2 - 15 * c 3 + 15 * c 5),
          sq_nonneg (22 * c 3 - 11 * c 4 + 11 * c 5),
          sq_nonneg (16 * c 4 + 8 * c 5),
          sq_nonneg (12 * c 5)]
      have hc6 : c 6 = 0 := by nlinarith [hc6_sq]
      rw [hc6] at hlt
      have hlt6 :
          (56 * c 0 - 28 * c 1 - 28 * c 2 + 28 * c 3 + 28 * c 4 + 28 * c 5) ^ 2 +
          (40 * c 1 + 20 * c 2 - 20 * c 3 - 20 * c 5) ^ 2 +
          (30 * c 2 - 15 * c 3 + 15 * c 5) ^ 2 +
          (22 * c 3 - 11 * c 4 + 11 * c 5) ^ 2 +
          (16 * c 4 + 8 * c 5) ^ 2 +
          (12 * c 5) ^ 2 < 608 := by linarith
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := b7_short_vector_eq_zero _ _ _ _ _ _ hlt6
      have hc_zero : ∀ i : Fin 7, c i = 0 := by
        intro i
        fin_cases i <;> assumption
      have hsum0 : ∑ i, c i • rows B i = 0 := by
        simp [hc_zero]
      exact hx0 (by rw [hsum0, map_zero])
    have hge_real : (608 : ℝ) ≤ ‖intToEuclidean (∑ i, c i • rows B i)‖ ^ 2 := by
      rw [hnorm_sq]
      exact_mod_cast hge608
    have hsqrt_sq : Real.sqrt 608 ^ 2 = 608 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 608, norm_nonneg (intToEuclidean (∑ i, c i • rows B i))]
  have hgs5 : ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ = 12 := by
    rw [hgs_norm, hreal]
    norm_num [B, lllCounterexampleBasis, rows_apply]
  have hb5_sq : ‖realRows B ⟨5, by omega⟩‖ ^ 2 = 1738 := by
    rw [norm_sq_realRows]
    simp [dotProduct, Fin.sum_univ_seven, B, lllCounterexampleBasis, rows_apply]
  have hmin_hyp : (1 / 2 : ℝ) * (ZLattice.covolume L) ^ ((1 : ℝ) / 7) < ZLattice.minimum L := by
    rw [hcov]
    have hlt_sqrt : (1 / 2 : ℝ) * (587575296000 : ℝ) ^ ((1 : ℝ) / 7) < Real.sqrt 608 := by
      have hlhs_nonneg : 0 ≤ (1 / 2 : ℝ) * (587575296000 : ℝ) ^ ((1 : ℝ) / 7) := by positivity
      have h14 : ((1 / 2 : ℝ) * (587575296000 : ℝ) ^ ((1 : ℝ) / 7)) ^ 14 <
          (Real.sqrt 608) ^ 14 := by
        have hpow_l : ((587575296000 : ℝ) ^ ((1 : ℝ) / 7)) ^ 14 = (587575296000 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hpow_r : (Real.sqrt 608) ^ 14 = (608 : ℝ) ^ 7 := by
          have : (14 : ℕ) = 2 * 7 := by norm_num
          rw [this, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [mul_pow, hpow_l, hpow_r]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 14 (Real.sqrt_nonneg 608) h14
    exact lt_of_lt_of_le hlt_sqrt hmin_ge
  have hfail_eq34 :
      ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ <
        (1 / 4 : ℝ) * (ZLattice.covolume L) ^ ((1 : ℝ) / 7) := by
    rw [hgs5, hcov]
    have h7 : (12 : ℝ) ^ 7 < ((1 / 4 : ℝ) * (587575296000 : ℝ) ^ ((1 : ℝ) / 7)) ^ 7 := by
      have hpow_r : ((587575296000 : ℝ) ^ ((1 : ℝ) / 7)) ^ 7 = 587575296000 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, hpow_r]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 7 (by positivity) h7
  have hfail_4 : 4 * ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ ^ 2 < ZLattice.minimum L ^ 2 := by
    rw [hgs5]
    have hsq_ge : (608 : ℝ) ≤ ZLattice.minimum L ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 608) hmin_ge 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hfail_2 :
      2 * ‖gramSchmidt ℝ (realRows B) ⟨5, by omega⟩‖ ^ 2 < ‖realRows B ⟨5, by omega⟩‖ ^ 2 := by
    rw [hgs5, hb5_sq]
    norm_num
  exact ⟨hli, hred, hdisc, hcov, hmin_hyp, hfail_2, hfail_4, hfail_eq34⟩

end Papers.arxiv_2307_03979
