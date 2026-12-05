module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.ConeVPV
public import Papers.arxiv_2309_16094.HessenbergExp
public import Papers.arxiv_2309_16094.HyperquadrantStudies
public import Papers.arxiv_2309_16094.VectorPartitions
public import Papers.arxiv_2309_16094.TwoLineGrids
public import Papers.arxiv_2309_16094.SequencesAlphaBeta
public import Papers.arxiv_2309_16094.AnalyticProductsRight
public import Papers.arxiv_2309_16094.PyramidDiagrams
public import Papers.arxiv_2309_16094.ErrataAnalytic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2309_16094.AnalyticProductsPos
import Papers.arxiv_2309_16094.UpperVPV

/-!
# Verified Errata Counterexamples and Repaired Counterparts

This module (together with re-exported `ErrataAnalytic`) formalizes compiling counterexamples on
genuine mathematical carriers for every verified discrepancy in Geoffrey B. Campbell's *Visible
Point Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`), in Lean with
standard Lean axioms:

1. **Section 1 (`\eqref{21.21i}`–`\eqref{21.23i}`)**: `errata_21_21i_discrepancy`–
   `errata_21_23i_discrepancy`, `errata_sec1_binomial_constant_term`.
2. **Section 2 (`\eqref{21.28i}`–`\eqref{21.29i}` & `z ≤ 15` 2-line grids)**:
   `errata_21_28i_at_zero`, `errata_21_29i_discrepancy`, `errata_twoLine2D_unres_7_14`,
   `errata_twoLine2D_distinct_grid_and_examples`.
3. **Sections 3 & 6 (`α(k)`, `β(k)`, `\eqref{21.06}`, `z = 1/2`)**: `errata_alpha_24_gcd`,
   `errata_alpha_34_dvd_23`, `errata_21_06_printed_exponent`, `errata_beta_9`,
   `errata_sec3_half_z_poly`.
4. **Section 4 (`\eqref{21.09a}`, `\eqref{21.12}` `z^3` block)**: `errata_21_09a_diagram`,
   `errata_sec4_21_12_longhand_z3`.
5. **Section 5 (`\eqref{21.13}`, `\eqref{21.15}`–`\eqref{21.16a}`)**: `errata_21_13_strict_vs_le`,
   `errata_21_15_zero_coord`, `errata_posStrict3D_4D_printed_domain`.
6. **Sections 6–8 & principal-branch `cpow` (`Errata` + `ErrataAnalytic`)**:
   `errata_right_zero_axis`, `errata_right2D_half_discrepancies`, `errata_right2D_y2_diverge`,
   `errata_right2D_y_one_limits`, `errata_right2D_a1_b0`, `errata_right_convergence_domain`,
   `errata_right3D_printed_domain`, `errata_right4D_cor_printed_domain`, `errata_right4D_det_z1`,
   `errata_21_09ra_diagram`, `errata_posNonnegStrict4D_5D_principal_cpow`,
   `errata_right_principal_cpow_2D_3D_4D`.
7. **Section 9 (Studies 1–3)**: `errata_study1_index_bound`, `errata_study2_index_bound`,
   `errata_study3_claims`.
-/

public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat PowerSeries Real Topology

/-! ### 1. Section 1 Repaired Binomial Products -/

/-- Counterexample to the printed 2D binomial expansion (`+1/b` vs `-1/b`): at `y = 0`, the `z^2`
coefficient of any finite printed product containing `(0, 1)` is `0`, whereas the Campbell
exponential series gives `1`. -/
theorem errata_21_21i_discrepancy
    (s : Finset {v : Fin 2 → ℕ // v ∈ PosNonnegStrictPyramid 1 ∧ IsNatVPV v})
    (hs : axisUnitVPV 1 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 1 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 1 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 1))) = 1 :=
  printed21_21i_discrepancy s hs

/-- Counterexample to the printed 3D binomial expansion (`+1/c` vs `-1/c`) at `z^2`. -/
theorem errata_21_22i_discrepancy
    (s : Finset {v : Fin 3 → ℕ // v ∈ PosNonnegStrictPyramid 2 ∧ IsNatVPV v})
    (hs : axisUnitVPV 2 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 2 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 2 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 2))) = 1 :=
  printed21_22i_discrepancy s hs

/-- Counterexample to the printed 4D binomial expansion (`+1/d` vs `-1/d`) at `z^2`. -/
theorem errata_21_23i_discrepancy
    (s : Finset {v : Fin 4 → ℕ // v ∈ PosNonnegStrictPyramid 3 ∧ IsNatVPV v})
    (hs : axisUnitVPV 3 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 3 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 3 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 3))) = 1 :=
  printed21_23i_discrepancy s hs

/-- Constant-term mismatch in the positive-orthant binomial sum: the true product has constant
term `1` at `z^0`, whereas any series summed solely over `1 ≤ d` has `z^0` evaluation `0 ≠ 1`. -/
theorem errata_sec1_binomial_constant_term (n : ℕ) :
    MvPolynomial.eval (0 : Fin n → ℚ)
        (PowerSeries.coeff 0 (campbellExpSeries (hyperpyramidPolyKernel n))) = 1 ∧
      ∀ F : (MvPolynomial (Fin n) ℚ)⟦X⟧,
        (∀ d e, (PowerSeries.coeff d F).coeff e ≠ 0 → 1 ≤ d) →
          MvPolynomial.eval (0 : Fin n → ℚ) (PowerSeries.coeff 0 F) = 0 := by
  refine ⟨?_, fun F hF ↦ ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_campbellExpSeries, map_one]
  · have h0 : PowerSeries.coeff 0 F = 0 := by
      ext e
      by_contra hne
      exact absurd (hF 0 e hne) (by omega)
    rw [h0, map_zero]

/-! ### 2. Section 2 Euler Generating Series and Two-Line Grids -/

/-- At `x = 0`, Euler's distinct-partition product equals `1`, while the positive-index sum
starting at `n = 1` vanishes (`1 ≠ 0`). -/
theorem errata_21_28i_at_zero :
    (∏' n : ℕ+, (1 + (0 : ℂ) ^ (n : ℕ))) = 1 ∧
      (∑' n : ℕ+, (#(Nat.Partition.distincts (n : ℕ)) : ℂ) * (0 : ℂ) ^ (n : ℕ)) = 0 ∧
      (1 : ℂ) ≠ 0 := by
  have hL : (∏' n : ℕ+, (1 + (0 : ℂ) ^ (n : ℕ))) = 1 := by
    have hfun : (fun n : ℕ+ ↦ (1 + (0 : ℂ) ^ (n : ℕ))) = fun _ ↦ (1 : ℂ) := by
      ext n; rw [zero_pow n.ne_zero, add_zero]
    rw [hfun, tprod_one]
  have hR : (∑' n : ℕ+, (#(Nat.Partition.distincts (n : ℕ)) : ℂ) * (0 : ℂ) ^ (n : ℕ)) = 0 := by
    have hfun : (fun n : ℕ+ ↦ (#(Nat.Partition.distincts (n : ℕ)) : ℂ) * (0 : ℂ) ^ (n : ℕ)) =
        fun _ ↦ (0 : ℂ) := by
      ext n; rw [zero_pow n.ne_zero, mul_zero]
    rw [hfun, tsum_zero]
  exact ⟨hL, hR, one_ne_zero⟩

/-- Discrepancy in the distinct-partition line expansion: the `X^2` coefficient is `1`
(distinct) rather than `2` (unrestricted), and at `a = 1, b = 1, y = z = 1/2` (`x = 1/4`) the
complex distinct product differs strictly from the unrestricted Euler product. -/
theorem errata_21_29i_discrepancy :
    PowerSeries.coeff 2 (distinctPartitionSeries ℚ) = 1 ∧
      PowerSeries.coeff 2 (Nat.Partition.partitionSeries ℚ) = 2 ∧
      (1 : ℚ) ≠ 2 ∧
      (∏' n : ℕ+, (1 + ((1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1) ^ (n : ℕ))) ≠
        ∏' n : ℕ+, (1 - ((1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1) ^ (n : ℕ))⁻¹ := by
  have hcD : PowerSeries.coeff 2 (distinctPartitionSeries ℚ) = 1 := by
    rw [coeff_distinctPartitionSeries]
    have h2 := card_distincts_lt_eight ⟨2, by decide⟩
    dsimp at h2; rw [h2]; rfl
  have hcP : PowerSeries.coeff 2 (Nat.Partition.partitionSeries ℚ) = 2 := by
    rw [Nat.Partition.coeff_partitionSeries]
    have h2 := card_partition_lt_eight ⟨2, by decide⟩
    dsimp at h2; rw [h2]; rfl
  have hx : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hL := tprod_pnat_one_add_eq_tsum_distinct hx
  have hR := tprod_pnat_inv_one_sub_eq_tsum_partition hx
  have hsD : Summable fun n : ℕ ↦ (#(Nat.Partition.distincts n) : ℝ) * (1 / 4 : ℝ) ^ n := by
    have h := summable_complex_distinct_mul_pow hx
    refine (Complex.reCLM.summable h).congr fun n ↦ ?_
    rw [Complex.reCLM_apply, show (#(Nat.Partition.distincts n) : ℂ) * (1 / 4 : ℂ) ^ n =
      (((#(Nat.Partition.distincts n) : ℝ) * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hsP : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * (1 / 4 : ℝ) ^ n := by
    have h := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hx
    refine h.congr fun n ↦ ?_
    simp [Combinatorics.weightedPartitionCount_const_one]
  have hlt : (∑' n : ℕ, (#(Nat.Partition.distincts n) : ℝ) * (1 / 4 : ℝ) ^ n) <
      ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * (1 / 4 : ℝ) ^ n := by
    refine hsD.tsum_lt_tsum (i := 2) (fun n ↦ ?_) ?_ hsP
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.Partition.distincts n).card_le_univ)
        (by positivity)
    · have h2d := card_distincts_lt_eight ⟨2, by decide⟩
      have h2p := card_partition_lt_eight ⟨2, by decide⟩
      dsimp at h2d h2p
      rw [h2d, h2p]; norm_num
  have hre : (∏' n : ℕ+, (1 + ((1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1) ^ (n : ℕ))).re <
      (∏' n : ℕ+, (1 - ((1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1) ^ (n : ℕ))⁻¹).re := by
    have h14 : (1 / 2 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ 1 = (1 / 4 : ℂ) := by norm_num
    rw [h14, hL, hR]
    have heqD : (∑' n : ℕ, (#(Nat.Partition.distincts n) : ℂ) * (1 / 4 : ℂ) ^ n) =
        ((∑' n : ℕ, (#(Nat.Partition.distincts n) : ℝ) * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast; rfl
    have heqP : (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * (1 / 4 : ℂ) ^ n) =
        ((∑' n : ℕ, (Fintype.card n.Partition : ℝ) * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast; rfl
    rw [heqD, heqP, Complex.ofReal_re, Complex.ofReal_re]
    exact hlt
  exact ⟨hcD, hcP, by norm_num, fun h ↦ hre.ne (congrArg Complex.re h)⟩

/-- Unrestricted 2-line 2D `(7, 14)` entry is `15` rather than `14`. -/
theorem errata_twoLine2D_unres_7_14 :
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 14]) = 15 ∧ (15 : ℕ) ≠ 14 :=
  ⟨twoLine2D_examples.2.2.2.2, by decide⟩

/-- Distinct 2-line 2D `(7, 14)` entry is `5` rather than `4`, and the four grid example points
`![7, 15], ![5, 10], ![4, 9], ![4, 7]` evaluate to `4, 3, 2, 0` (distinct) versus `11, 7, 3, 0`
(unrestricted). -/
theorem errata_twoLine2D_distinct_grid_and_examples :
    twoLine2DDistinctTable ⟨14, by decide⟩ ⟨7, by decide⟩ = 5 ∧ (5 : ℕ) ≠ 4 ∧
      Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 14] //
        q.parts.Nodup} = 5 ∧
      Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 15] //
        q.parts.Nodup} = 4 ∧ (4 : ℕ) ≠ 11 ∧
      Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![5, 10] //
        q.parts.Nodup} = 3 ∧ (3 : ℕ) ≠ 7 ∧
      Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![4, 9] //
        q.parts.Nodup} = 2 ∧ (2 : ℕ) ≠ 3 ∧
      Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![4, 7] //
        q.parts.Nodup} = 0 ∧
      Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![7, 15]) = 11 ∧
      Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![5, 10]) = 7 ∧
      Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![4, 9]) = 3 := by
  have htab : twoLine2DDistinctTable ⟨14, by decide⟩ ⟨7, by decide⟩ = 5 :=
    (twoLine2D_distinct_grid_le_15 ⟨14, by decide⟩ ⟨7, by decide⟩).symm.trans
      twoLine2D_distinct_errata.2.2.2.2
  exact ⟨htab, by decide, twoLine2D_distinct_errata.2.2.2.2,
    twoLine2D_distinct_errata.1, by decide,
    twoLine2D_distinct_errata.2.1, by decide,
    twoLine2D_distinct_errata.2.2.1, by decide,
    twoLine2D_distinct_errata.2.2.2.1,
    twoLine2D_examples.1, twoLine2D_examples.2.1, twoLine2D_examples.2.2.1⟩

/-! ### 3. Section 3 & Section 6: Sequences `α(k)` and `β(k)` and `z = 1/2` Polynomial -/

/-- Coprimality `gcd(|α(k)|, k!) = 1` fails at `k = 24`, where `gcd(|α(24)|, 24!) = 19`. -/
theorem errata_alpha_24_gcd :
    19 ∣ Nat.gcd (alphaSeq 24).natAbs (Nat.factorial 24) ∧
      Nat.gcd (alphaSeq 24).natAbs (Nat.factorial 24) ≠ 1 := by
  rw [alphaSeq_24_dvd_19.2]
  exact ⟨dvd_rfl, by decide⟩

private def alphaZ23 : ℕ → ZMod 23
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | n + 3 =>
    (2 * (n : ZMod 23) + 3) * alphaZ23 (n + 2) -
      ((n : ZMod 23) + 2) * ((n : ZMod 23) + 1) * alphaZ23 (n + 1)

private lemma alphaSeq_cast_zmod23 (n : ℕ) : (alphaSeq n : ZMod 23) = alphaZ23 n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simp [alphaZ23]
    · simp [alphaZ23]
    · simp [alphaZ23]
    · rw [alphaSeq_def.2.2.2 m]
      simp only [alphaZ23]
      push_cast
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega)]

/-- Coprimality `gcd(|α(k)|, k!) = 1` also fails at `k = 34`, where `23 ∣ α(34)` and
`23 ∣ gcd(|α(34)|, 34!)`. -/
theorem errata_alpha_34_dvd_23 :
    23 ∣ Nat.gcd (alphaSeq 34).natAbs (Nat.factorial 34) ∧
      Nat.gcd (alphaSeq 34).natAbs (Nat.factorial 34) ≠ 1 := by
  have hz : (alphaSeq 34 : ZMod 23) = 0 := by
    rw [alphaSeq_cast_zmod23 34]
    decide
  have hdvdZ : (23 : ℤ) ∣ alphaSeq 34 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp hz
  have hdvdN : 23 ∣ (alphaSeq 34).natAbs := Int.natCast_dvd.mp hdvdZ
  have hfac : 23 ∣ Nat.factorial 34 := Nat.dvd_factorial (by decide) (by decide)
  have hg : 23 ∣ Nat.gcd (alphaSeq 34).natAbs (Nat.factorial 34) := Nat.dvd_gcd hdvdN hfac
  refine ⟨hg, fun h1 ↦ ?_⟩
  rw [h1] at hg
  exact absurd (Nat.le_of_dvd Nat.one_pos hg) (by decide)

/-- Counterexample to the printed `β(k)` infinite product with an extra `z^k` factor in the
exponent: at `z = 1/2`, the printed product is at most `exp(1/3) < exp(2/3) = exp(z / (1 - z^2))`.
-/
theorem errata_21_06_printed_exponent :
    (∏' k : ℕ+, (1 + (1 / 2 : ℝ) ^ (k : ℕ)) ^
        ((Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ))) ≤ Real.exp (1 / 3) ∧
      Real.exp (1 / 3) < Real.exp ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) ∧
      (∏' k : ℕ+, (1 + (1 / 2 : ℝ) ^ (k : ℕ)) ^
        ((Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ))) ≠
        Real.exp ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) := by
  let f : ℕ+ → ℝ := fun k ↦
    (1 + (1 / 2 : ℝ) ^ (k : ℕ)) ^ ((Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ))
  have hf_le : ∀ k : ℕ+, f k ≤ Real.exp ((1 / 4 : ℝ) ^ (k : ℕ)) := fun k ↦ by
    have hbase : 1 + (1 / 2 : ℝ) ^ (k : ℕ) ≤ Real.exp ((1 / 2 : ℝ) ^ (k : ℕ)) := by
      simpa [add_comm] using Real.add_one_le_exp ((1 / 2 : ℝ) ^ (k : ℕ))
    have hexp_nn : 0 ≤ (Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ) := by positivity
    have hrpow : f k ≤ Real.exp ((1 / 2 : ℝ) ^ (k : ℕ)) ^
        ((Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase hexp_nn
    rw [← Real.exp_mul] at hrpow
    refine hrpow.trans (Real.exp_le_exp.mpr ?_)
    have hphi : (Nat.totient k : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.totient_le k
    have h4 : (1 / 2 : ℝ) ^ (k : ℕ) * ((Nat.totient k : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) =
        ((Nat.totient k : ℝ) / (k : ℝ)) * (1 / 4 : ℝ) ^ (k : ℕ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
      ring
    rw [h4]
    exact mul_le_of_le_one_left (by positivity) hphi
  have hsum4 : HasSum (fun k : ℕ+ ↦ (1 / 4 : ℝ) ^ (k : ℕ)) (1 / 3) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      (1 / 4 : ℝ)
    have hg1 : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) (1 / 3) := by
      convert hg using 1
      · ext n; rw [pow_succ']
      · norm_num
    exact (Equiv.pnatEquivNat.symm).hasSum_iff.mp (hg1.congr_fun fun n ↦ by simp)
  have hfin : ∀ s : Finset ℕ+, ∏ k ∈ s, f k ≤ Real.exp (1 / 3) := fun s ↦ by
    have hprod : ∏ k ∈ s, f k ≤ ∏ k ∈ s, Real.exp ((1 / 4 : ℝ) ^ (k : ℕ)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hf_le a) ih (Finset.prod_nonneg fun k _ ↦ by positivity) (by positivity)
    calc ∏ k ∈ s, f k ≤ ∏ k ∈ s, Real.exp ((1 / 4 : ℝ) ^ (k : ℕ)) := hprod
      _ = Real.exp (∑ k ∈ s, (1 / 4 : ℝ) ^ (k : ℕ)) := (Real.exp_sum s _).symm
      _ ≤ Real.exp (1 / 3) := Real.exp_le_exp.mpr
          ((hsum4.summable.sum_le_tsum s (fun k _ ↦ by positivity)).trans_eq hsum4.tsum_eq)
  have htprod : ∏' k : ℕ+, f k ≤ Real.exp (1 / 3) := by
    by_cases hm : Multipliable f
    · obtain ⟨P, hP⟩ := hm
      rw [hP.tprod_eq]
      exact le_of_tendsto hP (Filter.Eventually.of_forall hfin)
    · rw [tprod_eq_one_of_not_multipliable hm]
      exact Real.one_le_exp (by norm_num)
  have hlt : Real.exp (1 / 3) < Real.exp ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  exact ⟨htprod, hlt, (htprod.trans_lt hlt).ne⟩

/-- `β(9) = 1013545 = 5 * 202709 ≠ 202709`. -/
theorem errata_beta_9 : betaSeq 9 = 1013545 ∧ betaSeq 9 ≠ 202709 :=
  ⟨betaSeq_table_le_11.2.2.2.2.2.2.2.2.2.1, betaSeq_table_le_11.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Algebraic expansion error at `z = 1/2`: at `y = 1`, `(1 - y / 2)^2 = 1/4 ≠ 1 = 1 - y/4 +
y^2/4`. -/
theorem errata_sec3_half_z_poly :
    (1 - (1 : ℂ) / 2) ^ 2 = 1 / 4 ∧
      (1 : ℂ) - (1 : ℂ) / 4 + (1 : ℂ) ^ 2 / 4 = 1 ∧
      (1 - (1 : ℂ) / 2) ^ 2 ≠ 1 - (1 : ℂ) / 4 + (1 : ℂ) ^ 2 / 4 := by
  norm_num

/-! ### 4. Section 4 Longhand `z^3` Block -/

/-- Counterexample to the printed `z^3` cube-root block: at `x = 1/2, y = 1/3, z = 1/2`, the
printed block duplicates `(2, 1, 3)` and `(3, 1, 3)` while omitting `(1, 2, 3)` and `(1, 3, 3)`,
giving a strictly smaller cube-root product than the true coprime block. -/
theorem errata_sec4_21_12_longhand_z3 :
    let x : ℝ := 1 / 2
    let y : ℝ := 1 / 3
    let z : ℝ := 1 / 2
    let trueBlock :=
      (1 - x * y * z ^ 3) * (1 - x * y ^ 2 * z ^ 3) * (1 - x * y ^ 3 * z ^ 3) *
        (1 - x ^ 2 * y * z ^ 3) * (1 - x ^ 2 * y ^ 2 * z ^ 3) * (1 - x ^ 2 * y ^ 3 * z ^ 3) *
        (1 - x ^ 3 * y * z ^ 3) * (1 - x ^ 3 * y ^ 2 * z ^ 3)
    let printedBlock :=
      (1 - x * y * z ^ 3) * (1 - x ^ 2 * y * z ^ 3) * (1 - x ^ 3 * y * z ^ 3) *
        (1 - x ^ 2 * y * z ^ 3) * (1 - x ^ 2 * y ^ 2 * z ^ 3) * (1 - x ^ 2 * y ^ 3 * z ^ 3) *
        (1 - x ^ 3 * y * z ^ 3) * (1 - x ^ 3 * y ^ 2 * z ^ 3)
    printedBlock ^ (1 / 3 : ℝ) < trueBlock ^ (1 / 3 : ℝ) ∧
      printedBlock ^ (1 / 3 : ℝ) ≠ trueBlock ^ (1 / 3 : ℝ) := by
  intro x y z trueBlock printedBlock
  have hp : 0 < printedBlock := by norm_num [printedBlock, x, y, z]
  have hlt : printedBlock < trueBlock := by norm_num [printedBlock, trueBlock, x, y, z]
  have hrpow : printedBlock ^ (1 / 3 : ℝ) < trueBlock ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow hp.le hlt (by norm_num)
  exact ⟨hrpow, hrpow.ne⟩

/-- Counterexample to the printed `k = 5` layer of diagram `\eqref{21.09a}` (`main.tex` line
879): `(1, 2, 5)` is printed twice in place of the true VPV `![5, 2, 5] ∈ posLeLayer 2 5`. -/
theorem errata_21_09a_diagram :
    diagram21_09aLayer5Printed.count (true, (1, 2, 5)) = 2 ∧
      (∀ b : Bool, (b, (5, 2, 5)) ∉ diagram21_09aLayer5Printed) ∧
      ![5, 2, 5] ∈ posLeLayer 2 5 ∧
      IsNatVPV ![5, 2, 5] := by
  have h := diagram21_09a_layer5_mismatch
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### 5. Section 5 First-Hyperquadrant Index Discrepancies -/

private lemma summable_half_Icc_div (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Summable fun k : ℕ+ ↦ (∑ j ∈ Finset.Icc 1 (k : ℕ), a ^ j) * (a ^ (k : ℕ) / (k : ℝ)) := by
  have hb : Summable fun k : ℕ+ ↦ (1 / (1 - a)) * a ^ (k : ℕ) := by
    have hgeom := (summable_geometric_of_lt_one ha ha1).mul_left (1 / (1 - a))
    exact (Equiv.pnatEquivNat.symm).summable_iff.mp (hgeom.comp_injective Nat.succ_injective)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hb
  have hsum_le : ∑ j ∈ Finset.Icc 1 (k : ℕ), a ^ j ≤ 1 / (1 - a) := by
    calc ∑ j ∈ Finset.Icc 1 (k : ℕ), a ^ j
        ≤ ∑ j ∈ Finset.range (k + 1), a ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun _ _ _ ↦ by positivity)
      _ ≤ 1 / (1 - a) := by
          have h := (summable_geometric_of_lt_one ha ha1).sum_le_tsum (Finset.range (k + 1))
            (fun _ _ ↦ by positivity)
          rwa [tsum_geometric_of_lt_one ha ha1, ← one_div] at h
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
  calc (∑ j ∈ Finset.Icc 1 (k : ℕ), a ^ j) * (a ^ (k : ℕ) / (k : ℝ))
      ≤ (∑ j ∈ Finset.Icc 1 (k : ℕ), a ^ j) * a ^ (k : ℕ) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) hk1) (by positivity)
    _ ≤ (1 / (1 - a)) * a ^ (k : ℕ) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)

/-- At `y = z = 1/2, s = 0, t = 1`, the `1 ≤ a < b` product equals `exp(∑_{k ≥ 1} (∑_{1 ≤ j < k}
(1/2)^j) (1/2)^k / k)` (via `tprod_posStrict2D_eq_exp`), which is strictly smaller than the
inclusive `1 ≤ j ≤ k` exponential series printed on the right-hand side. -/
theorem errata_21_13_strict_vs_le :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2 : ℂ) ^ (1 : ℂ))⁻¹) ≠
      Complex.exp (∑' k : ℕ+,
        (∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℂ) ^ j) * ((1 / 2 : ℂ) ^ (k : ℕ) / (k : ℂ))) := by
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h14 : ‖(1 / 2 : ℂ) * (1 / 2 : ℂ)‖ < 1 := by norm_num
  have hL := tprod_posStrict2D_eq_exp (y := (1 / 2 : ℂ)) (z := (1 / 2 : ℂ)) (s := 0) (t := 1)
    h14 h12 (by norm_num)
  have hsumIcc := summable_half_Icc_div (1 / 2) (by norm_num) (by norm_num)
  have hsumIco : Summable fun k : ℕ+ ↦
      (∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsumIcc
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
      (fun _ _ _ ↦ by positivity)) (by positivity)
  have hlt_real :
      (∑' k : ℕ+, (∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j) *
          ((1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ))) <
        ∑' k : ℕ+, (∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j) *
          ((1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) := by
    refine hsumIco.tsum_lt_tsum (i := 1) (fun k ↦ ?_) ?_ hsumIcc
    · exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
        (fun _ _ _ ↦ by positivity)) (by positivity)
    · norm_num
  have hL_real :
      (∑' k : ℕ+, (∑ m ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℂ) ^ m / (m : ℂ) ^ (0 : ℂ)) *
          (1 / 2 : ℂ) ^ (k : ℕ) / (k : ℂ) ^ (1 : ℂ)) =
        ((∑' k : ℕ+, (∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j) *
          ((1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [Complex.cpow_zero, div_one, Complex.cpow_one, mul_div_assoc]
    push_cast; rfl
  have hR_real :
      (∑' k : ℕ+, (∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℂ) ^ j) *
          ((1 / 2 : ℂ) ^ (k : ℕ) / (k : ℂ))) =
        ((∑' k : ℕ+, (∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j) *
          ((1 / 2 : ℝ) ^ (k : ℕ) / (k : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast; rfl
  rw [hL, hL_real, hR_real, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro h
  exact (Real.exp_lt_exp.mpr hlt_real).ne (Complex.ofReal_injective h)

/-- At `y = z = 1/2, s = 1, t = 0`, the inclusive non-negative product over `0 ≤ a < b` fails
both under standard `0^1 = 0` (`0⁻¹ = 0`, reducing to the `1 ≤ a < b` strict product) and when
inserting `(1 - z)⁻¹ = 2` at `(0, 1)`, since `Real.log 2 < 1` and `Ico 1 k ⊆ Icc 1 k`. -/
theorem errata_21_15_zero_coord :
    let rhs := Complex.exp (∑' k : ℕ+,
      (1 + ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℂ) ^ j / (j : ℂ)) * (1 / 2 : ℂ) ^ (k : ℕ))
    let strictProd := ∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
      ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹
    (∏' p : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ 1 ≤ p.2},
        ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
          ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹) = strictProd ∧
      strictProd ≠ rhs ∧
      ((1 - (1 / 2 : ℂ))⁻¹) * strictProd ≠ rhs := by
  intro rhs strictProd
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h14 : ‖(1 / 2 : ℂ) * (1 / 2 : ℂ)‖ < 1 := by norm_num
  have hS := tprod_posStrict2D_eq_exp (y := (1 / 2 : ℂ)) (z := (1 / 2 : ℂ)) (s := 1) (t := 0)
    h14 h12 (by norm_num)
  have heq_strict :
      (∏' p : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ 1 ≤ p.2},
          ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
            ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹) = strictProd := by
    let p0 : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ 1 ≤ p.2} := ⟨(0, 1), by simp⟩
    let f : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ 1 ≤ p.2} → ℂ := fun p ↦
      ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹
    let g : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} → ℂ := fun p ↦
      ((1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹
    let emb : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} →
        {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ 1 ≤ p.2} :=
      fun p ↦ ⟨p.1, p.2.2.2, p.2.2.1, Nat.le_of_lt (lt_of_le_of_lt p.2.1 p.2.2.1)⟩
    have hemb_inj : Function.Injective emb :=
      fun _ _ h ↦ Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
    have hiff : ∀ a, HasProd f a ↔ HasProd g a := fun a ↦
      hasProd_iff_hasProd_of_ne_one_bij (fun x ↦ emb x.1)
        (fun x y h ↦ Subtype.ext (hemb_inj h))
        (fun q hq ↦ by
          have hq0 : q.1.1 ≠ 0 := fun h0 ↦ hq <| by simp [f, h0]
          exact ⟨⟨⟨q.1, Nat.pos_of_ne_zero hq0, q.2.2.1, q.2.1⟩, hq⟩, Subtype.ext rfl⟩)
        (fun _ ↦ rfl)
    by_cases hm : Multipliable g
    · exact ((hiff _).mpr hm.hasProd).tprod_eq
    · have hmf : ¬ Multipliable f := fun ⟨a, ha⟩ ↦ hm ⟨a, (hiff a).mp ha⟩
      dsimp only [strictProd]
      rw [tprod_eq_one_of_not_multipliable hmf, tprod_eq_one_of_not_multipliable hm]
  have hsum2 : Summable fun k : ℕ+ ↦ (1 / 2 : ℝ) ^ (k : ℕ) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact (Equiv.pnatEquivNat.symm).summable_iff.mp (hg.comp_injective Nat.succ_injective)
  have hrange_add_Icc : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j =
        1 + ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (k + 1) =
        insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_assoc, add_comm ((1 / 2 : ℝ) ^ (k + 1))]
  have hsumR : Summable fun k : ℕ+ ↦
      (1 + ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ)) * (1 / 2 : ℝ) ^ (k : ℕ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hsum2.mul_left 2)
    have hle : ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ) ≤ 1 := by
      calc ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun j hj ↦ div_le_self (by positivity) (by
              exact_mod_cast (Finset.mem_Icc.mp hj).1)
        _ = ∑ j ∈ Finset.range ((k : ℕ) + 1), (1 / 2 : ℝ) ^ j - 1 := by
            rw [hrange_add_Icc]; ring
        _ ≤ 1 := by
            have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num)).sum_le_tsum (Finset.range ((k : ℕ) + 1)) (fun _ _ ↦ by positivity)
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
            linarith
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k : ℕ)]
  have hsumL : Summable fun k : ℕ+ ↦
      (∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ)) * (1 / 2 : ℝ) ^ (k : ℕ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsumR
    gcongr
    have hle : ∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
        (fun _ _ _ ↦ by positivity)
    linarith [hle]
  let L : ℝ := ∑' k : ℕ+,
    (∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ)) * (1 / 2 : ℝ) ^ (k : ℕ)
  let R : ℝ := ∑' k : ℕ+,
    (1 + ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ)) * (1 / 2 : ℝ) ^ (k : ℕ)
  have hdiff_ge : 1 ≤ R - L := by
    have hts1 : ∑' k : ℕ+, (1 / 2 : ℝ) ^ (k : ℕ) = 1 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left (1 / 2 : ℝ)
      have hg1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
        convert hg using 1
        · ext n; rw [pow_succ']
        · norm_num
      exact ((Equiv.pnatEquivNat.symm).hasSum_iff.mp (hg1.congr_fun fun n ↦ by simp)).tsum_eq
    have hsub : (∑' k : ℕ+, (1 / 2 : ℝ) ^ (k : ℕ)) ≤ R - L := by
      change (∑' k : ℕ+, (1 / 2 : ℝ) ^ (k : ℕ)) ≤ (∑' k : ℕ+, _) - (∑' k : ℕ+, _)
      rw [← hsumR.tsum_sub hsumL]
      refine hsum2.tsum_le_tsum (fun k ↦ ?_) (hsumR.sub hsumL)
      have hle : ∑ j ∈ Finset.Ico 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (k : ℕ), (1 / 2 : ℝ) ^ j / (j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
          (fun _ _ _ ↦ by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k : ℕ)]
    rwa [hts1] at hsub
  have hL_real : strictProd = ((Real.exp L : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    dsimp only [strictProd]
    rw [hS, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    simp only [Complex.cpow_one, Complex.cpow_zero, div_one]
    push_cast; rfl
  have hR_real : rhs = ((Real.exp R : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    dsimp only [rhs]
    rw [Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    push_cast; rfl
  have hlt1 : Real.exp L < Real.exp R := Real.exp_lt_exp.mpr (by linarith)
  have hlt2 : (2 : ℝ) * Real.exp L < Real.exp R := by
    rw [← Real.exp_log two_pos, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [Real.log_two_lt_d9])
  refine ⟨heq_strict, ?_, ?_⟩
  · rw [hL_real, hR_real]; exact fun h ↦ hlt1.ne (Complex.ofReal_injective h)
  · rw [hL_real, hR_real, show (1 - (1 / 2 : ℂ))⁻¹ = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul]
    exact fun h ↦ hlt2.ne (Complex.ofReal_injective h)

/-! ### 6. Sections 6–8: Right-Hyperpyramid Errata -/

/-- Counterexamples to omitting `a_i = 0` boundary faces in right-hyperpyramid products:
1. At `y = 1/2, z = 1/4` (`2D`), `RightPyramidAll 1` exceeds `RightPyramidNonzero 1` by the factor
   `(1 - z)⁻¹ = 4/3 ≠ 1`.
2. At `x = y = 1/2, z = 1/8` (`3D`), `RightPyramidAll 2` exceeds `RightPyramidNonzero 2` by the
   `2D` plane products and `(1 - z)⁻¹`.
3. At the interior point `w = x = y = 1/2, z = 1/16` (satisfying all 8 corner bounds and
   `‖w‖, ‖x‖, ‖y‖, ‖z‖ < 1`, `w, x, y ≠ 0, 1`), the `4D` `RightPyramidNonzero 3` and
   `RightPyramidAll 3` products are strictly unequal. -/
theorem errata_right_zero_axis :
    (1 - (1 / 2 : ℂ) ≠ 1) ∧
      ((∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ≠
        ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ∧
      ((∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 8 : ℂ) ^ v.1 2)) ^
            ((1 : ℂ) / (v.1 2 : ℂ))) ≠
        ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 8 : ℂ) ^ v.1 2)) ^
            ((1 : ℂ) / (v.1 2 : ℂ))) ∧
      ((∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
            (1 / 16 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ))) ≠
        ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
            (1 / 16 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ))) := by
  have h2d :
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ≠
        ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    have hsplit := rightPyramidAll2D_unit_tprod_eq_mul_nonzero (y := (1 / 2 : ℂ)) (z := (1 / 4 : ℂ))
      (by norm_num) (by norm_num) (by norm_num)
    have hall := rightPyramidAll2D_unit_tprod_eq_exp_tsum (y := (1 / 2 : ℂ)) (z := (1 / 4 : ℂ))
      (by norm_num) (by norm_num) (by norm_num)
    have hall0 :
        (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) ≠ 0 :=
      hall.symm ▸ Complex.exp_ne_zero _
    intro heq
    rw [heq] at hsplit
    have h1 : (1 : ℂ) = 1 / (1 - 1 / 4 : ℂ) :=
      mul_right_cancel₀ hall0 (by rw [one_mul]; exact hsplit)
    norm_num at h1
  have hnz_sum_half : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧
      rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) = (r : ℂ) := fun k ↦ by
    rw [rightNonzeroLayerSum_def]
    refine ⟨∑ j ∈ (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).erase 0,
      (1 / 2 : ℝ) ^ j, ?_, ?_⟩
    · refine Finset.sum_pos (fun j _ ↦ by positivity) ⟨1, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    · simp only [Complex.cpow_zero, div_one]; push_cast; rfl
  have h3d :
      (∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 8 : ℂ) ^ v.1 2)) ^
            ((1 : ℂ) / (v.1 2 : ℂ))) ≠
        ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 8 : ℂ) ^ v.1 2)) ^
            ((1 : ℂ) / (v.1 2 : ℂ)) := by
    have hnz3 := rightPyramidNonzero3D_tprod_eq_exp_tsum (x := (1 / 2 : ℂ)) (y := (1 / 2 : ℂ))
      (z := (1 / 8 : ℂ)) (a := 0) (b := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hall3 := rightPyramidAll3D_unit_tprod_eq_exp_tsum (x := (1 / 2 : ℂ)) (y := (1 / 2 : ℂ))
      (z := (1 / 8 : ℂ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simp only [Complex.cpow_zero, one_mul, mul_one, Complex.cpow_one] at hnz3
    have hsAll : Summable fun k : ℕ ↦
        (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) * rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re :=
      Complex.reCLM.summable (by
        simpa [Fin.prod_univ_two] using summable_rightAllUnitLayerSum_prod (x := ![(1 / 2 : ℂ),
          1 / 2]) (z := 1 / 8) (fun i ↦ by fin_cases i <;> norm_num)
          (corner3D_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    have hsNz : Summable fun k : ℕ ↦
        (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) * rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re :=
      Complex.reCLM.summable (by
        simpa [Fin.prod_univ_two] using summable_rightNonzeroLayerSum_prod (x := ![(1 / 2 : ℂ),
          1 / 2]) (z := 1 / 8) (b := ![0, 0]) (c := 1) (fun i ↦ by fin_cases i <;> norm_num)
          (corner3D_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    have hre_mul : ∀ (k : ℕ) (a : ℝ),
        ((a : ℂ) * ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re =
          a * ((1 / 8 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := fun k a ↦ by
      have hc : (a : ℂ) * ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ)) =
          ((a * ((1 / 8 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    have hlt_re : (∑' k : ℕ, (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) * ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re) <
        ∑' k : ℕ, (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) * ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re := by
      refine hsNz.tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_ hsAll
      · obtain ⟨r, hr, hreq⟩ := hnz_sum_half k
        rw [rightAllUnitLayerSum_eq_one_add, hreq, show (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) by
          push_cast; rfl, show (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) * (1 + r) : ℝ) : ℂ) by
          push_cast; rfl, hre_mul, hre_mul]
        nlinarith [show (0 : ℝ) < (1 / 8 : ℝ) ^ (k + 1) / (k + 1 : ℝ) by positivity]
      · obtain ⟨r, hr, hreq⟩ := hnz_sum_half 0
        rw [rightAllUnitLayerSum_eq_one_add, hreq, show (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) by
          push_cast; rfl, show (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) * (1 + r) : ℝ) : ℂ) by
          push_cast; rfl, hre_mul, hre_mul]
        nlinarith [show (0 : ℝ) < (1 / 8 : ℝ) ^ (0 + 1) / ((0 : ℝ) + 1) by positivity]
    have hre_nz : (∑' k : ℕ, rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))) =
        ((∑' k : ℕ, (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
            ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      obtain ⟨r, _, hreq⟩ := hnz_sum_half k
      rw [hreq, show (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) by push_cast; rfl, hre_mul]
      push_cast; rfl
    have hre_all : (∑' k : ℕ, rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))) =
        ((∑' k : ℕ, (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
            ((1 / 8 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      obtain ⟨r, _, hreq⟩ := hnz_sum_half k
      rw [rightAllUnitLayerSum_eq_one_add, hreq,
        show (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) * (1 + r) : ℝ) : ℂ) by push_cast; rfl,
        hre_mul]
      push_cast; rfl
    rw [hnz3, hall3, hre_nz, hre_all, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    exact fun h ↦ (Real.exp_lt_exp.mpr hlt_re).ne (Complex.ofReal_injective h)
  have h4d :
      (∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
            (1 / 16 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ))) ≠
        ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
            (1 / 16 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)) := by
    have hnz4 := rightPyramidNonzero4D_tprod_eq_exp_tsum (w := (1 / 2 : ℂ)) (x := (1 / 2 : ℂ))
      (y := (1 / 2 : ℂ)) (z := (1 / 16 : ℂ)) (r := 0) (s := 0) (t := 0) (u := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hall4 := rightPyramidAll4D_unit_tprod_eq_exp_tsum (w := (1 / 2 : ℂ)) (x := (1 / 2 : ℂ))
      (y := (1 / 2 : ℂ)) (z := (1 / 16 : ℂ)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simp only [Complex.cpow_zero, one_mul, mul_one, Complex.cpow_one] at hnz4
    have hsAll : Summable fun k : ℕ ↦
        (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) * rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re :=
      Complex.reCLM.summable (by
        simpa [Fin.prod_univ_three] using summable_rightAllUnitLayerSum_prod
          (x := ![(1 / 2 : ℂ), 1 / 2, 1 / 2]) (z := 1 / 16)
          (fun i ↦ by fin_cases i <;> norm_num)
          (corner4D_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)))
    have hsNz : Summable fun k : ℕ ↦
        (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) * rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re :=
      Complex.reCLM.summable (by
        simpa [Fin.prod_univ_three] using summable_rightNonzeroLayerSum_prod
          (x := ![(1 / 2 : ℂ), 1 / 2, 1 / 2]) (z := 1 / 16) (b := ![0, 0, 0]) (c := 1)
          (fun i ↦ by fin_cases i <;> norm_num)
          (corner4D_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)))
    have hre_mul4 : ∀ (k : ℕ) (a : ℝ),
        ((a : ℂ) * ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re =
          a * ((1 / 16 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := fun k a ↦ by
      have hc : (a : ℂ) * ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ)) =
          ((a * ((1 / 16 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_re]
    have hlt_re : (∑' k : ℕ, (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re) <
        ∑' k : ℕ, (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re := by
      refine hsNz.tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_ hsAll
      · obtain ⟨r, hr, hreq⟩ := hnz_sum_half k
        rw [rightAllUnitLayerSum_eq_one_add, hreq,
          show (r : ℂ) * (r : ℂ) * (r : ℂ) = ((r ^ 3 : ℝ) : ℂ) by push_cast; ring,
          show (1 + (r : ℂ)) * (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) ^ 3 : ℝ) : ℂ) by
            push_cast; ring, hre_mul4, hre_mul4]
        have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by positivity
        nlinarith [sq_nonneg r]
      · obtain ⟨r, hr, hreq⟩ := hnz_sum_half 0
        rw [rightAllUnitLayerSum_eq_one_add, hreq,
          show (r : ℂ) * (r : ℂ) * (r : ℂ) = ((r ^ 3 : ℝ) : ℂ) by push_cast; ring,
          show (1 + (r : ℂ)) * (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) ^ 3 : ℝ) : ℂ) by
            push_cast; ring, hre_mul4, hre_mul4]
        have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (0 + 1) / ((0 : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg r]
    have hre_nz : (∑' k : ℕ, rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))) =
        ((∑' k : ℕ, (rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          rightNonzeroLayerSum 0 (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      obtain ⟨r, _, hreq⟩ := hnz_sum_half k
      rw [hreq, show (r : ℂ) * (r : ℂ) * (r : ℂ) = ((r ^ 3 : ℝ) : ℂ) by push_cast; ring,
        hre_mul4]
      push_cast; rfl
    have hre_all : (∑' k : ℕ, rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))) =
        ((∑' k : ℕ, (rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          rightAllUnitLayerSum (1 / 2 : ℂ) (k + 1) *
          ((1 / 16 : ℂ) ^ (k + 1) / (k + 1 : ℂ))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      obtain ⟨r, _, hreq⟩ := hnz_sum_half k
      rw [rightAllUnitLayerSum_eq_one_add, hreq,
        show (1 + (r : ℂ)) * (1 + (r : ℂ)) * (1 + (r : ℂ)) = (((1 + r) ^ 3 : ℝ) : ℂ) by
          push_cast; ring, hre_mul4]
      push_cast; rfl
    rw [hnz4, hall4, hre_nz, hre_all, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    exact fun h ↦ (Real.exp_lt_exp.mpr hlt_re).ne (Complex.ofReal_injective h)
  exact ⟨by norm_num, h2d, h3d, h4d⟩

/-- Discrepancies at `y = 1/2, z = 1/4` for 2D right-hyperpyramid identities:
1. The true `RightPyramidAll 1` product (`7/2`) differs from the printed `3/4`-exponent expression
   (and from the `RightPyramidNonzero 1` product `21/8`), and from the alternating product.
2. The printed `((2 - z)/(2 - 2z)) * ((4 - z^2)/(4 - 4z^2))^{1/3}` formula differs strictly from
   both `RightPyramidAll 1` and `RightPyramidNonzero 1` alternating products
   `(1 + z^k / 2^j)^{1/k}`. -/
theorem errata_right2D_half_discrepancies :
    let z : ℂ := 1 / 4
    let allProd := ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))
    let nzProd := ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
      (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))
    let printed34 := ((1 - z / 2) / (1 - 2 * z) ^ 2) *
      ((1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ)) ^ (3 / 4 : ℂ)
    let altAllProd := ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 + (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ))
    let printed1505 := ((2 - z) / (2 - 2 * z)) * ((4 - z ^ 2) / (4 - 4 * z ^ 2)) ^ (1 / 3 : ℂ)
    allProd = 7 / 2 ∧
      nzProd = 21 / 8 ∧
      allProd ≠ printed34 ∧
      nzProd ≠ printed34 ∧
      altAllProd ≠ printed1505 ∧
      altAllProd / (1 + z) ≠ printed1505 := by
  intro z allProd nzProd printed34 altAllProd printed1505
  have hz : ‖z‖ < 1 / 2 := by dsimp [z]; norm_num
  have hall : allProd = 7 / 2 := by
    change (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ))) = 7 / 2
    rw [rightPyramidAll2D_half_tprod hz]
    dsimp [z]; norm_num
  have hnz : nzProd = 21 / 8 := by
    have hsp := rightPyramidAll2D_unit_tprod_eq_mul_nonzero (y := (1 / 2 : ℂ)) (z := z)
      (by norm_num) (by dsimp [z]; norm_num) (by dsimp [z]; norm_num)
    change allProd = (1 / (1 - z)) * nzProd at hsp
    rw [hall] at hsp
    have hz1 : 1 - z = 3 / 4 := by dsimp [z]; norm_num
    rw [hz1] at hsp
    linear_combination -3 / 4 * hsp
  have hpowC : ∀ {a b : ℝ}, 0 ≤ a → ((a : ℂ) ^ (b : ℂ)) = ((a ^ b : ℝ) : ℂ) :=
    fun {a b} ha ↦ (Complex.ofReal_cpow ha b).symm
  have hbase_real : printed34 =
      (((7 / 2 : ℝ) * (((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (3 / 4 : ℝ)) : ℝ) : ℂ) :=
    by
    dsimp [printed34, z]
    have h63 : (1 - (1 / 4 : ℂ) ^ 2 / 4) = ((63 / 64 : ℝ) : ℂ) := by norm_num
    have h34 : (1 - 4 * (1 / 4 : ℂ) ^ 2) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    have h72 : (1 - (1 / 4 : ℂ) / 2) / (1 - 2 * (1 / 4 : ℂ)) ^ 2 = ((7 / 2 : ℝ) : ℂ) := by
      norm_num
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    have h34e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [h63, h34, h72, h14, h34e, hpowC (by norm_num), ← Complex.ofReal_div,
      hpowC (by positivity), ← Complex.ofReal_mul]
  have hbase_lt : ((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : ((3 / 4 : ℝ) ^ 4) < 63 / 64 := by norm_num
    have h2 : (3 / 4 : ℝ) = ((3 / 4 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  have hbase_gt : (3 / 4 : ℝ) < ((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) := by
    refine lt_div_iff₀ (by positivity) |>.mpr ?_
    exact mul_lt_of_lt_one_right (by norm_num) (Real.rpow_lt_one (by norm_num) (by norm_num)
      (by norm_num))
  have hrpow_lt : ((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (3 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) hbase_lt (by norm_num)
  have hrpow_gt : (3 / 4 : ℝ) <
      ((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (3 / 4 : ℝ) := by
    have h34_lt : (3 / 4 : ℝ) < (3 / 4 : ℝ) ^ (3 / 4 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (3 / 4 : ℝ) < 1)
    exact h34_lt.trans (Real.rpow_lt_rpow (by norm_num) hbase_gt (by norm_num))
  have halt_real : altAllProd =
      (((7 / 2 : ℝ) * (((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (4 / 3 : ℝ)) : ℝ) : ℂ) :=
    by
    change (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 + (1 / 2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ))) = _
    rw [rightPyramidAll2D_half_alt_tprod hz]
    dsimp [z]
    have h63 : (1 - (1 / 4 : ℂ) ^ 2 / 4) = ((63 / 64 : ℝ) : ℂ) := by norm_num
    have h34 : (1 - 4 * (1 / 4 : ℂ) ^ 2) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    have h72 : (1 - (1 / 4 : ℂ) / 2) / (1 - 2 * (1 / 4 : ℂ)) ^ 2 = ((7 / 2 : ℝ) : ℂ) := by
      norm_num
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    have h43 : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by norm_num
    rw [h63, h34, h72, h14, h43, hpowC (by norm_num), ← Complex.ofReal_div,
      hpowC (by positivity), ← Complex.ofReal_mul]
  have h1505_real : printed1505 =
      (((7 / 6 : ℝ) * ((21 / 20 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) := by
    dsimp [printed1505, z]
    have h76 : (2 - (1 / 4 : ℂ)) / (2 - 2 * (1 / 4 : ℂ)) = ((7 / 6 : ℝ) : ℂ) := by norm_num
    have h21 : (4 - (1 / 4 : ℂ) ^ 2) / (4 - 4 * (1 / 4 : ℂ) ^ 2) = ((21 / 20 : ℝ) : ℂ) := by
      norm_num
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    rw [h76, h21, h13, hpowC (by norm_num), ← Complex.ofReal_mul]
  have h34_pow : (8 / 9 : ℝ) < (3 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (8 / 9 : ℝ) ^ 3 < 3 / 4 := by norm_num
    have h2 : (8 / 9 : ℝ) = ((8 / 9 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  have halt_gt : (7 / 3 : ℝ) <
      (7 / 2 : ℝ) * (((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (4 / 3 : ℝ)) := by
    have h43 : (3 / 4 : ℝ) ^ (4 / 3 : ℝ) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have hpow : (3 / 4 : ℝ) ^ (4 / 3 : ℝ) <
        ((3 / 4 : ℝ) / ((63 / 64 : ℝ) ^ (1 / 4 : ℝ))) ^ (4 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hbase_gt (by norm_num)
    nlinarith
  have h1505_lt : (7 / 6 : ℝ) * ((21 / 20 : ℝ) ^ (1 / 3 : ℝ)) < 28 / 15 := by
    have h21 : (21 / 20 : ℝ) ^ (1 / 3 : ℝ) < 8 / 5 := by
      have h1 : (21 / 20 : ℝ) < (8 / 5 : ℝ) ^ 3 := by norm_num
      have h2 : (8 / 5 : ℝ) = ((8 / 5 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h2]
      exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    linarith
  refine ⟨hall, hnz, ?_, ?_, ?_, ?_⟩
  · rw [hall, hbase_real, show (7 / 2 : ℂ) = ((7 / 2 : ℝ) : ℂ) by norm_num]
    intro h
    have heq := Complex.ofReal_injective h
    linarith
  · rw [hnz, hbase_real, show (21 / 8 : ℂ) = ((21 / 8 : ℝ) : ℂ) by norm_num]
    intro h
    have heq := Complex.ofReal_injective h
    linarith
  · rw [halt_real, h1505_real]
    intro h
    have heq := Complex.ofReal_injective h
    linarith
  · rw [halt_real, h1505_real, show (1 + z) = ((5 / 4 : ℝ) : ℂ) by dsimp [z]; norm_num,
      ← Complex.ofReal_div]
    intro h
    have heq := Complex.ofReal_injective h
    linarith

private lemma not_multipliable_of_nonzero_norm_ge {ι : Type*} (f : ι → ℂ)
    (hf0 : ∀ x, f x ≠ 0) (u : ℕ → ι) (hu : Function.Injective u)
    {c : ℝ} (hc : 1 < c) (N : ℕ) (hle : ∀ k ≥ N, c ≤ ‖f (u k)‖) :
    ¬ Multipliable f := by
  classical
  rintro ⟨P, hP⟩
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hP) 1 zero_lt_one
  have hs₀_pos : 0 < ‖∏ x ∈ s₀, f x‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hf0 x)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((‖P‖ + 1) / ‖∏ x ∈ s₀, f x‖) hc
  let K : Finset ℕ := s₀.image fun x ↦ if h : ∃ k, u k = x then h.choose else 0
  let N₀ := max N (if h : K.Nonempty then K.max' h + 1 else 0)
  have hdisj : Disjoint s₀ ((Finset.Ico N₀ (N₀ + M)).image u) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨k, hkIco, rfl⟩ := hmem
    have hkK : k ∈ K := by
      rw [Finset.mem_image]
      refine ⟨u k, hx, ?_⟩
      split_ifs with hex
      · exact hu hex.choose_spec
      · exact absurd ⟨k, rfl⟩ hex
    have hkne : K.Nonempty := ⟨k, hkK⟩
    have hle_max := Finset.le_max' K k hkK
    have hN₀ : K.max' hkne + 1 ≤ N₀ := le_trans (by simp [hkne]) (le_max_right _ _)
    rw [Finset.mem_Ico] at hkIco
    omega
  have hbound := hs₀ (s₀ ∪ (Finset.Ico N₀ (N₀ + M)).image u) Finset.subset_union_left
  rw [dist_eq_norm] at hbound
  have hlt : ‖∏ x ∈ s₀ ∪ (Finset.Ico N₀ (N₀ + M)).image u, f x‖ < ‖P‖ + 1 := by
    have htri := norm_add_le (∏ x ∈ s₀ ∪ (Finset.Ico N₀ (N₀ + M)).image u, f x - P) P
    rw [sub_add_cancel] at htri
    linarith
  have hprod : ∏ x ∈ s₀ ∪ (Finset.Ico N₀ (N₀ + M)).image u, f x =
      (∏ x ∈ s₀, f x) * ∏ k ∈ Finset.Ico N₀ (N₀ + M), f (u k) := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ hu h)]
  have hpow : c ^ M ≤ ‖∏ k ∈ Finset.Ico N₀ (N₀ + M), f (u k)‖ := by
    rw [norm_prod]
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, c ≤ ‖f (u k)‖) → c ^ s.card ≤ ∏ k ∈ s, ‖f (u k)‖ := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
        exact mul_le_mul (hs a (Finset.mem_insert_self a t))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
          (pow_nonneg (by linarith) _) (norm_nonneg _)
    have hcard : (Finset.Ico N₀ (N₀ + M)).card = M := by rw [Nat.card_Ico]; omega
    have hpow' := hgen (Finset.Ico N₀ (N₀ + M)) fun k hk ↦
      hle k (le_trans (le_max_left _ _) (Finset.mem_Ico.mp hk).1)
    rwa [hcard] at hpow'
  have hge : ‖P‖ + 1 ≤ ‖∏ x ∈ s₀ ∪ (Finset.Ico N₀ (N₀ + M)).image u, f x‖ := by
    rw [hprod, norm_mul]
    calc ‖P‖ + 1 = ((‖P‖ + 1) / ‖∏ x ∈ s₀, f x‖) * ‖∏ x ∈ s₀, f x‖ := by
          field_simp [hs₀_pos.ne']
      _ ≤ c ^ M * ‖∏ x ∈ s₀, f x‖ := mul_le_mul_of_nonneg_right hM.le hs₀_pos.le
      _ = ‖∏ x ∈ s₀, f x‖ * c ^ M := mul_comm _ _
      _ ≤ ‖∏ x ∈ s₀, f x‖ * ‖∏ k ∈ Finset.Ico N₀ (N₀ + M), f (u k)‖ :=
          mul_le_mul_of_nonneg_left hpow hs₀_pos.le
  linarith

private lemma not_tendsto_cofinite_one_of_norm_le {ι : Type*} (f : ι → ℂ) (u : ℕ → ι)
    (hu : Function.Injective u) {c : ℝ} (hc : c < 1) (N : ℕ) (hle : ∀ k ≥ N, ‖f (u k)‖ ≤ c) :
    ¬ Filter.Tendsto f Filter.cofinite (𝓝 1) := by
  intro ht
  have h1 : Filter.Tendsto (fun k ↦ ‖f (u k)‖) Filter.atTop (𝓝 (1 : ℝ)) := by
    have h2 := (ht.comp hu.tendsto_cofinite).norm
    rwa [norm_one, Nat.cofinite_eq_atTop] at h2
  have h1_le : 1 ≤ c := le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨N, hle⟩)
  linarith

private def rayY2Vec (k : ℕ) : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} :=
  ⟨![((k + 1 : ℕ) : ℤ), ((k + 2 : ℕ) : ℤ)],
    ⟨fun i ↦ by
        fin_cases i
        dsimp
        refine ⟨by rw [abs_of_nonneg (by positivity)]; omega,
          by rw [abs_of_nonneg (by positivity)]; omega⟩,
      by simp; omega⟩,
    by
      rw [isVPV_def, tupleGcd_fin2]
      change Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs ((k + 2 : ℕ) : ℤ).natAbs = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one⟩

@[simp] private lemma rayY2Vec_0 (k : ℕ) : (rayY2Vec k).1 0 = ((k + 1 : ℕ) : ℤ) := rfl
@[simp] private lemma rayY2Vec_1 (k : ℕ) : (rayY2Vec k).1 1 = ((k + 2 : ℕ) : ℤ) := rfl

private lemma rayY2Vec_inj : Function.Injective rayY2Vec := fun a b h ↦ by
  have := congrArg (fun q : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦ q.1 0) h
  rw [rayY2Vec_0, rayY2Vec_0] at this
  omega

/-- Divergence counterexample at `y = 2, z = 3/4` (`‖z‖ < 2`): along the primitive ray family
`![k + 1, k + 2]`, all factors are nonzero and their norms grow exponentially (`≥ 4/3` for
`k ≥ 10`), so the product over `RightPyramidNonzero 1 ∧ IsVPV` is not multipliable. -/
theorem errata_right2D_y2_diverge :
    ‖(3 / 4 : ℂ)‖ < 2 ∧
      ¬ Multipliable (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
        (1 - (2 : ℂ) ^ v.1 0 * (3 / 4 : ℂ) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ))) := by
  refine ⟨by norm_num, ?_⟩
  have hf0 : ∀ v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
      (1 - (2 : ℂ) ^ v.1 0 * (3 / 4 : ℂ) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) ≠ 0 := by
    intro v
    have hv1 : 1 ≤ v.1 1 := v.2.1.2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, v.1 1 = ((m + 1 : ℕ) : ℤ) := ⟨(v.1 1 - 1).toNat, by omega⟩
    have hbase0 : 1 - (2 : ℂ) ^ v.1 0 * (3 / 4 : ℂ) ^ v.1 1 ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ v.1 0 * (3 / 4 : ℂ) ^ v.1 1 = 1 := sub_eq_zero.mp h0 |>.symm
      have heqC : (2 : ℂ) ^ v.1 0 * (3 / 4 : ℂ) ^ (m + 1) = 1 := by
        rwa [hm, zpow_natCast] at heq
      have heqQ : (2 : ℚ) ^ v.1 0 * (3 / 4 : ℚ) ^ (m + 1) = 1 := by
        apply Rat.cast_injective (α := ℂ)
        simpa using heqC
      have hpow4 : (4 : ℚ) ^ (m + 1) ≠ 0 := by positivity
      have hQ : (2 : ℚ) ^ v.1 0 * (3 : ℚ) ^ (m + 1) = (2 : ℚ) ^ (2 * (m + 1)) := by
        rw [div_pow, mul_div_assoc', div_eq_one_iff_eq hpow4] at heqQ
        rw [heqQ, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1)]
      rcases le_or_gt 0 (v.1 0) with hj | hj
      · obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le hj
        rw [hj', zpow_natCast] at hQ
        have hN : 2 ^ j * 3 ^ (m + 1) = 2 ^ (2 * (m + 1)) := by exact_mod_cast hQ
        have hdvd3 : 3 ∣ 2 ^ (2 * (m + 1)) := by
          rw [← hN]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero m)) _
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd3
        omega
      · obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -v.1 0 by omega)
        have hv0 : v.1 0 = -(j : ℤ) := by omega
        rw [hv0, zpow_neg, zpow_natCast] at hQ
        have hN : 3 ^ (m + 1) = 2 ^ (2 * (m + 1) + j) := by
          have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
          have hQ' : (3 : ℚ) ^ (m + 1) = (2 : ℚ) ^ (2 * (m + 1)) * (2 : ℚ) ^ j := by
            rwa [mul_comm ((2 : ℚ) ^ j)⁻¹ _, mul_inv_eq_iff_eq_mul₀ h2j] at hQ
          rw [← pow_add] at hQ'
          exact_mod_cast hQ'
        have hdvd3 : 3 ∣ 2 ^ (2 * (m + 1) + j) := by
          rw [← hN]; exact dvd_pow_self 3 (Nat.succ_ne_zero m)
        have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd3
        omega
    rw [Complex.cpow_def_of_ne_zero hbase0]
    exact Complex.exp_ne_zero _
  have hgrowth : ∀ k ≥ 10, (4 / 3 : ℝ) ^ (k + 2) + 1 ≤ (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have h1 : (4 / 3 : ℝ) ^ (k + 1 + 2) + 1 = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (k + 2) + 1 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      have h2 : (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1 + 1) =
          (3 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1)) := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; ring
      rw [h1, h2]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (k + 2)]
  refine not_multipliable_of_nonzero_norm_ge _ hf0 rayY2Vec rayY2Vec_inj
    (by norm_num : (1 : ℝ) < 4 / 3) 10 fun k hk ↦ ?_
  have hbase : 1 - (2 : ℂ) ^ (rayY2Vec k).1 0 * (3 / 4 : ℂ) ^ (rayY2Vec k).1 1 =
      ((1 - (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    rw [rayY2Vec_0, rayY2Vec_1, zpow_natCast, zpow_natCast]
    have hmul : (2 : ℂ) ^ (k + 1) * (3 / 4 : ℂ) ^ (k + 2) =
        ((3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (3 / 4 : ℂ) (k + 1), ← mul_assoc,
        ← mul_pow, show (2 : ℂ) * (3 / 4 : ℂ) = (3 / 2 : ℂ) by norm_num]
      push_cast; ring
    rw [hmul]; push_cast; rfl
  have hneg : 1 - (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) ≤ -(4 / 3 : ℝ) ^ (k + 2) := by
    linarith [hgrowth k hk]
  have hnorm : ((4 / 3 : ℝ) ^ (k + 2) : ℝ) ≤
      ‖1 - (2 : ℂ) ^ (rayY2Vec k).1 0 * (3 / 4 : ℂ) ^ (rayY2Vec k).1 1‖ := by
    rw [hbase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 4 / 3) (k + 2)])]
    linarith
  have hne : 1 - (2 : ℂ) ^ (rayY2Vec k).1 0 * (3 / 4 : ℂ) ^ (rayY2Vec k).1 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4 / 3) (k + 2)]
  have hexp : ((1 : ℂ) / ((rayY2Vec k).1 1 : ℂ)) = (((1 / (k + 2 : ℝ) : ℝ) : ℂ)) := by
    rw [rayY2Vec_1]; push_cast; rfl
  rw [hexp, Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]
  have hlow : (4 / 3 : ℝ) = ((4 / 3 : ℝ) ^ (k + 2)) ^ (1 / (k + 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_ofNat, mul_one_div_cancel hk0, Real.rpow_one]
  rw [hlow]
  exact Real.rpow_le_rpow (by positivity) hnorm (by positivity)

/-- At `z = 1/2`, the `y → 1` limits of the unit- and alternating-exponent 2D right-hyperpyramid
products over `RightPyramidAll 1` equal `(1 - z) exp(2z / (z - 1))` and
`(1 + z) exp(2z / (1 - z^2))` rather than `exp(z / (z - 1))` and `exp(z / (1 - z^2))`. -/
theorem errata_right2D_y_one_limits :
    (1 - (1 / 2 : ℂ)) * Complex.exp (2 * (1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) ≠
        Complex.exp ((1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) ∧
      (1 + (1 / 2 : ℂ)) * Complex.exp (2 * (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2)) ≠
        Complex.exp ((1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2)) := by
  constructor
  · have h1 : (1 - (1 / 2 : ℂ)) * Complex.exp (2 * (1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) =
        ((1 / 2 * Real.exp (-2) : ℝ) : ℂ) := by
      rw [show 2 * (1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1) = ((-2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp]
      push_cast; ring
    have h2 : Complex.exp ((1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) = ((Real.exp (-1) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    rw [h1, h2]
    intro h
    have heq := Complex.ofReal_injective h
    have hlt : 1 / 2 * Real.exp (-2) < Real.exp (-1) := by
      have hpos : 0 < Real.exp (-1) := Real.exp_pos _
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    exact hlt.ne heq
  · have h1 : (1 + (1 / 2 : ℂ)) * Complex.exp (2 * (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2)) =
        ((3 / 2 * Real.exp (4 / 3) : ℝ) : ℂ) := by
      rw [show 2 * (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2) = ((4 / 3 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp]
      push_cast; ring
    have h2 : Complex.exp ((1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2)) =
        ((Real.exp (2 / 3) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ) ^ 2) = ((2 / 3 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp]
    rw [h1, h2]
    intro h
    have heq := Complex.ofReal_injective h
    have hlt : Real.exp (2 / 3) < 3 / 2 * Real.exp (4 / 3) := by
      have hpos : 0 < Real.exp (2 / 3) := Real.exp_pos _
      have hgt1 : 1 < Real.exp (2 / 3) := Real.one_lt_exp_iff.mpr (by norm_num)
      rw [show (4 / 3 : ℝ) = 2 / 3 + 2 / 3 by norm_num, Real.exp_add]
      nlinarith
    exact hlt.ne heq.symm

/-- At `y = 1/2, z = 1/4`, the repaired `a = 1, b = 0` identity on `RightPyramidNonzero 1` equals
`(4/7)^{4/3} < 1`, whereas the copy-pasted `a = 0, b = 1` right-hand side evaluates to
`(8/7)^{4/3} > 1`. -/
theorem errata_right2D_a1_b0 :
    (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 4 : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ))) ≠
      (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ)) ^ (-(1 - (1 / 4 : ℂ))⁻¹) := by
  rw [rightPyramidNonzero2D_a1_b0_tprod_eq_exp (y := (1 / 2 : ℂ)) (z := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num)]
  have hL : Complex.exp ((Complex.log (1 - (1 / 4 : ℂ) / (1 / 2 : ℂ)) -
      Complex.log (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ))) / (1 - (1 / 4 : ℂ))) =
      ((((4 / 7 : ℝ) ^ (4 / 3 : ℝ)) : ℝ) : ℂ) := by
    have he1 : 1 - (1 / 4 : ℂ) / (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have he2 : 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) = ((7 / 8 : ℝ) : ℂ) := by norm_num
    have he3 : 1 - (1 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [he1, he2, he3, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_exp,
      ← Real.log_div (by norm_num) (by norm_num), show (1 / 2 : ℝ) / (7 / 8) = 4 / 7 by norm_num,
      div_eq_mul_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num,
      ← Real.rpow_def_of_pos (by norm_num)]
  have hR : (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ)) ^ (-(1 - (1 / 4 : ℂ))⁻¹) =
      ((((7 / 8 : ℝ) ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) := by
    have he2 : 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) = ((7 / 8 : ℝ) : ℂ) := by norm_num
    have he3 : -(1 - (1 / 4 : ℂ))⁻¹ = ((-(4 / 3 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [he2, he3, ← Complex.ofReal_cpow (by norm_num)]
  rw [hL, hR]
  intro h
  have heq := Complex.ofReal_injective h
  have hlt1 : (4 / 7 : ℝ) ^ (4 / 3 : ℝ) < 1 := Real.rpow_lt_one (by positivity) (by norm_num)
    (by norm_num)
  have hlt2 : 1 < (7 / 8 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), one_lt_inv₀ (by positivity)]
    exact Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)
  linarith

private def ray4DCornerVec (k : ℕ) :
    {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} :=
  ⟨![-((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ), -((k + 1 : ℕ) : ℤ), ((k + 2 : ℕ) : ℤ)],
    ⟨fun i ↦ by
        fin_cases i <;>
          exact ⟨by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega,
            by dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; omega⟩,
      by simp; omega⟩,
    by
      rw [isVPV_def, tupleGcd_fin4]
      change Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs (Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs
        (Nat.gcd ((k + 1 : ℕ) : ℤ).natAbs ((k + 2 : ℕ) : ℤ).natAbs)) = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      have hcop : (k + 1).gcd (k + 2) = 1 :=
        (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one
      rw [hcop, Nat.gcd_one_right, Nat.gcd_one_right]⟩

@[simp] private lemma ray4DCornerVec_0 (k : ℕ) :
    (ray4DCornerVec k).1 0 = -((k + 1 : ℕ) : ℤ) := rfl
@[simp] private lemma ray4DCornerVec_1 (k : ℕ) :
    (ray4DCornerVec k).1 1 = -((k + 1 : ℕ) : ℤ) := rfl
@[simp] private lemma ray4DCornerVec_2 (k : ℕ) :
    (ray4DCornerVec k).1 2 = -((k + 1 : ℕ) : ℤ) := rfl
@[simp] private lemma ray4DCornerVec_3 (k : ℕ) :
    (ray4DCornerVec k).1 3 = ((k + 2 : ℕ) : ℤ) := rfl

private lemma ray4DCornerVec_inj : Function.Injective ray4DCornerVec := fun a b h ↦ by
  have := congrArg (fun q : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦ q.1 3) h
  rw [ray4DCornerVec_3, ray4DCornerVec_3] at this
  omega

/-- Convergence domain errata for 3D and 4D right-hyperpyramid products:
1. The claimed domain `0 < |x|, |1/x| < |z| < 1` is empty (`|x| * |1/x| = 1 < |z|^2 < 1`).
2. At `w = x = y = z = 1/2` (all `< 1`), the 4D product over `RightPyramidNonzero 3 ∧ IsVPV`
   fails the necessary factor convergence `f → 1` along `cofinite` (the norms along
   `![-(k + 1), -(k + 1), -(k + 1), k + 2]` are `≤ 1/2`), and the pole at `![-1, -1, 1, 1]`
   forces any `HasProd` limit to vanish (`P = 0`). -/
theorem errata_right_convergence_domain :
    (¬ ∃ x z : ℂ, 0 < ‖x‖ ∧ ‖x‖ < ‖z‖ ∧ ‖1 / x‖ < ‖z‖ ∧ ‖z‖ < 1) ∧
      (¬ Filter.Tendsto (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦
          (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
            (1 / 2 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)))
          Filter.cofinite (𝓝 1)) ∧
      (∀ P : ℂ,
        HasProd (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦
            (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 * (1 / 2 : ℂ) ^ v.1 2 *
              (1 / 2 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ))) P →
          P = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, z, hx0, hxz, h1x, hz1⟩
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx0
    have hmul : ‖x‖ * ‖1 / x‖ = 1 := by
      rw [← norm_mul, mul_one_div_cancel hx_ne, norm_one]
    have hsq : ‖z‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    have hgt : 1 < ‖z‖ * ‖z‖ := by
      have := mul_lt_mul hxz h1x.le (norm_pos_iff.mpr (one_div_ne_zero hx_ne)) (norm_nonneg z)
      linarith
    linarith
  · refine not_tendsto_cofinite_one_of_norm_le _ ray4DCornerVec ray4DCornerVec_inj
        (by norm_num : (1 / 2 : ℝ) < 1) 2 fun k hk ↦ ?_
    have hmon : (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 0 * (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 1 *
        (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 2 * (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 3 =
        ((2 ^ (2 * k + 1) : ℝ) : ℂ) := by
      rw [ray4DCornerVec_0, ray4DCornerVec_1, ray4DCornerVec_2, ray4DCornerVec_3, zpow_neg,
        zpow_natCast, zpow_natCast]
      have hinv : ((1 / 2 : ℂ) ^ (k + 1))⁻¹ = (2 : ℂ) ^ (k + 1) := by
        rw [← inv_pow]; norm_num
      rw [hinv, show (1 / 2 : ℂ) ^ (k + 2) = ((2 : ℂ) ^ (k + 2))⁻¹ by rw [← inv_pow]; norm_num]
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have hpow : (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) *
          ((2 : ℂ) ^ (k + 2))⁻¹ = (2 : ℂ) ^ (2 * k + 1) := by
        rw [← pow_add, ← pow_add, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ h2ne), ← pow_add,
          show (k + 1) + (k + 1) + (k + 1) = (2 * k + 1) + (k + 2) by omega]
      rw [hpow]; push_cast; rfl
    have hsub_ge : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (2 * k + 1) - 1 := by
      have hpow : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2k : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
        rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      linarith
    have hnorm : ‖1 / (1 - (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 0 *
          (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 1 * (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 2 *
          (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 3)‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      rw [hmon, show (1 : ℂ) / (1 - ((2 ^ (2 * k + 1) : ℝ) : ℂ)) =
        ((1 / (1 - (2 : ℝ) ^ (2 * k + 1)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonpos (by linarith [show (1 : ℝ) ≤ 2 ^ (k + 2) from one_le_pow₀ (by norm_num)]),
        show -(1 - (2 : ℝ) ^ (2 * k + 1)) = (2 : ℝ) ^ (2 * k + 1) - 1 by ring]
      simp only [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hsub_ge
    have hne : 1 / (1 - (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 0 *
        (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 1 * (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 2 *
        (1 / 2 : ℂ) ^ (ray4DCornerVec k).1 3) ≠ 0 := by
      rw [hmon, one_div]
      refine inv_ne_zero fun h0 ↦ ?_
      have h0' := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at h0'
      linarith [show (2 : ℝ) ≤ 2 ^ (2 * k + 1) from by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * k + 1)]
    have hexp : ((1 : ℂ) / ((ray4DCornerVec k).1 3 : ℂ)) =
        (((1 / (k + 2 : ℝ) : ℝ) : ℂ)) := by
      rw [ray4DCornerVec_3]; push_cast; rfl
    rw [hexp, Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one]
    have hup : ((1 / 2 : ℝ) ^ (k + 2)) ^ (1 / (k + 2 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_ofNat, mul_one_div_cancel hk0, Real.rpow_one]
    rw [← hup]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
  · intro P hP
    let v₀ : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} :=
      ⟨![-1, -1, 1, 1], ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩,
        by rw [isVPV_def, tupleGcd_fin4]; decide⟩
    have hv₀ : (1 / (1 - (1 / 2 : ℂ) ^ v₀.1 0 * (1 / 2 : ℂ) ^ v₀.1 1 *
        (1 / 2 : ℂ) ^ v₀.1 2 * (1 / 2 : ℂ) ^ v₀.1 3)) ^ ((1 : ℂ) / (v₀.1 3 : ℂ)) = 0 := by
      simp [v₀]
    have ht0 : Filter.Tendsto
        (fun s : Finset {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v} ↦
          ∏ v ∈ s, (1 / (1 - (1 / 2 : ℂ) ^ v.1 0 * (1 / 2 : ℂ) ^ v.1 1 *
            (1 / 2 : ℂ) ^ v.1 2 * (1 / 2 : ℂ) ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)))
        Filter.atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨{v₀}, fun t ht ↦ ?_⟩)
      exact (Finset.prod_eq_zero (ht (Finset.mem_singleton_self v₀)) hv₀).symm
    exact tendsto_nhds_unique hP ht0

/-- At `w = x = y = 1/2`, the `z^1 / 1!` coefficient of the 4D Campbell determinant series is
`343 / 8` rather than `1`. -/
theorem errata_right4D_det_z1 :
    (campbellExpMatrix (rightAll4DKernel (1 / 2) (1 / 2) (1 / 2)) 1).det / ((1 : ℕ)! : ℂ) =
        343 / 8 ∧
      (343 / 8 : ℂ) ≠ 1 := by
  rw [det_campbellExpMatrix_rightAll4D_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  constructor <;> norm_num

/-- Counterexample to the printed `k = 2` layer of diagram `\eqref{21.09ra}` (`main.tex` line
1708): `(1, 3, 2)` lies outside `RightPyramidAll 2`, `(2, 0, 2)` is duplicated, and true VPVs
`![1, 0, 2]` and `![2, 1, 2]` in `rightAllLayer 2 2` are omitted (`15 ≠ 16` bolded). -/
theorem errata_21_09ra_diagram :
    ((true, (1, 3, 2)) ∈ diagram21_09raLayer2Printed ∧ ![1, 3, 2] ∉ RightPyramidAll 2) ∧
      diagram21_09raLayer2Printed.count (false, (2, 0, 2)) = 2 ∧
      (∀ b : Bool, (b, (1, 0, 2)) ∉ diagram21_09raLayer2Printed ∧
        (b, (2, 1, 2)) ∉ diagram21_09raLayer2Printed) ∧
      (![1, 0, 2] ∈ rightAllLayer 2 2 ∧ IsVPV ![1, 0, 2]) ∧
      (![2, 1, 2] ∈ rightAllLayer 2 2 ∧ IsVPV ![2, 1, 2]) ∧
      (diagram21_09raLayer2Printed.filter fun e ↦ e.1).length ≠
        #{a ∈ rightAllLayer 2 2 | IsVPV a} := by
  have h := diagram21_09ra_layer2_mismatch
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
  decide

/-! ### 7. Section 9 Research Exercises (Studies 1–3) -/

/-- Counterexample to the finite upper bound `b ≤ 1` in Study 1: at `y = z = 1/2`, the finite
sum over `0 ≤ a < b ≤ 1, gcd(a, b) = 1` equals `1`, whereas the unbounded `UpperWedgeVPV` sum
equals `(1/2) / ((1 - 1/2)(1 - 1/4)) = 4/3 ≠ 1`. -/
theorem errata_study1_index_bound :
    (∑' p : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ p.2 ≤ 1},
        (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2 /
          (1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)) = 1 ∧
      (∑' p : UpperWedgeVPV, (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2 /
          (1 - (1 / 2 : ℂ) ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2)) = 4 / 3 ∧
      (1 : ℂ) ≠ 4 / 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [tsum_eq_single (⟨(0, 1), by simp⟩ :
        {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ p.1 < p.2 ∧ p.2 ≤ 1}) fun p hp ↦ ?_]
    · norm_num
    · exfalso
      have h1 : p.1.1 = 0 := by have := p.2.2.1; have := p.2.2.2; omega
      have h2 : p.1.2 = 1 := by have := p.2.2.1; have := p.2.2.2; omega
      exact hp (Subtype.ext (Prod.ext h1 h2))
  · rw [study1_upperWedge (y := (1 / 2 : ℂ)) (z := (1 / 2 : ℂ)) (by norm_num) (by norm_num)]
    norm_num

/-- Counterexample to the finite upper bound `b ≤ 2` in Study 2: at `y = z = 2`, the finite
sum over `1 ≤ a < b ≤ 2, gcd(a, b) = 1` equals `1/4`, differing from both `riemannZeta 2^2 /
riemannZeta 4 = 5/2` and the unbounded `StrictUpperPairVPV` sum `3/4`. -/
theorem errata_study2_index_bound :
    (∑' p : {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2},
        1 / ((p.1.1 : ℂ) ^ (2 : ℂ) * (p.1.2 : ℂ) ^ (2 : ℂ))) = 1 / 4 ∧
      (riemannZeta 2 * riemannZeta 2 / riemannZeta 4 = 5 / 2) ∧
      (∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℂ) * (p.1.2 : ℂ) ^ (2 : ℂ))) = 3 / 4 ∧
      (1 / 4 : ℂ) ≠ 5 / 2 ∧
      (1 / 4 : ℂ) ≠ 3 / 4 := by
  have hzeta : riemannZeta 2 * riemannZeta 2 / riemannZeta 4 = 5 / 2 := by
    rw [riemannZeta_two, riemannZeta_four]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; norm_num
  have hstrict :
      (∑' p : StrictUpperPairVPV, 1 / ((p.1.1 : ℂ) ^ (2 : ℂ) * (p.1.2 : ℂ) ^ (2 : ℂ))) = 3 / 4 :=
    by
    have h := study2_strictUpperPair_diag (s := 2) (by norm_num)
    rw [show (2 * (2 : ℂ)) = 4 by norm_num, sq, hzeta] at h
    rw [h]; norm_num
  refine ⟨?_, hzeta, hstrict, by norm_num, by norm_num⟩
  rw [tsum_eq_single (⟨(1, 2), by decide⟩ :
      {p : ℕ × ℕ // Nat.Coprime p.1 p.2 ∧ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2}) fun p hp ↦ ?_]
  · norm_num
  · exfalso
    have h1 : p.1.1 = 1 := by
      have := p.2.2.1; have := p.2.2.2.1; have := p.2.2.2.2; omega
    have h2 : p.1.2 = 2 := by
      have := p.2.2.1; have := p.2.2.2.1; have := p.2.2.2.2; omega
    exact hp (Subtype.ext (Prod.ext h1 h2))

/-- Counterexamples to the Study 3 claims:
1. At `n = 2`, the constant summand `1 / (3^2 * 2^2 - 1) = 1/35` and the `UpperWedgeVPV` sum
   `12/35` both differ from `2^{-2} / ((1 - 3^{-2})(1 - 2^{-2})) = 3/8`.
2. At `z = 1/2`, the diagonal `UpperWedgeVPV` sum is `4/3 ≠ 2 = z / (1 - z)^2`.
3. At `θ = π/6`, both the `tan^2(θ)` diagonal sum (`9/16`) and the `sin^2(θ)` diagonal sum
   (`16/45`) differ from `1 / cos^2(π/6) = 4/3`. -/
theorem errata_study3_claims :
    (1 / ((3 : ℂ) ^ (2 : ℂ) * (2 : ℂ) ^ (2 : ℂ) - 1) = 1 / 35) ∧
      ((2 : ℂ) ^ (-(2 : ℂ)) / ((1 - (3 : ℂ) ^ (-(2 : ℂ))) * (1 - (2 : ℂ) ^ (-(2 : ℂ)))) =
        3 / 8) ∧
      ((∑' p : UpperWedgeVPV,
          1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * 2) * (2 : ℂ) ^ ((p.1.2 : ℂ) * 2) - 1)) = 12 / 35) ∧
      (1 / 35 : ℂ) ≠ 3 / 8 ∧ (12 / 35 : ℂ) ≠ 3 / 8 ∧
      (∑' p : UpperWedgeVPV,
          (1 / 2 : ℂ) ^ (p.1.1 + p.1.2) / (1 - (1 / 2 : ℂ) ^ (p.1.1 + p.1.2))) = 4 / 3 ∧
      (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ)) ^ 2 = 2 ∧
      (4 / 3 : ℂ) ≠ 2 ∧
      (∑' p : UpperWedgeVPV, (Real.tan (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2) /
          (1 - (Real.tan (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2))) = 9 / 16 ∧
      (∑' p : UpperWedgeVPV, (Real.sin (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2) /
          (1 - (Real.sin (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2))) = 16 / 45 ∧
      1 / Real.cos (Real.pi / 6) ^ 2 = 4 / 3 ∧
      (9 / 16 : ℝ) ≠ 4 / 3 ∧ (16 / 45 : ℝ) ≠ 4 / 3 := by
  have hpow1 : 1 / ((3 : ℂ) ^ (2 : ℂ) * (2 : ℂ) ^ (2 : ℂ) - 1) = 1 / 35 := by norm_num
  have hpow2 :
      (2 : ℂ) ^ (-(2 : ℂ)) / ((1 - (3 : ℂ) ^ (-(2 : ℂ))) * (1 - (2 : ℂ) ^ (-(2 : ℂ)))) =
        3 / 8 := by
    rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, Complex.cpow_intCast]
    norm_num
  have hpow3 :
      (∑' p : UpperWedgeVPV,
          1 / ((3 : ℂ) ^ ((p.1.1 : ℂ) * 2) * (2 : ℂ) ^ ((p.1.2 : ℂ) * 2) - 1)) = 12 / 35 := by
    rw [study3_pow3_pow2_upperWedge (s := 2) (by norm_num),
      show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, Complex.cpow_intCast]
    norm_num
  have hdiag :
      (∑' p : UpperWedgeVPV,
          (1 / 2 : ℂ) ^ (p.1.1 + p.1.2) / (1 - (1 / 2 : ℂ) ^ (p.1.1 + p.1.2))) = 4 / 3 := by
    rw [study3_diagonal_z (z := (1 / 2 : ℂ)) (by norm_num)]
    norm_num
  have htan2 : Real.tan (Real.pi / 6) ^ 2 = 1 / 3 := by
    rw [Real.tan_pi_div_six, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsin2 : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by
    rw [Real.sin_pi_div_six]; norm_num
  have hcos2 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := Real.sq_cos_pi_div_six
  have htan_sum :
      (∑' p : UpperWedgeVPV, (Real.tan (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2) /
          (1 - (Real.tan (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2))) = 9 / 16 := by
    rw [study3_tan_sq_diag (by rw [htan2]; norm_num), htan2,
      show Real.tan (Real.pi / 6) ^ 4 = (Real.tan (Real.pi / 6) ^ 2) ^ 2 by ring, htan2]
    norm_num
  have hsin_sum :
      (∑' p : UpperWedgeVPV, (Real.sin (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2) /
          (1 - (Real.sin (Real.pi / 6) ^ 2) ^ (p.1.1 + p.1.2))) = 16 / 45 := by
    rw [study3_sin_sq_diag (by
      intro h0
      have h := Real.sq_cos_pi_div_six
      rw [h0] at h
      norm_num at h),
      htan2, show Real.sin (Real.pi / 6) ^ 4 = (Real.sin (Real.pi / 6) ^ 2) ^ 2 by ring, hsin2]
    norm_num
  have hcos_inv : 1 / Real.cos (Real.pi / 6) ^ 2 = 4 / 3 := by rw [hcos2]; norm_num
  exact ⟨hpow1, hpow2, hpow3, by norm_num, by norm_num, hdiag, by norm_num, by norm_num,
    htan_sum, hsin_sum, hcos_inv, by norm_num, by norm_num⟩

end Papers.arxiv_2309_16094
