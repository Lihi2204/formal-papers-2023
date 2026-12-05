module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
public import Papers.arxiv_2311_12568.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.Matrix.WeylInequalities
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2311_12568.Charpoly
import Papers.arxiv_2311_12568.Equidistribution
import Papers.arxiv_2311_12568.LimitCase
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Weyl Eigenvalue and Singular-Value Distributions, Weak Clustering, and Quasi-Normality

This module formalizes under standard Lean axioms the Weyl distribution theorems, essential-range
weak-clustering bridge, non-normality, and asymptotic quasi-normality analysis from Section 5 of
*The $\beta$ Maps: Strong Clustering and Distribution Results on the Complex Unit Circle*:

- **Weyl eigenvalue distribution ($|\beta| \ge 1$)**: `isWeylEigenDistributed_betaMatrix`, handling
  $\beta \ne 1$ via `charPolyBeta` and $\beta = 1$ via $p_{m+1}(X) = X \cdot \chi(X_m)$.
- **Rank-one singular-value interlacing and Weyl singular-value distribution**: general rank-one
  interlacing `singularValues_succ_le_of_finrank_range_sub_le_one`, exact unit singular values
  `singularValues_betaMatrix_eq_one` for $1 \le i < n - 2$, `svOutlierCountPt_betaMatrix_le_three`,
  `isStronglySVClusteredPt_one_betaMatrix`, and `isWeylSVDistributed_one_betaMatrix`
  ($\beta \in \mathbb{C}$, in particular $\beta \ne 0$).
- **Sharpness counterexample ($\beta = 2, n = 4$)**: $B_4(2)$ has three singular values distinct
  from $1$ (`card_singularValues_ne_one_betaMatrix_two_four`,
  `exists_eps_svOutlierCountPt_betaMatrix_two_four_eq_three`).
- **Essential range and Weyl-to-weak-clustering bridge**: `essentialRangeOnIcc`,
  `essentialRangeRealOnIcc`, exact identification on $S^1$ (`essentialRangeOnIcc_expPosSymbol_eq`),
  general Weyl-to-weak-clustering bridges, and corollaries for $\{B_n\}$.
- **Non-normality, Schur characterization, and quasi-normality**:
  `not_isStarNormal_betaMatrix_of_three_le`, `not_isStarNormal_betaMatrix_of_one_le_real`,
  the $n = 2$ complex normal boundary witness `isStarNormal_betaMatrix_two_exp_pi_div_three`,
  `isStarNormal_iff_singularValues_eq_eigenModuli`, `tendsto_eigenModuli_weyl_one`, and
  `tendsto_singularValues_sub_eigenModuli_zero`.

## Main declarations

- `isWeylEigenDistributed_betaMatrix`, `singularValues_succ_le_of_finrank_range_sub_le_one`,
  `singularValues_betaMatrix_eq_one`, `svOutlierCountPt_betaMatrix_le_three`,
  `isStronglySVClusteredPt_one_betaMatrix`, `isWeylSVDistributed_one_betaMatrix`.
- `card_singularValues_ne_one_betaMatrix_two_four`,
  `exists_eps_svOutlierCountPt_betaMatrix_two_four_eq_three`,
  `exists_eps_not_svOutlierCountPt_betaMatrix_two_four_le_two`.
- `essentialRangeOnIcc`, `isClosed_essentialRangeOnIcc`, `essentialRangeOnIcc_expPosSymbol_eq`,
  `essentialRangeRealOnIcc`, `isClosed_essentialRangeRealOnIcc`,
  `isWeaklyClustered_essentialRangeOnIcc_of_isWeylEigenDistributed`,
  `isWeaklySVClustered_essentialRangeRealOnIcc_of_isWeylSVDistributed`,
  `isWeaklyClustered_betaMatrix_of_isWeylEigenDistributed`,
  `isWeaklySVClusteredPt_one_betaMatrix_of_isWeylSVDistributed`.
- `not_isStarNormal_betaMatrix_of_three_le`, `not_isStarNormal_betaMatrix_of_one_le_real`,
  `isStarNormal_betaMatrix_two_exp_pi_div_three`,
  `isStarNormal_iff_singularValues_eq_eigenModuli`, `tendsto_eigenModuli_weyl_one`,
  `tendsto_singularValues_sub_eigenModuli_zero`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 5,
lines 558–603):
- `\label{Weyl-distributions}`: `isWeylEigenDistributed_betaMatrix`,
  `singularValues_succ_le_of_finrank_range_sub_le_one`, `singularValues_betaMatrix_eq_one`,
  `svOutlierCountPt_betaMatrix_le_three`, `isStronglySVClusteredPt_one_betaMatrix`,
  `isWeylSVDistributed_one_betaMatrix`.
- `\label{Obs-Weyl1}`: `essentialRangeOnIcc`, `essentialRangeRealOnIcc`,
  `isWeaklyClustered_essentialRangeOnIcc_of_isWeylEigenDistributed`,
  `isWeaklySVClustered_essentialRangeRealOnIcc_of_isWeylSVDistributed`,
  `isWeaklyClustered_betaMatrix_of_isWeylEigenDistributed`,
  `isWeaklySVClusteredPt_one_betaMatrix_of_isWeylSVDistributed`.
- `\label{Obs-Weyl2}`: `not_isStarNormal_betaMatrix_of_three_le`,
  `not_isStarNormal_betaMatrix_of_one_le_real`, `isStarNormal_betaMatrix_two_exp_pi_div_three`,
  `isStarNormal_iff_singularValues_eq_eigenModuli`, `tendsto_eigenModuli_weyl_one`,
  `tendsto_singularValues_sub_eigenModuli_zero`.

## Formalization Notes

In `Beta-matrix-sequence.tex`, Section 5 (line 588), the proof of
`\label{Weyl-distributions}` states that for any $\beta \neq 0$ all singular values of $B_n$ equal
$1$ except for at most two possible outliers. Because $T_n(e^{\mathrm{i}\theta})$ has $1$ as a
singular value of multiplicity $n - 1$ (and $0$ of multiplicity $1$), a rank-$1$ perturbation only
forces $\sigma_i(B_n) = 1$ for $1 \le i \le n - 3$ (leaving up to three possible outliers at
indices $0$, $n - 2$, $n - 1$; `svOutlierCountPt_betaMatrix_le_three`). At the standing-assumption
example $\beta = 2$, $n = 4$, the $1$-eigenspace of $B_4(2)^* B_4(2)$ is $1$-dimensional, so
$B_4(2)$ has three singular values distinct from $1$
(`card_singularValues_ne_one_betaMatrix_two_four`,
`exists_eps_svOutlierCountPt_betaMatrix_two_four_eq_three`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter MeasureTheory Metric Topology
open scoped Matrix NNReal Polynomial Matrix.Norms.Frobenius

/-! ### Common Limit, Boundedness, and Clustering-to-Weyl Helpers -/

private lemma tendsto_one_div_nat_complex :
    Tendsto (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcast : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) = fun n : ℕ ↦ (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    ext n; push_cast; rfl
  rw [hcast]
  simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)

private lemma exists_norm_le_of_isBounded_support_proper {α : Type*} [PseudoMetricSpace α]
    [ProperSpace α] (x₀ : α) {F : α → ℂ} (hF : Continuous F)
    (hF_supp : Bornology.IsBounded (Function.support F)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : α, ‖F x‖ ≤ B := by
  obtain ⟨R, hR⟩ := hF_supp.subset_closedBall x₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (max 0 R)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 B, le_max_left 0 B, fun x ↦ ?_⟩
  by_cases hx : x ∈ Function.support F
  · exact (hB x (Metric.closedBall_subset_closedBall (le_max_right 0 R) (hR hx))).trans
      (le_max_right 0 B)
  · simp only [Function.mem_support, not_not] at hx
    rw [hx, norm_zero]; exact le_max_left 0 B

private lemma tendsto_sum_map_of_tendsto_outlierCount {α : Type*} [PseudoMetricSpace α]
    (c : α) (f : (n : ℕ) → Fin n → α)
    (hcount : ∀ δ > 0, Tendsto (fun n : ℕ ↦
      ((Finset.univ.filter fun j : Fin n ↦ δ < dist (f n j) c).card : ℝ) / (n : ℝ))
      atTop (𝓝 0))
    {F : α → ℂ} (hF : Continuous F)
    (hB_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : α, ‖F x‖ ≤ B) :
    Tendsto (fun n : ℕ ↦ (∑ j : Fin n, F (f n j)) / (n : ℂ)) atTop (𝓝 (F c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, _, hB⟩ := hB_bdd
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := c))
    (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hcount (δ / 2) (by positivity)))
    (ε / (2 * (2 * B + 1))) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (∑ j : Fin n, F (f n j)) / (n : ℂ) - F c =
      (∑ j : Fin n, (F (f n j) - F c)) / (n : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hnc_ne]
  rw [Complex.dist_eq, hdiff, norm_div, Complex.norm_natCast, div_lt_iff₀ hnpos]
  let S_out : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ δ / 2 < dist (f n j) c
  have hsplit : ∑ j : Fin n, ‖F (f n j) - F c‖ =
      (∑ j ∈ S_out, ‖F (f n j) - F c‖) + (∑ j ∈ S_outᶜ, ‖F (f n j) - F c‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ δ / 2 < dist (f n j) c) (f := fun j : Fin n ↦ ‖F (f n j) - F c‖)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp [S_out]
  have h_out_le : ∑ j ∈ S_out, ‖F (f n j) - F c‖ ≤ (S_out.card : ℝ) * (2 * B) := by
    calc ∑ j ∈ S_out, ‖F (f n j) - F c‖
        ≤ ∑ _j ∈ S_out, (2 * B) := Finset.sum_le_sum fun j _ ↦
          (norm_sub_le _ _).trans ((add_le_add (hB (f n j)) (hB c)).trans_eq (two_mul B).symm)
      _ = (S_out.card : ℝ) * (2 * B) := by simp
  have h_in_le : ∑ j ∈ S_outᶜ, ‖F (f n j) - F c‖ ≤ (n : ℝ) * (ε / 2) := by
    calc ∑ j ∈ S_outᶜ, ‖F (f n j) - F c‖
        ≤ ∑ _j ∈ S_outᶜ, (ε / 2) := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_compl, Finset.mem_filter] at hj
          have hle : dist (f n j) c ≤ δ / 2 := not_lt.mp fun hlt ↦ hj ⟨Finset.mem_univ j, hlt⟩
          rw [← Complex.dist_eq]; exact (hδ (hle.trans_lt (half_lt_self hδ_pos))).le
      _ = (S_outᶜ.card : ℝ) * (ε / 2) := by simp
      _ ≤ (n : ℝ) * (ε / 2) := by
          gcongr; exact_mod_cast (Finset.card_le_univ S_outᶜ).trans_eq (Finset.card_fin n)
  have hcount_lt : (S_out.card : ℝ) / (n : ℝ) < ε / (2 * (2 * B + 1)) := by
    have hn_dist := hN n hnN; rw [Real.dist_eq, sub_zero] at hn_dist
    have hnonneg : 0 ≤ (S_out.card : ℝ) / (n : ℝ) := by positivity
    simpa only [S_out, abs_of_nonneg hnonneg] using hn_dist
  have h1 : (S_out.card : ℝ) * (2 * B) < (n : ℝ) * (ε / 2) := by
    have hmul := (div_lt_iff₀ hnpos).mp hcount_lt
    calc (S_out.card : ℝ) * (2 * B)
        ≤ (S_out.card : ℝ) * (2 * B + 1) := by gcongr; linarith
      _ < (ε / (2 * (2 * B + 1)) * (n : ℝ)) * (2 * B + 1) :=
          mul_lt_mul_of_pos_right hmul (by positivity)
      _ = (n : ℝ) * (ε / 2) := by
          have h2B : 2 * B + 1 ≠ 0 := by positivity
          field_simp [h2B]
  calc ‖∑ j : Fin n, (F (f n j) - F c)‖
      ≤ ∑ j : Fin n, ‖F (f n j) - F c‖ := norm_sum_le _ _
    _ = (∑ j ∈ S_out, ‖F (f n j) - F c‖) + (∑ j ∈ S_outᶜ, ‖F (f n j) - F c‖) := hsplit
    _ ≤ (S_out.card : ℝ) * (2 * B) + (n : ℝ) * (ε / 2) := add_le_add h_out_le h_in_le
    _ < (n : ℝ) * (ε / 2) + (n : ℝ) * (ε / 2) := add_lt_add_of_lt_of_le h1 le_rfl
    _ = ε * (n : ℝ) := by ring

/-! ### 1. Weyl Eigenvalue Distribution for $|\beta| \ge 1$ -/

section WeylEigen

private lemma coeff_zero_charpoly_limitCoreMatrix {m : ℕ} (hm : 1 ≤ m) :
    (limitCoreMatrix m).charpoly.coeff 0 = -1 := by
  rw [charpoly_limitCoreMatrix, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (by omega)]
  have hsum : (∑ k ∈ Finset.range m, Polynomial.C ((k + 1 : ℂ)) * Polynomial.X ^ k).coeff 0 =
      (1 : ℂ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hm) hmem
  rw [hsum, zero_sub]

private lemma l1Norm_charpoly_limitCoreMatrix_le (m : ℕ) :
    (limitCoreMatrix m).charpoly.l1Norm ≤ ((m : ℝ) + 1) ^ 2 := by
  rw [charpoly_limitCoreMatrix]
  refine (Polynomial.l1Norm_sub_le _ _).trans ?_
  have hsum_le :
      (∑ k ∈ Finset.range m, Polynomial.C ((k + 1 : ℂ)) * Polynomial.X ^ k).l1Norm ≤
        (m : ℝ) ^ 2 := by
    refine (Polynomial.l1Norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range m, (Polynomial.C ((k + 1 : ℂ)) * Polynomial.X ^ k).l1Norm
          = ∑ k ∈ Finset.range m, ((k + 1 : ℝ)) := Finset.sum_congr rfl fun k _ ↦ by
              rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.l1Norm_monomial]
              have hcast : ((k : ℂ) + 1) = (((k + 1 : ℝ) : ℂ)) := by push_cast; rfl
              rw [hcast, Complex.norm_of_nonneg (by positivity)]
      _ ≤ ∑ _k ∈ Finset.range m, (m : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ by exact_mod_cast Finset.mem_range.mp hk
      _ = (m : ℝ) ^ 2 := by simp [sq]
  have hpow : ((Polynomial.X : ℂ[X]) ^ m).l1Norm = 1 := Polynomial.l1Norm_X_pow m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [add_le_add hpow.le hsum_le]

private lemma isWeylEigenDistributed_betaMatrix_ne_one {β : ℂ} (hβ : 1 ≤ ‖β‖) (hβ1 : β ≠ 1) :
    IsWeylEigenDistributed (betaMatrix β) expPosSymbol := by
  rw [isWeylEigenDistributed_def]
  intro F hF hF_supp
  let P : ℕ → ℂ[X] := fun n ↦ (betaMatrix β n).charpoly
  have hc₀_pos : 0 < ‖1 - β⁻¹‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hβ1 (inv_eq_one.mp h.symm))
  have h0 : ∀ᶠ n in atTop, ‖1 - β⁻¹‖ ≤ ‖(P n).coeff 0‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [P]; rw [coeff_zero_charpoly_betaMatrix hn]
  have hdeg : ∀ᶠ n in atTop, n ≤ (P n).natDegree + 1 :=
    Eventually.of_forall fun n ↦ by
      dsimp only [P]; rw [charpoly_betaMatrix, natDegree_charPolyBeta]; omega
  have hl1 : ∀ᶠ n in atTop, (P n).l1Norm ≤ (1 : ℝ) * ((n : ℝ) + 1) ^ 2 :=
    Eventually.of_forall fun n ↦ by
      dsimp only [P]; rw [charpoly_betaMatrix, one_mul]; exact l1Norm_charPolyBeta_le hβ n
  have ht := tendsto_roots_sum_div_of_monic_l1Norm
    (Eventually.of_forall fun n ↦ Matrix.charpoly_monic _) hc₀_pos h0 hdeg hl1 hF hF_supp
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [P]; rw [charpoly_betaMatrix, natDegree_charPolyBeta]

private lemma isWeylEigenDistributed_betaMatrix_one :
    IsWeylEigenDistributed (betaMatrix 1) expPosSymbol := by
  rw [isWeylEigenDistributed_def]
  intro F hF hF_supp
  let Q : ℕ → ℂ[X] := fun n ↦ (limitCoreMatrix (n - 1)).charpoly
  have h0 : ∀ᶠ n in atTop, (1 : ℝ) ≤ ‖(Q n).coeff 0‖ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Q]; rw [coeff_zero_charpoly_limitCoreMatrix (by omega), norm_neg, norm_one]
  have hdeg : ∀ᶠ n in atTop, n ≤ (Q n).natDegree + 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Q]; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hl1 : ∀ᶠ n in atTop, (Q n).l1Norm ≤ (1 : ℝ) * ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Q]; rw [one_mul]
    refine (l1Norm_charpoly_limitCoreMatrix_le (n - 1)).trans ?_
    have hm_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnonneg : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by positivity
    nlinarith
  have htQ := tendsto_roots_sum_div_of_monic_l1Norm
    (Eventually.of_forall fun n ↦ Matrix.charpoly_monic _) zero_lt_one h0 hdeg hl1 hF hF_supp
  have hF0_lim : Tendsto (fun n : ℕ ↦ F 0 / (n : ℂ)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ F 0 / (n : ℂ)) = fun n : ℕ ↦ F 0 * ((1 : ℂ) / (n : ℂ)) by
      ext n; rw [mul_one_div]]
    simpa using tendsto_const_nhds.mul tendsto_one_div_nat_complex
  have hratio_lim : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℂ) / (n : ℂ))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℂ) - (1 : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_nat_complex
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hne]
  have hlim := hF0_lim.add (hratio_lim.mul htQ)
  simp only [zero_add, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hmul_ne : Polynomial.X * (limitCoreMatrix m).charpoly ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Matrix.charpoly_monic _).ne_zero
  have hroots : (betaMatrix 1 (m + 1)).charpoly.roots =
      {(0 : ℂ)} + (limitCoreMatrix m).charpoly.roots := by
    rw [charpoly_betaMatrix_one m, Polynomial.roots_mul hmul_ne, Polynomial.roots_X]
  have hdegQ : (limitCoreMatrix m).charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hroots, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Nat.succ_sub_one, hdegQ, add_div]
  congr 1; field_simp [hm_ne, hm1_ne]

/-- **Weyl eigenvalue distribution of $\{B_n\}$** for $|\beta| \ge 1$: for every continuous
bounded-support function $F : \mathbb{C} \to \mathbb{C}$, the empirical average of $F$ over the
eigenvalues of $B_n$ converges to $\frac{1}{2\pi}\int_{-\pi}^{\pi} F(e^{\mathrm{i}\theta})\,
\mathrm{d}\theta$. -/
theorem isWeylEigenDistributed_betaMatrix {β : ℂ} (hβ : 1 ≤ ‖β‖) :
    IsWeylEigenDistributed (betaMatrix β) expPosSymbol := by
  by_cases hβ1 : β = 1
  · subst hβ1
    exact isWeylEigenDistributed_betaMatrix_one
  · exact isWeylEigenDistributed_betaMatrix_ne_one hβ hβ1

end WeylEigen

/-! ### 2. Rank-One Singular-Value Interlacing, Part 2, and Line 588 Counterexample -/

section SingularValueInterlacing

private lemma range_sub_symm {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (A B : E →ₗ[𝕜] F) :
    LinearMap.range (A - B) = LinearMap.range (B - A) := by
  ext y
  constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨-x, ?_⟩ <;> simp [sub_eq_add_neg, add_comm]

/-- **Rank-one singular-value interlacing**: if $A, B$ are linear endomorphisms of
`EuclideanSpace ℂ (Fin n)` with $\mathrm{rank}(B - A) \le 1$, then
$\sigma_{i+1}(B) \le \sigma_i(A)$ for every $i \in \mathbb{N}$. -/
theorem singularValues_succ_le_of_finrank_range_sub_le_one {n : ℕ}
    {A B : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hrank : Module.finrank ℂ (LinearMap.range (B - A)) ≤ 1) (i : ℕ) :
    B.singularValues (i + 1) ≤ A.singularValues i := by
  by_cases hi : n ≤ i + 1
  · have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ i + 1 := by
      rwa [finrank_euclideanSpace_fin]
    rw [B.singularValues_of_finrank_le hle]; exact A.singularValues_nonneg i
  · have hi_lt : i + 1 < n := not_le.mp hi
    have hE_rank : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      A.rightSingularBasis.spanIndices {j | i ≤ (j : ℕ)}
    let V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      B.rightSingularBasis.spanIndices {j | (j : ℕ) ≤ i + 1}
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker (B - A)
    have hU_dim : Module.finrank ℂ U = n - i := by
      let sU : Finset (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))) :=
        Finset.Ici ⟨i, by rw [hE_rank]; omega⟩
      have hset : (sU : Set _) = {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) |
          i ≤ (j : ℕ)} := by ext j; simp [sU, Fin.le_def]
      have hU_eq : U = A.rightSingularBasis.spanIndices ↑sU := congrArg _ hset.symm
      rw [hU_eq, A.rightSingularBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_mk, hE_rank]
    have hV_dim : Module.finrank ℂ V = i + 2 := by
      let sV : Finset (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))) :=
        Finset.Iic ⟨i + 1, by rw [hE_rank]; exact hi_lt⟩
      have hset : (sV : Set _) = {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) |
          (j : ℕ) ≤ i + 1} := by ext j; simp [sV, Fin.le_def]
      have hV_eq : V = B.rightSingularBasis.spanIndices ↑sV := congrArg _ hset.symm
      rw [hV_eq, B.rightSingularBasis.finrank_spanIndices, Fin.card_Iic]
    have hK_dim : n - 1 ≤ Module.finrank ℂ K := by
      have hrk := (B - A).finrank_range_add_finrank_ker
      rw [hE_rank] at hrk
      change Module.finrank ℂ (LinearMap.range (B - A)) + Module.finrank ℂ K = n at hrk; omega
    have hUV_dim : 2 ≤ Module.finrank ℂ ↥(U ⊓ V) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U V
      have hsup_le : Module.finrank ℂ ↥(U ⊔ V) ≤ n := by
        simpa only [hE_rank] using Submodule.finrank_le (U ⊔ V)
      omega
    have hUVK_dim : 1 ≤ Module.finrank ℂ ↥((U ⊓ V) ⊓ K) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) K
      have hsup_le : Module.finrank ℂ ↥((U ⊓ V) ⊔ K) ≤ n := by
        simpa only [hE_rank] using Submodule.finrank_le ((U ⊓ V) ⊔ K)
      omega
    obtain ⟨⟨x, ⟨⟨hxU, hxV⟩, hxK⟩⟩, hx_ne⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ ↥((U ⊓ V) ⊓ K))
    have hBx_eq : B x = A x := by
      dsimp only [K] at hxK
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hxK; exact hxK
    have hlow := B.singularValues_mul_norm_le_norm_apply hxV
    have hup := A.norm_apply_le_singularValues_mul_norm hxU
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hx_ne (Subtype.ext h)
    exact le_of_mul_le_mul_right ((hlow.trans_eq (congrArg norm hBx_eq)).trans hup) hx_norm_pos

private lemma finrank_range_toEuclideanLin_betaMatrix_sub_toeplitzGen_le_one (β : ℂ) (n : ℕ) :
    Module.finrank ℂ (LinearMap.range
      (Matrix.toEuclideanLin (betaMatrix β n) -
        Matrix.toEuclideanLin (toeplitzGen expPosSymbol n))) ≤ 1 := by
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (betaVec β n - stdBasisVec ℂ n 0)
  have hsub_le : LinearMap.range (Matrix.toEuclideanLin (betaMatrix β n) -
      Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)) ≤ Submodule.span ℂ {u} := by
    rintro y ⟨x, rfl⟩
    have heq : (Matrix.toEuclideanLin (betaMatrix β n) -
        Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)) x = (∑ j : Fin n, x.ofLp j) • u := by
      ext i
      simp only [LinearMap.sub_apply, Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, u, Pi.sub_apply, betaVec_apply, stdBasisVec_apply]
      have hrow : (betaMatrix β n *ᵥ x.ofLp) i - (toeplitzGen expPosSymbol n *ᵥ x.ofLp) i =
          (∑ j : Fin n, x.ofLp j) * ((β⁻¹) ^ ((i : ℕ) + 1) - if (i : ℕ) = 0 then 1 else 0) := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [betaMatrix_apply, toeplitzGen_expPosSymbol_apply]
        by_cases hi : (i : ℕ) = 0
        · simp [hi]; ring
        · simp [hi]; split_ifs <;> ring
      exact hrow
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine (Submodule.finrank_mono hsub_le).trans ((finrank_span_le_card ({u} : Set _)).trans ?_)
  rw [Set.toFinset_singleton, Finset.card_singleton]

/-- Singular-value interlacing upper bound `σ_{i+1}(B_n) ≤ σ_i(T_n(e^{i θ}))`. -/
theorem singularValues_betaMatrix_le_toeplitzGen (β : ℂ) (n i : ℕ) :
    (Matrix.toEuclideanLin (betaMatrix β n)).singularValues (i + 1) ≤
      (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues i :=
  singularValues_succ_le_of_finrank_range_sub_le_one
    (finrank_range_toEuclideanLin_betaMatrix_sub_toeplitzGen_le_one β n) i

/-- Singular-value interlacing lower bound `σ_{i+1}(T_n(e^{i θ})) ≤ σ_i(B_n)`. -/
theorem singularValues_toeplitzGen_le_betaMatrix (β : ℂ) (n i : ℕ) :
    (Matrix.toEuclideanLin (toeplitzGen expPosSymbol n)).singularValues (i + 1) ≤
      (Matrix.toEuclideanLin (betaMatrix β n)).singularValues i := by
  refine singularValues_succ_le_of_finrank_range_sub_le_one ?_ i
  rw [range_sub_symm]; exact finrank_range_toEuclideanLin_betaMatrix_sub_toeplitzGen_le_one β n

/-- At least $n - 3$ singular values of $B_n$ equal $1$: for every $1 \le i$ with $i + 2 < n$,
$\sigma_i(B_n) = 1$. -/
theorem singularValues_betaMatrix_eq_one {β : ℂ} {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 2 < n) :
    (Matrix.toEuclideanLin (betaMatrix β n)).singularValues i = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hup := singularValues_betaMatrix_le_toeplitzGen β n k
  have hlo := singularValues_toeplitzGen_le_betaMatrix β n (k + 1)
  rw [singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_lt (n := n) (i := k) (by omega)] at hup
  rw [singularValues_toEuclideanLin_toeplitzGen_expPosSymbol_lt (n := n) (i := k + 2)
    (by omega)] at hlo
  exact le_antisymm hup hlo

/-- For every $\beta \in \mathbb{C}$, $n \in \mathbb{N}$, and $\varepsilon > 0$, $B_n(\beta)$ has
at most three singular values outside the $\varepsilon$-neighborhood of $1$. -/
theorem svOutlierCountPt_betaMatrix_le_three (β : ℂ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    svOutlierCountPt (betaMatrix β n) 1 ε ≤ 3 := by
  rw [svOutlierCountPt_def]
  let S : Finset (Fin n) := Finset.univ.filter
    fun i : Fin n ↦ ε < |(Matrix.toEuclideanLin (betaMatrix β n)).singularValues i - 1|
  have himg : S.image Fin.val ⊆ ({0, n - 2, n - 1} : Finset ℕ) := by
    intro k hk; rw [Finset.mem_image] at hk; obtain ⟨i, hiS, rfl⟩ := hk
    rw [Finset.mem_filter] at hiS
    have hnot : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n) := by
      rintro ⟨h1, h2⟩
      rw [singularValues_betaMatrix_eq_one (β := β) h1 h2, sub_self, abs_zero] at hiS
      exact hε.not_gt hiS.2
    have hilt : (i : ℕ) < n := i.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ ({0, n - 2, n - 1} : Finset ℕ).card := Finset.card_le_card himg
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({n - 2, n - 1} : Finset ℕ).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega

/-- Strong singular-value clustering of $\{B_n(\beta)\}$ at $1$ for every $\beta \in \mathbb{C}$. -/
theorem isStronglySVClusteredPt_one_betaMatrix (β : ℂ) :
    IsStronglySVClusteredPt (betaMatrix β) 1 := by
  rw [isStronglySVClusteredPt_iff_forall_le]
  exact fun _ hε ↦ ⟨3, fun n ↦ svOutlierCountPt_betaMatrix_le_three β n hε⟩

/-- General bridge: weak singular-value clustering at $1$ implies Weyl singular-value distribution
as the constant symbol $1$. -/
theorem isWeylSVDistributed_one_of_isWeaklySVClusteredPt
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} (hX : IsWeaklySVClusteredPt X 1) :
    IsWeylSVDistributed X (fun _ ↦ 1) := by
  rw [isWeaklySVClusteredPt_iff_tendsto] at hX; rw [isWeylSVDistributed_one_iff]
  intro F hF hF_supp
  refine tendsto_sum_map_of_tendsto_outlierCount (1 : NNReal)
    (fun n i ↦ ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
      (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩)
    (fun δ hδ ↦ ?_) hF (exists_norm_le_of_isBounded_support_proper (0 : NNReal) hF hF_supp)
  refine (hX δ hδ).congr fun n ↦ ?_; rw [svOutlierCountPt_def]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (congrArg Finset.card (Finset.filter_congr ?_))
  intro i _
  change δ < |(Matrix.toEuclideanLin (X n)).singularValues i - 1| ↔
    δ < dist ((Matrix.toEuclideanLin (X n)).singularValues i : ℝ) (1 : ℝ)
  rw [Real.dist_eq]

/-- **Weyl singular-value distribution of $\{B_n(\beta)\}$** for every $\beta \in \mathbb{C}$
(in particular every $\beta \neq 0$): for every continuous bounded-support function
$F : \mathbb{R}_{\ge 0} \to \mathbb{C}$, $\frac{1}{n}\sum_{i=1}^n F(\sigma_i(B_n)) \to F(1)$. -/
theorem isWeylSVDistributed_one_betaMatrix (β : ℂ) :
    IsWeylSVDistributed (betaMatrix β) (fun _ ↦ 1) :=
  isWeylSVDistributed_one_of_isWeaklySVClusteredPt
    (isStronglySVClusteredPt_one_betaMatrix β).isWeaklySVClusteredPt

/-! ### Explicit Counterexample to Two-Outlier Claim at $\beta = 2, n = 4$ -/

private lemma eigenspace_one_betaMatrix_two_four_subset
    {x : EuclideanSpace ℂ (Fin 4)}
    (hx : x ∈ Module.End.eigenspace
      (LinearMap.adjoint (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) ∘ₗ
        Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) (1 : ℂ)) :
    x ∈ Submodule.span ℂ {WithLp.toLp 2 (![1, -3, 2, 0] : Fin 4 → ℂ)} := by
  rw [Module.End.mem_eigenspace_iff, one_smul, LinearMap.comp_apply,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hx
  have hmul : (betaMatrix (2 : ℂ) 4)ᴴ *ᵥ (betaMatrix (2 : ℂ) 4 *ᵥ x.ofLp) = x.ofLp := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
  set v : Fin 4 → ℂ := x.ofLp
  set S : ℂ := v 0 + v 1 + v 2 + v 3
  set w : Fin 4 → ℂ := betaMatrix (2 : ℂ) 4 *ᵥ v
  set W : ℂ := (-1 / 2 : ℂ) * w 0 + (1 / 4 : ℂ) * w 1 + (1 / 8 : ℂ) * w 2 + (1 / 16 : ℂ) * w 3
  have hBv : w 0 = (-1 / 2 : ℂ) * S ∧ w 1 = (1 / 4 : ℂ) * S + v 0 ∧
      w 2 = (1 / 8 : ℂ) * S + v 1 ∧ w 3 = (1 / 16 : ℂ) * S + v 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_four, betaMatrix_apply, S]
       norm_num; ring)
  have hBH : ((betaMatrix (2 : ℂ) 4)ᴴ *ᵥ w) 0 = W + w 1 ∧
      ((betaMatrix (2 : ℂ) 4)ᴴ *ᵥ w) 1 = W + w 2 ∧
      ((betaMatrix (2 : ℂ) 4)ᴴ *ᵥ w) 2 = W + w 3 ∧
      ((betaMatrix (2 : ℂ) 4)ᴴ *ᵥ w) 3 = W := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        betaMatrix_apply, W] <;> norm_num <;> ring
  have hrow0 : W + ((1 / 4 : ℂ) * S + v 0) = v 0 := by
    simpa [hBH.1, hBv.2.1] using congrFun hmul 0
  have hrow1 : W + ((1 / 8 : ℂ) * S + v 1) = v 1 := by
    simpa [hBH.2.1, hBv.2.2.1] using congrFun hmul 1
  have hrow2 : W + ((1 / 16 : ℂ) * S + v 2) = v 2 := by
    simpa [hBH.2.2.1, hBv.2.2.2] using congrFun hmul 2
  have hrow3 : W = v 3 := by simpa [hBH.2.2.2] using congrFun hmul 3
  have hS0 : S = 0 := by linear_combination 16 * (hrow1 - hrow2)
  have hW0 : W = 0 := by linear_combination hrow2 - (1 / 16 : ℂ) * hS0
  have hv3 : v 3 = 0 := by rw [← hrow3, hW0]
  have hW_exp : W = (-1 / 2 : ℂ) * ((-1 / 2 : ℂ) * S) + (1 / 4 : ℂ) * ((1 / 4 : ℂ) * S + v 0) +
      (1 / 8 : ℂ) * ((1 / 8 : ℂ) * S + v 1) + (1 / 16 : ℂ) * ((1 / 16 : ℂ) * S + v 2) := by
    dsimp only [W]; rw [hBv.1, hBv.2.1, hBv.2.2.1, hBv.2.2.2]
  have hv1 : v 1 = -3 * v 0 := by
    have hsum_v : v 0 + v 1 + v 2 = 0 := by linear_combination hS0 - hv3
    have hW_v : (1 / 4 : ℂ) * v 0 + (1 / 8 : ℂ) * v 1 + (1 / 16 : ℂ) * v 2 = 0 := by
      rw [hW0, hS0] at hW_exp; linear_combination -hW_exp
    linear_combination 16 * hW_v - hsum_v
  have hv2 : v 2 = 2 * v 0 := by
    have hsum_v : v 0 + v 1 + v 2 = 0 := by linear_combination hS0 - hv3
    linear_combination hsum_v - hv1
  have hx_eq : x = v 0 • WithLp.toLp 2 (![1, -3, 2, 0] : Fin 4 → ℂ) := by
    ext i; fin_cases i <;> simp [v, hv1, hv2, hv3] <;> ring
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- For $\beta = 2, n = 4$, the $1$-eigenspace of $B_4(2)^* B_4(2)$ has dimension at most $1$. -/
theorem finrank_eigenspace_one_betaMatrix_two_four_le_one :
    Module.finrank ℂ
      (Module.End.eigenspace
        (LinearMap.adjoint (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) ∘ₗ
          Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) (1 : ℂ)) ≤ 1 := by
  have hle :
      Module.End.eigenspace
        (LinearMap.adjoint (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) ∘ₗ
          Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)) (1 : ℂ) ≤
        Submodule.span ℂ {WithLp.toLp 2 (![1, -3, 2, 0] : Fin 4 → ℂ)} :=
    fun _ hx ↦ eigenspace_one_betaMatrix_two_four_subset hx
  refine (Submodule.finrank_mono hle).trans ?_
  have hcard : ({WithLp.toLp 2 (![1, -3, 2, 0] : Fin 4 → ℂ)} :
      Set (EuclideanSpace ℂ (Fin 4))).toFinset.card = 1 := by
    rw [Set.toFinset_singleton, Finset.card_singleton]
  exact (finrank_span_le_card _).trans_eq hcard

/-- For $\beta = 2, n = 4$, the unique singular value equal to $1$ is $\sigma_1(B_4(2)) = 1$. -/
theorem singularValues_betaMatrix_two_four_eq_one_iff (i : Fin 4) :
    (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)).singularValues i = 1 ↔ i = 1 := by
  let T := Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)
  have hσ1 : T.singularValues 1 = 1 :=
    singularValues_betaMatrix_eq_one (β := (2 : ℂ)) (n := 4) (i := 1) le_rfl (by omega)
  constructor
  · intro hi; by_contra hne
    have hsub : ({1, (i : ℕ)} : Set ℕ) ⊆ {j : ℕ | T.singularValues j = 1} := by
      rintro k (rfl | rfl) <;> assumption
    have hfin : ({j : ℕ | T.singularValues j = 1} : Set ℕ).Finite := by
      refine (Finset.finite_toSet (Finset.range 4)).subset fun j hj ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
      have h0 := T.singularValues_of_finrank_le (i := j)
        (by rw [finrank_euclideanSpace_fin]; exact not_lt.mp hge)
      rw [hj] at h0; exact one_ne_zero h0
    have hcard_pair : ({1, (i : ℕ)} : Set ℕ).ncard = 2 :=
      Set.ncard_pair (fun h ↦ hne (Fin.ext h.symm))
    have hle1 : {j : ℕ | T.singularValues j = 1}.ncard ≤ 1 := by
      rw [LinearMap.ncard_ofPred_singularValues_eq T one_pos]
      refine le_trans (le_of_eq (congrArg (fun c : ℂ ↦
        Module.finrank ℂ (Module.End.eigenspace (LinearMap.adjoint T ∘ₗ T) c)) ?_))
        finrank_eigenspace_one_betaMatrix_two_four_le_one
      apply Complex.ext <;> simp
    have hle2 : 2 ≤ {j : ℕ | T.singularValues j = 1}.ncard := by
      rw [← hcard_pair]; exact Set.ncard_le_ncard hsub hfin
    omega
  · rintro rfl; exact hσ1

/-- **Counterexample to the two-outlier singular-value claim**: $B_4(2)$ has three singular values
distinct from $1$. -/
theorem card_singularValues_ne_one_betaMatrix_two_four :
    (Finset.univ.filter fun i : Fin 4 ↦
      (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)).singularValues i ≠ 1).card = 3 := by
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      (Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)).singularValues i ≠ 1) =
      Finset.univ.erase 1 := by
    ext i
    rw [Finset.mem_filter, Finset.mem_erase, and_iff_right (Finset.mem_univ _),
      and_iff_left (Finset.mem_univ _)]
    exact not_congr (singularValues_betaMatrix_two_four_eq_one_iff i)
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Explicit $\varepsilon > 0$ witnessing `svOutlierCountPt (betaMatrix 2 4) 1 ε = 3`. -/
theorem exists_eps_svOutlierCountPt_betaMatrix_two_four_eq_three :
    ∃ ε > 0, svOutlierCountPt (betaMatrix (2 : ℂ) 4) 1 ε = 3 := by
  let T := Matrix.toEuclideanLin (betaMatrix (2 : ℂ) 4)
  let S_ne : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ T.singularValues i ≠ 1
  have hS_card : S_ne.card = 3 := card_singularValues_ne_one_betaMatrix_two_four
  have hS_ne : S_ne.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℝ := S_ne.inf' hS_ne fun i : Fin 4 ↦ |T.singularValues i - 1|
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff _).mpr fun i hi ↦ abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
  refine ⟨m / 2, half_pos hm_pos, ?_⟩
  rw [svOutlierCountPt_def]
  have heq : (Finset.univ.filter fun i : Fin 4 ↦ m / 2 < |T.singularValues i - 1|) = S_ne := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_ne]; constructor
    · intro h h1; rw [h1, sub_self, abs_zero] at h; linarith
    · intro hne
      have hm_le : m ≤ |T.singularValues i - 1| :=
        Finset.inf'_le (fun j : Fin 4 ↦ |T.singularValues j - 1|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      linarith
  rw [heq, hS_card]

/-- Refutation of the two-outlier singular-value bound at $\beta = 2, n = 4$. -/
theorem exists_eps_not_svOutlierCountPt_betaMatrix_two_four_le_two :
    ∃ ε > 0, ¬ svOutlierCountPt (betaMatrix (2 : ℂ) 4) 1 ε ≤ 2 := by
  obtain ⟨ε, hε, h3⟩ := exists_eps_svOutlierCountPt_betaMatrix_two_four_eq_three
  exact ⟨ε, hε, by omega⟩

end SingularValueInterlacing

/-! ### 3. Essential Range and Weyl-to-Weak-Clustering Bridge -/

section EssentialRangeAndBridge

/-- Measure-theoretic essential range of `g : ℝ → ℂ` on `[-π, π]`, consisting of all `z : ℂ` whose
every metric neighborhood has a preimage in `[-π, π]` of positive Lebesgue measure. -/
def essentialRangeOnIcc (g : ℝ → ℂ) : Set ℂ :=
  {z : ℂ | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (g θ) z < r})}

/-- Definitional unfolding of `essentialRangeOnIcc`. -/
theorem essentialRangeOnIcc_def (g : ℝ → ℂ) :
    essentialRangeOnIcc g =
      {z : ℂ | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (g θ) z < r})} :=
  rfl

/-- Membership characterization for `essentialRangeOnIcc`. -/
theorem essentialRangeOnIcc_iff (g : ℝ → ℂ) (z : ℂ) :
    z ∈ essentialRangeOnIcc g ↔
      ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (g θ) z < r}) :=
  Iff.rfl

/-- Measure-theoretic essential range of a real function `a : ℝ → ℝ` on `[-π, π]`. -/
def essentialRangeRealOnIcc (a : ℝ → ℝ) : Set ℝ :=
  {y : ℝ | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (a θ) y < r})}

/-- Definitional unfolding of `essentialRangeRealOnIcc`. -/
theorem essentialRangeRealOnIcc_def (a : ℝ → ℝ) :
    essentialRangeRealOnIcc a =
      {y : ℝ | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (a θ) y < r})} :=
  rfl

/-- Membership characterization for `essentialRangeRealOnIcc`. -/
theorem essentialRangeRealOnIcc_iff (a : ℝ → ℝ) (y : ℝ) :
    y ∈ essentialRangeRealOnIcc a ↔
      ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (a θ) y < r}) :=
  Iff.rfl

private lemma isClosed_essentialRange_aux {α : Type*} [PseudoMetricSpace α] (f : ℝ → α) :
    IsClosed
      {z : α | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r})} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hz
  obtain ⟨r, hr, hvol⟩ := hz
  refine ⟨r / 2, half_pos hr, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball] at hw
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero]
  refine ⟨r / 2, half_pos hr, measure_mono_null (fun θ hθ ↦ ?_) hvol⟩
  exact ⟨hθ.1, (dist_triangle (f θ) w z).trans_lt (by linarith [hθ.2])⟩

private lemma ae_mem_essentialRange_aux {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    (f : ℝ → α) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      f θ ∈ {z : α | ∀ r > 0,
        0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r})} := by
  classical
  let S : Set α :=
    {z : α | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r})}
  have hS_null : ∀ z ∈ Sᶜ,
      ∃ U : Set α, U ∈ 𝓝 z ∧ volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | f θ ∈ U}) = 0 := by
    intro z hz
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt,
      nonpos_iff_eq_zero] at hz
    obtain ⟨r, hr, hvol⟩ := hz
    exact ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, hvol⟩
  let U : α → Set α := fun z ↦
    if hz : z ∈ Sᶜ then Classical.choose (hS_null z hz) else Set.univ
  have hU_nhds : ∀ z ∈ Sᶜ, U z ∈ 𝓝[Sᶜ] z := fun z hz ↦ by
    dsimp only [U]
    split_ifs
    exact mem_nhdsWithin_of_mem_nhds (Classical.choose_spec (hS_null z hz)).1
  obtain ⟨t, hts, htc, htcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hU_nhds
  have hsub : {θ ∈ Set.Icc (-Real.pi) Real.pi | f θ ∉ S} ⊆
      ⋃ z ∈ t, {θ ∈ Set.Icc (-Real.pi) Real.pi | f θ ∈ U z} := by
    intro θ hθ
    have hmem : f θ ∈ ⋃ z ∈ t, U z := htcover hθ.2
    rw [Set.mem_iUnion₂] at hmem ⊢
    obtain ⟨z, hzt, hfz⟩ := hmem
    exact ⟨z, hzt, hθ.1, hfz⟩
  have hnull : volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | f θ ∉ S}) = 0 := by
    refine measure_mono_null hsub ((measure_biUnion_null_iff htc).2 fun z hzt ↦ ?_)
    have hzS : z ∈ Sᶜ := hts hzt
    dsimp only [U]
    split_ifs
    exact (Classical.choose_spec (hS_null z hzS)).2
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  have heq : {a : ℝ | ¬ (a ∈ Set.Icc (-Real.pi) Real.pi → f a ∈ S)} =
      {θ ∈ Set.Icc (-Real.pi) Real.pi | f θ ∉ S} := by
    ext θ; simp [not_imp, and_assoc]
  rwa [heq]

private lemma nonempty_essentialRange_aux {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    (f : ℝ → α) :
    ({z : α | ∀ r > 0,
      0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r})}).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hae := ae_mem_essentialRange_aux f
  rw [hempty, ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
  simp only [Set.mem_empty_iff_false, imp_false, not_not] at hae
  rw [show {a : ℝ | a ∈ Set.Icc (-Real.pi) Real.pi} = Set.Icc (-Real.pi) Real.pi from rfl,
    Real.volume_Icc] at hae
  have hpos : 0 < ENNReal.ofReal (Real.pi - -Real.pi) :=
    ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  rw [hae] at hpos; exact lt_irrefl 0 hpos

private lemma essentialRange_eq_image_of_continuous_aux {α : Type*} [MetricSpace α]
    {f : ℝ → α} (hf : Continuous f) :
    {z : α | ∀ r > 0, 0 < volume ({θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r})} =
      f '' Set.Icc (-Real.pi) Real.pi := by
  ext z
  constructor
  · intro hz
    by_contra hnot
    have hK_cl : IsClosed (f '' Set.Icc (-Real.pi) Real.pi) := (isCompact_Icc.image hf).isClosed
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hK_cl) z hnot
    have hnull : {θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) z < r} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hθ; by_contra hlt
      exact hr_ball (by simpa [Metric.mem_ball] using hlt) ⟨θ, hθ, rfl⟩
    have hpos := hz r hr; rw [hnull, measure_empty] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨θ₀, hθ₀, rfl⟩ r hr
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := θ₀)) r hr
    let a : ℝ := max (-Real.pi) (θ₀ - δ)
    let b : ℝ := min Real.pi (θ₀ + δ)
    have hab : a < b := by
      have hpi : (-Real.pi : ℝ) < Real.pi := by linarith [Real.pi_pos]
      exact lt_min (max_lt hpi (by linarith [hθ₀.2])) (max_lt (by linarith [hθ₀.1]) (by linarith))
    have hsub : Set.Ioo a b ⊆ {θ ∈ Set.Icc (-Real.pi) Real.pi | dist (f θ) (f θ₀) < r} := by
      intro θ hθ
      refine ⟨⟨(le_max_left _ _).trans hθ.1.le, hθ.2.le.trans (min_le_left _ _)⟩, hδ ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans_lt hθ.1, hθ.2.trans_le (min_le_right _ _)]
    have hvol : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono hsub)

/-- `essentialRangeOnIcc g` is closed in `ℂ`. -/
theorem isClosed_essentialRangeOnIcc (g : ℝ → ℂ) : IsClosed (essentialRangeOnIcc g) :=
  isClosed_essentialRange_aux g

/-- `essentialRangeRealOnIcc a` is closed in `ℝ`. -/
theorem isClosed_essentialRangeRealOnIcc (a : ℝ → ℝ) : IsClosed (essentialRangeRealOnIcc a) :=
  isClosed_essentialRange_aux a

/-- `essentialRangeOnIcc g` is nonempty for every `g : ℝ → ℂ`. -/
theorem nonempty_essentialRangeOnIcc (g : ℝ → ℂ) : (essentialRangeOnIcc g).Nonempty :=
  nonempty_essentialRange_aux g

/-- `essentialRangeRealOnIcc a` is nonempty for every `a : ℝ → ℝ`. -/
theorem nonempty_essentialRangeRealOnIcc (a : ℝ → ℝ) : (essentialRangeRealOnIcc a).Nonempty :=
  nonempty_essentialRange_aux a

/-- `g θ ∈ essentialRangeOnIcc g` for Lebesgue-almost every `θ ∈ [-π, π]`. -/
theorem ae_mem_essentialRangeOnIcc (g : ℝ → ℂ) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g θ ∈ essentialRangeOnIcc g :=
  ae_mem_essentialRange_aux g

/-- `a θ ∈ essentialRangeRealOnIcc a` for Lebesgue-almost every `θ ∈ [-π, π]`. -/
theorem ae_mem_essentialRangeRealOnIcc (a : ℝ → ℝ) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), a θ ∈ essentialRangeRealOnIcc a :=
  ae_mem_essentialRange_aux a

/-- For continuous `g : ℝ → ℂ`, `essentialRangeOnIcc g` equals `g '' [-π, π]`. -/
theorem essentialRangeOnIcc_eq_image_of_continuous {g : ℝ → ℂ} (hg : Continuous g) :
    essentialRangeOnIcc g = g '' Set.Icc (-Real.pi) Real.pi :=
  essentialRange_eq_image_of_continuous_aux hg

/-- For continuous `a : ℝ → ℝ`, `essentialRangeRealOnIcc a` equals `a '' [-π, π]`. -/
theorem essentialRangeRealOnIcc_eq_image_of_continuous {a : ℝ → ℝ} (ha : Continuous a) :
    essentialRangeRealOnIcc a = a '' Set.Icc (-Real.pi) Real.pi :=
  essentialRange_eq_image_of_continuous_aux ha

/-- For continuous `g : ℝ → ℂ`, `essentialRangeOnIcc g` is compact (hence bounded). -/
theorem isCompact_essentialRangeOnIcc_of_continuous {g : ℝ → ℂ} (hg : Continuous g) :
    IsCompact (essentialRangeOnIcc g) := by
  rw [essentialRangeOnIcc_eq_image_of_continuous hg]; exact isCompact_Icc.image hg

/-- For continuous `a : ℝ → ℝ`, `essentialRangeRealOnIcc a` is compact (hence bounded). -/
theorem isCompact_essentialRangeRealOnIcc_of_continuous {a : ℝ → ℝ} (ha : Continuous a) :
    IsCompact (essentialRangeRealOnIcc a) := by
  rw [essentialRangeRealOnIcc_eq_image_of_continuous ha]; exact isCompact_Icc.image ha

/-- The essential range of `expPosSymbol` on `[-π, π]` is the complex unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem essentialRangeOnIcc_expPosSymbol_eq :
    essentialRangeOnIcc expPosSymbol = Metric.sphere (0 : ℂ) 1 := by
  rw [essentialRangeOnIcc_eq_image_of_continuous continuous_expPosSymbol]
  ext z; simp only [Set.mem_image, Set.mem_Icc, Metric.mem_sphere, dist_zero_right]; constructor
  · rintro ⟨θ, _, rfl⟩
    rw [expPosSymbol_apply, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  · intro hz
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at hmul; exact hmul

/-- The essential range of any constant function `θ ↦ c` on `[-π, π]` is `{c}`. -/
theorem essentialRangeRealOnIcc_const_eq (c : ℝ) :
    essentialRangeRealOnIcc (fun _ : ℝ ↦ c) = {c} := by
  rw [essentialRangeRealOnIcc_eq_image_of_continuous continuous_const]
  ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩

/-- The essential range of `θ ↦ |(1 : ℝ)|` on `[-π, π]` is `{1}`. -/
theorem essentialRangeRealOnIcc_abs_one_eq :
    essentialRangeRealOnIcc (fun _ : ℝ ↦ |(1 : ℝ)|) = {1} := by
  simpa using essentialRangeRealOnIcc_const_eq 1

private def cutoffPair {α : Type*} [PseudoMetricSpace α] (S : Set α) (ε : ℝ) (x₀ : α) (R : ℝ)
    (y : α) : ℝ :=
  max 0 (1 - Metric.infDist y S / ε) * max 0 (min 1 (R + 1 - dist y x₀))

private lemma continuous_cutoffPair {α : Type*} [PseudoMetricSpace α] (S : Set α) (ε : ℝ)
    (x₀ : α) (R : ℝ) : Continuous (cutoffPair S ε x₀ R) := by
  change Continuous fun y ↦
    max 0 (1 - Metric.infDist y S / ε) * max 0 (min 1 (R + 1 - dist y x₀))
  exact (continuous_const.max (continuous_const.sub
    ((Metric.continuous_infDist_pt S).div_const ε))).mul
    (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_id.dist continuous_const))))

private lemma cutoffPair_nonneg {α : Type*} [PseudoMetricSpace α] (S : Set α) (ε : ℝ) (x₀ : α)
    (R : ℝ) (y : α) : 0 ≤ cutoffPair S ε x₀ R y :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma cutoffPair_le_one {α : Type*} [PseudoMetricSpace α] (S : Set α) {ε : ℝ}
    (hε : 0 < ε) (x₀ : α) (R : ℝ) (y : α) : cutoffPair S ε x₀ R y ≤ 1 := by
  have h1 : max 0 (1 - Metric.infDist y S / ε) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg Metric.infDist_nonneg hε.le))
  have h2 : max 0 (min 1 (R + 1 - dist y x₀)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact (mul_le_mul h1 h2 (le_max_left _ _) zero_le_one).trans_eq (one_mul 1)

private lemma cutoffPair_le_ite {α : Type*} [PseudoMetricSpace α] (S : Set α) {ε : ℝ} (hε : 0 < ε)
    (x₀ : α) (R : ℝ) (y : α) :
    cutoffPair S ε x₀ R y ≤ if ε < Metric.infDist y S then (0 : ℝ) else 1 := by
  split_ifs with h
  · have hlt1 : 1 < Metric.infDist y S / ε := (one_lt_div hε).mpr h
    simp [cutoffPair, max_eq_left (by linarith : 1 - Metric.infDist y S / ε ≤ 0)]
  · exact cutoffPair_le_one S hε x₀ R y

private lemma cutoffPair_eq_one_of_mem {α : Type*} [PseudoMetricSpace α] (S : Set α) (ε : ℝ)
    (x₀ : α) (R : ℝ) {y : α} (hyS : y ∈ S) (hyR : dist y x₀ ≤ R) :
    cutoffPair S ε x₀ R y = 1 := by
  have hle : 1 ≤ R + 1 - dist y x₀ := by linarith
  simp [cutoffPair, Metric.infDist_zero_of_mem hyS, min_eq_left hle]

private lemma mem_closedBall_of_cutoffPair_ne_zero {α : Type*} [PseudoMetricSpace α] (S : Set α)
    (ε : ℝ) (x₀ : α) (R : ℝ) {y : α} (hy : cutoffPair S ε x₀ R y ≠ 0) :
    y ∈ Metric.closedBall x₀ (R + 1) := by
  rw [Metric.mem_closedBall]; by_contra hlt; rw [not_le] at hlt
  have h0 : min 1 (R + 1 - dist y x₀) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact hy (by simp [cutoffPair, max_eq_left h0])

private lemma tendsto_re_div_nat_of_cutoff {u : ℕ → ℂ} {φ : ℝ → ℝ}
    (ht : Tendsto (fun n : ℕ ↦ u n / (n : ℂ)) atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, (φ θ : ℂ)))) :
    Tendsto (fun n : ℕ ↦ (u n).re / (n : ℝ)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, φ θ)) := by
  have hcast : (1 / (2 * Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by push_cast; rfl
  have htre := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [hcast, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at htre
  refine htre.congr fun n ↦ ?_
  change (u n / (n : ℂ)).re = (u n).re / (n : ℝ)
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

private lemma tendsto_nat_div_zero_of_cutoff {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] {S : Set α} (x₀ : α) {b : ℝ → α}
    (hb : AEStronglyMeasurable b (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (haeS : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), b θ ∈ S) (c : ℝ → ℕ → ℕ)
    (hbound : ∀ {ε : ℝ}, 0 < ε → ∀ R : ℝ, ∃ avg : ℕ → ℝ,
      Tendsto avg atTop
        (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, cutoffPair S ε x₀ R (b θ))) ∧
      ∀ᶠ n : ℕ in atTop, avg n ≤ 1 - (c ε n : ℝ) / (n : ℝ)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (c ε n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  let μ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hμ_univ : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  let E : ℕ → Set ℝ := fun k ↦ {θ | (k : ℝ) < dist (hb.mk b θ) x₀}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ measurableSet_lt measurable_const
    ((continuous_id.dist continuous_const).measurable.comp hb.stronglyMeasurable_mk.measurable)
  have hE_lim : Tendsto (fun k : ℕ ↦ μ (E k)) atTop (𝓝 0) := by
    have hE_iInter : ⋂ k : ℕ, E k = ∅ := by
      ext θ; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E,
        Set.mem_ofPred_eq, not_lt]
      obtain ⟨k, hk⟩ := exists_nat_gt (dist (hb.mk b θ) x₀); exact ⟨k, hk.le⟩
    have h0 := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (hE_meas k).nullMeasurableSet)
      (fun _ _ hab _ (hθ : (_ : ℝ) < dist _ x₀) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hab) hθ)
      ⟨0, measure_ne_top μ (E 0)⟩
    rwa [hE_iInter, measure_empty] at h0
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.mp hE_lim)
    (ENNReal.ofReal ((δ / 2) * (2 * Real.pi)))
    (ENNReal.ofReal_pos.mpr (mul_pos (half_pos hδ) hpi_pos))
  have hk_real : μ.real (E k) ≤ (δ / 2) * (2 * Real.pi) := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hk k le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let F_real : ℝ → ℝ := fun θ ↦ cutoffPair S ε x₀ (k : ℝ) (b θ)
  have hF_int : Integrable F_real μ := Integrable.of_mem_Icc 0 1
    ((continuous_cutoffPair S ε x₀ (k : ℝ)).comp_aestronglyMeasurable hb).aemeasurable
    (Eventually.of_forall fun θ ↦ ⟨cutoffPair_nonneg _ _ _ _ _, cutoffPair_le_one _ hε _ _ _⟩)
  have hle_ae : ((E k)ᶜ.indicator fun _ : ℝ ↦ (1 : ℝ)) ≤ᵐ[μ] F_real := by
    filter_upwards [haeS, hb.ae_eq_mk] with θ hθS hθeq
    by_cases hθE : θ ∈ (E k)ᶜ
    · rw [Set.indicator_of_mem hθE]; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hθE
      exact (cutoffPair_eq_one_of_mem S ε x₀ (k : ℝ) hθS (by rwa [hθeq])).ge
    · rw [Set.indicator_of_notMem hθE]; exact cutoffPair_nonneg S ε x₀ (k : ℝ) (b θ)
  have hL_gt : 1 - δ < (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F_real θ := by
    have hint_le := integral_mono_ae
      ((integrable_const (1 : ℝ)).indicator (hE_meas k).compl) hF_int hle_ae
    have hind_val : ∫ θ, ((E k)ᶜ.indicator fun _ : ℝ ↦ (1 : ℝ)) θ ∂μ =
        2 * Real.pi - μ.real (E k) := by
      rw [integral_indicator (hE_meas k).compl, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_compl (hE_meas k), Measure.real_def, hμ_univ, ENNReal.toReal_ofReal hpi_pos.le]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, one_div, inv_mul_eq_div, lt_div_iff₀ hpi_pos]
    have hmul_pos : 0 < (δ / 2) * (2 * Real.pi) := mul_pos (half_pos hδ) hpi_pos
    calc (1 - δ) * (2 * Real.pi) = 2 * Real.pi - δ * (2 * Real.pi) := by ring
      _ < 2 * Real.pi - (δ / 2) * (2 * Real.pi) := by linarith
      _ ≤ 2 * Real.pi - μ.real (E k) := by linarith
      _ = ∫ θ, ((E k)ᶜ.indicator fun _ : ℝ ↦ (1 : ℝ)) θ ∂μ := hind_val.symm
      _ ≤ ∫ θ, F_real θ ∂μ := hint_le
  obtain ⟨avg, havg_lim, havg_le⟩ := hbound hε (k : ℝ)
  have hev := (havg_lim.eventually (eventually_gt_nhds hL_gt)).and havg_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hle⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith

/-- General Weyl-to-weak-clustering bridge for eigenvalues: for any Lebesgue measurable symbol
`g : ℝ → ℂ` on `[-π, π]`, `IsWeylEigenDistributed X g` implies `IsWeaklyClustered X S` where
`S := essentialRangeOnIcc g`. -/
theorem isWeaklyClustered_essentialRangeOnIcc_of_isWeylEigenDistributed
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hX : IsWeylEigenDistributed X g) :
    IsWeaklyClustered X (essentialRangeOnIcc g) := by
  classical
  let S : Set ℂ := essentialRangeOnIcc g
  have hS_ne : S.Nonempty := nonempty_essentialRangeOnIcc g
  have hS_cl : IsClosed S := isClosed_essentialRangeOnIcc g
  rw [isWeaklyClustered_iff_tendsto]
  refine tendsto_nat_div_zero_of_cutoff (0 : ℂ) hg (ae_mem_essentialRangeOnIcc g)
    (fun ε n ↦ eigenOutlierCount (X n) S ε) fun {ε} hε R ↦ ?_
  let F : ℂ → ℂ := fun z ↦ (cutoffPair S ε (0 : ℂ) R z : ℂ)
  have hF_supp : Bornology.IsBounded (Function.support F) :=
    (isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) (R + 1))).subset
      fun z hz ↦ mem_closedBall_of_cutoffPair_ne_zero S ε 0 R
        fun h0 ↦ (Function.mem_support.mp hz) (congrArg ((↑) : ℝ → ℂ) h0)
  have ht := hX F (Complex.continuous_ofReal.comp (continuous_cutoffPair S ε 0 R)) hF_supp
  refine ⟨fun n : ℕ ↦ ((X n).charpoly.roots.map F).sum.re / (n : ℝ),
    tendsto_re_div_nat_of_cutoff ht, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let reHom : ℂ →+ ℝ := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩
  have hre_sum : ((X n).charpoly.roots.map F).sum.re =
      ((X n).charpoly.roots.map fun z ↦ (F z).re).sum := by
    change reHom ((X n).charpoly.roots.map F).sum = _
    rw [AddMonoidHom.map_multiset_sum, Multiset.map_map]; rfl
  rw [hre_sum, eigenOutlierCount_eq_countP_infDist (X n) hS_ne hS_cl ε]
  let m := (X n).charpoly.roots; let p : ℂ → Prop := fun z ↦ ε < Metric.infDist z S
  have hcard_roots : m.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (X n).charpoly),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcount_le : m.countP p ≤ n := by rw [← hcard_roots]; exact Multiset.countP_le_card p m
  have hsum_le : (m.map fun z ↦ (F z).re).sum ≤ ((n - m.countP p : ℕ) : ℝ) := by
    have h1 := Multiset.sum_le_card_nsmul ((m.filter p).map fun z ↦ (F z).re) 0 fun r hr ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      have hzp : ε < Metric.infDist z S := (Multiset.mem_filter.mp hz).2
      have hle := cutoffPair_le_ite S hε 0 R z; simp only [hzp, ↓reduceIte] at hle; exact hle
    have h2 := Multiset.sum_le_card_nsmul ((m.filter fun z ↦ ¬ p z).map fun z ↦ (F z).re) 1
      fun r hr ↦ by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr; exact cutoffPair_le_one S hε 0 R z
    have hcard_not : (m.filter fun z ↦ ¬ p z).card = n - m.countP p := by
      have hadd := congrArg Multiset.card (Multiset.filter_add_not p m)
      rw [Multiset.card_add, ← Multiset.countP_eq_card_filter, hcard_roots] at hadd; omega
    have hsplit := congrArg (fun ms : Multiset ℂ ↦ (ms.map fun z ↦ (F z).re).sum)
      (Multiset.filter_add_not p m)
    simp only [Multiset.card_map, nsmul_eq_mul, mul_zero, mul_one, hcard_not] at h1 h2
    rw [Multiset.map_add, Multiset.sum_add] at hsplit; linarith
  rw [one_sub_div hnpos.ne', ← Nat.cast_sub hcount_le]
  exact div_le_div_of_nonneg_right hsum_le hnpos.le

/-- Continuous-symbol specialization of
`isWeaklyClustered_essentialRangeOnIcc_of_isWeylEigenDistributed`. -/
theorem isWeaklyClustered_essentialRangeOnIcc_of_continuous
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {g : ℝ → ℂ} (hg : Continuous g)
    (hX : IsWeylEigenDistributed X g) : IsWeaklyClustered X (essentialRangeOnIcc g) :=
  isWeaklyClustered_essentialRangeOnIcc_of_isWeylEigenDistributed hg.aestronglyMeasurable hX

/-- General Weyl-to-weak-clustering bridge for singular values: for any Lebesgue measurable
symbol `a : ℝ → ℝ` on `[-π, π]`, `IsWeylSVDistributed X a` implies `IsWeaklySVClustered X S`
where `S := essentialRangeRealOnIcc (fun θ ↦ |a θ|)`. -/
theorem isWeaklySVClustered_essentialRangeRealOnIcc_of_isWeylSVDistributed
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {a : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hX : IsWeylSVDistributed X a) :
    IsWeaklySVClustered X (essentialRangeRealOnIcc (fun θ ↦ |a θ|)) := by
  let S : Set ℝ := essentialRangeRealOnIcc (fun θ ↦ |a θ|)
  have hS_ne : S.Nonempty := nonempty_essentialRangeRealOnIcc (fun θ ↦ |a θ|)
  have hS_cl : IsClosed S := isClosed_essentialRangeRealOnIcc (fun θ ↦ |a θ|)
  have ha_abs : AEStronglyMeasurable (fun θ ↦ |a θ|)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := continuous_abs.comp_aestronglyMeasurable ha
  rw [isWeaklySVClustered_iff_tendsto]
  refine tendsto_nat_div_zero_of_cutoff (0 : ℝ) ha_abs
    (ae_mem_essentialRangeRealOnIcc (fun θ ↦ |a θ|)) (fun ε n ↦ svOutlierCount (X n) S ε)
    fun {ε} hε R ↦ ?_
  let F : NNReal → ℂ := fun x ↦ (cutoffPair S ε (0 : ℝ) R (x : ℝ) : ℂ)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp ((continuous_cutoffPair S ε 0 R).comp continuous_subtype_val)
  have hF_supp : Bornology.IsBounded (Function.support F) :=
    (isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : NNReal) (Real.toNNReal (max 0 (R + 1))))).subset fun x hx ↦ by
      have hx_mem := mem_closedBall_of_cutoffPair_ne_zero S ε 0 R
        fun h0 ↦ (Function.mem_support.mp hx) (congrArg ((↑) : ℝ → ℂ) h0)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg x.coe_nonneg] at hx_mem
      rw [Metric.mem_closedBall]; change dist (x : ℝ) (0 : ℝ) ≤ (Real.toNNReal (max 0 (R + 1)) : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg x.coe_nonneg, Real.coe_toNNReal _ (le_max_left _ _)]
      exact hx_mem.trans (le_max_right _ _)
  have ht := hX F hF_cont hF_supp
  have hF_int_eq : (fun θ : ℝ ↦ F (Real.toNNReal |a θ|)) =
      fun θ : ℝ ↦ ((cutoffPair S ε 0 R |a θ| : ℝ) : ℂ) := by ext θ; simp [F]
  rw [hF_int_eq] at ht
  refine ⟨fun n : ℕ ↦ (∑ i : Fin n, (F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
    (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩).re) / (n : ℝ), ?_, ?_⟩
  · simpa [Complex.re_sum] using tendsto_re_div_nat_of_cutoff ht
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let p : Fin n → Prop :=
      fun i ↦ ε < Metric.infDist ((Matrix.toEuclideanLin (X n)).singularValues i) S
    have hcount_le : (Finset.univ.filter p).card ≤ n :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hsum_le : (∑ i : Fin n, (F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
        (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩).re) ≤
        ((n - (Finset.univ.filter p).card : ℕ) : ℝ) := by
      calc (∑ i : Fin n, (F ⟨(Matrix.toEuclideanLin (X n)).singularValues i,
            (Matrix.toEuclideanLin (X n)).singularValues_nonneg i⟩).re)
          ≤ ∑ i : Fin n, if p i then (0 : ℝ) else 1 :=
            Finset.sum_le_sum fun i _ ↦ cutoffPair_le_ite S hε 0 R _
        _ = ((Finset.univ.filter fun i : Fin n ↦ ¬ p i).card : ℝ) := by simp [Finset.sum_ite]
        _ = ((n - (Finset.univ.filter p).card : ℕ) : ℝ) := by
            congr 1; have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
            rw [Finset.card_fin] at hadd; omega
    rw [svOutlierCount_eq_card_filter_infDist (X n) hS_ne hS_cl ε, one_sub_div hnpos.ne',
      ← Nat.cast_sub hcount_le]
    exact div_le_div_of_nonneg_right hsum_le hnpos.le

/-- Continuous-symbol specialization of
`isWeaklySVClustered_essentialRangeRealOnIcc_of_isWeylSVDistributed`. -/
theorem isWeaklySVClustered_essentialRangeRealOnIcc_of_continuous
    {X : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ} {a : ℝ → ℝ} (ha : Continuous a)
    (hX : IsWeylSVDistributed X a) :
    IsWeaklySVClustered X (essentialRangeRealOnIcc (fun θ ↦ |a θ|)) :=
  isWeaklySVClustered_essentialRangeRealOnIcc_of_isWeylSVDistributed ha.aestronglyMeasurable hX

/-- Weak eigenvalue clustering of $\{B_n(\beta)\}$ on the unit circle $S^1$ for $|\beta| \ge 1$,
deduced from Weyl eigenvalue distribution and `essentialRangeOnIcc_expPosSymbol_eq`. -/
theorem isWeaklyClustered_betaMatrix_of_isWeylEigenDistributed {β : ℂ} (hβ : 1 ≤ ‖β‖) :
    IsWeaklyClustered (betaMatrix β) (Metric.sphere (0 : ℂ) 1) := by
  rw [← essentialRangeOnIcc_expPosSymbol_eq]
  exact isWeaklyClustered_essentialRangeOnIcc_of_continuous continuous_expPosSymbol
    (isWeylEigenDistributed_betaMatrix hβ)

/-- Weak singular-value clustering of $\{B_n(\beta)\}$ at $1$ for every $\beta \in \mathbb{C}$
(in particular every $\beta \neq 0$), deduced from Weyl singular-value distribution and
`essentialRangeRealOnIcc_abs_one_eq`. -/
theorem isWeaklySVClusteredPt_one_betaMatrix_of_isWeylSVDistributed (β : ℂ) :
    IsWeaklySVClusteredPt (betaMatrix β) 1 := by
  rw [← isWeaklySVClustered_singleton, ← essentialRangeRealOnIcc_abs_one_eq]
  exact isWeaklySVClustered_essentialRangeRealOnIcc_of_continuous continuous_const
    (isWeylSVDistributed_one_betaMatrix β)

end EssentialRangeAndBridge

/-! ### 4. Non-Normality, Schur Characterization, and Asymptotic Quasi-Normality -/

section NonNormalityAndQuasiNormality

private lemma norm_toEuclideanLin_stdBasisVec {n : ℕ} {k : ℕ} (hk : k < n) :
    ‖WithLp.toLp 2 (stdBasisVec ℂ n k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp only [stdBasisVec_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hi; have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h); simp [hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma betaMatrix_toEuclideanLin_sub_stdBasisVec (β : ℂ) {n k : ℕ} (hk : k + 1 < n) :
    Matrix.toEuclideanLin (betaMatrix β n)
      (WithLp.toLp 2 (stdBasisVec ℂ n k - stdBasisVec ℂ n (n - 1))) =
      WithLp.toLp 2 (stdBasisVec ℂ n (k + 1)) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, stdBasisVec_apply,
    mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun j _ hj ↦ by
      have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun j _ hj ↦ by
      have hne : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true, mul_one, betaMatrix_apply]
  have hilt : (i : ℕ) < n := i.isLt
  have hin : (i : ℕ) ≠ n - 1 + 1 := by omega
  by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0, hin]

private lemma betaMatrix_conjTranspose_toEuclideanLin_sub_stdBasisVec (β : ℂ) {n k : ℕ}
    (hk : k + 1 < n) (i : Fin n) :
    ((Matrix.toEuclideanLin (betaMatrix β n)ᴴ)
      (WithLp.toLp 2 (stdBasisVec ℂ n k - stdBasisVec ℂ n (n - 1)))).ofLp i =
      star (betaMatrix β n ⟨k, by omega⟩ i) - star (betaMatrix β n ⟨n - 1, by omega⟩ i) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.sub_apply, stdBasisVec_apply, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun j _ hj ↦ by
      have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun j _ hj ↦ by
      have hne : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- For every $\beta \in \mathbb{C}$ and every $n \ge 3$, $B_n(\beta)$ is non-normal. -/
theorem not_isStarNormal_betaMatrix_of_three_le (β : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsStarNormal (betaMatrix β n) := by
  intro hnorm
  have heq := (Matrix.isStarNormal_iff_forall_norm_toEuclideanLin_eq (betaMatrix β n)).mp hnorm
  let x : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (stdBasisVec ℂ n 1 - stdBasisVec ℂ n (n - 1))
  have hBx_norm_sq : ‖Matrix.toEuclideanLin (betaMatrix β n) x‖ ^ 2 = 1 := by
    rw [betaMatrix_toEuclideanLin_sub_stdBasisVec β (k := 1) (by omega),
      norm_toEuclideanLin_stdBasisVec (by omega), one_pow]
  let u : ℂ := star ((β⁻¹) ^ 2) - star ((β⁻¹) ^ n)
  have hBHx_0 : ((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp ⟨0, by omega⟩ = u + 1 := by
    rw [betaMatrix_conjTranspose_toEuclideanLin_sub_stdBasisVec β (by omega)]
    have h10 : betaMatrix β n ⟨1, by omega⟩ ⟨0, by omega⟩ = (β⁻¹) ^ 2 + 1 :=
      betaMatrix_apply_subdiag rfl
    have hn10 : betaMatrix β n ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = (β⁻¹) ^ n := by
      rw [betaMatrix_apply_other (by dsimp; omega) (by dsimp; omega),
        show ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n by dsimp; omega]
    rw [h10, hn10, star_add, star_one]; dsimp only [u]; ring
  have hBHx_n2 :
      ((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp ⟨n - 2, by omega⟩ = u - 1 := by
    rw [betaMatrix_conjTranspose_toEuclideanLin_sub_stdBasisVec β (by omega)]
    have h1n2 : betaMatrix β n ⟨1, by omega⟩ ⟨n - 2, by omega⟩ = (β⁻¹) ^ 2 :=
      betaMatrix_apply_other (by dsimp; omega) (by dsimp; omega)
    have hn1n2 : betaMatrix β n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = (β⁻¹) ^ n + 1 := by
      rw [betaMatrix_apply_subdiag (by dsimp; omega),
        show ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n by dsimp; omega]
    rw [h1n2, hn1n2, star_add, star_one]; dsimp only [u]; ring
  have hidx_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hBHx_norm_sq : 2 ≤ ‖Matrix.toEuclideanLin (betaMatrix β n)ᴴ x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub_le :
        ‖((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp ⟨0, by omega⟩‖ ^ 2 +
          ‖((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp ⟨n - 2, by omega⟩‖ ^ 2 ≤
          ∑ i : Fin n, ‖((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp i‖ ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin n ↦ ‖((Matrix.toEuclideanLin (betaMatrix β n)ᴴ) x).ofLp i‖ ^ 2)
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin n)))
        (fun _ _ _ ↦ sq_nonneg _)
      rwa [Finset.sum_pair hidx_ne] at hsum
    rw [hBHx_0, hBHx_n2] at hsub_le
    have hpar : ‖u + 1‖ ^ 2 + ‖u - 1‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        add_zero, sub_zero]; ring
    nlinarith [hpar, sq_nonneg ‖u‖]
  have heq_sq := congrArg (· ^ 2) (heq x)
  rw [hBx_norm_sq] at heq_sq; linarith

/-- For every real $\beta \ge 1$ and every $n \ge 2$, $B_n(\beta)$ is non-normal. -/
theorem not_isStarNormal_betaMatrix_of_one_le_real {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStarNormal (betaMatrix (β : ℂ) n) := by
  intro hnorm
  have heq :=
    (Matrix.isStarNormal_iff_forall_norm_toEuclideanLin_eq (betaMatrix (β : ℂ) n)).mp hnorm
  let x : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (stdBasisVec ℂ n 0 - stdBasisVec ℂ n (n - 1))
  have hBx_norm : ‖Matrix.toEuclideanLin (betaMatrix (β : ℂ) n) x‖ = 1 := by
    rw [betaMatrix_toEuclideanLin_sub_stdBasisVec (β : ℂ) (k := 0) (by omega),
      norm_toEuclideanLin_stdBasisVec (by omega)]
  have hBHx_n2 :
      ((Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)ᴴ) x).ofLp ⟨n - 2, by omega⟩ =
        ((β⁻¹ - (β⁻¹) ^ n - 2 : ℝ) : ℂ) := by
    rw [betaMatrix_conjTranspose_toEuclideanLin_sub_stdBasisVec (β : ℂ) (by omega)]
    have h0n2 : betaMatrix (β : ℂ) n ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = (β : ℂ)⁻¹ - 1 :=
      betaMatrix_apply_zero_row rfl
    have hn1n2 : betaMatrix (β : ℂ) n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
        ((β : ℂ)⁻¹) ^ n + 1 := by
      rw [betaMatrix_apply_subdiag (by dsimp; omega),
        show ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n by dsimp; omega]
    have hc0 : (β : ℂ)⁻¹ - 1 = (((β⁻¹ - 1 : ℝ) : ℂ)) := by push_cast; rfl
    have hc1 : ((β : ℂ)⁻¹) ^ n + 1 = ((((β⁻¹) ^ n + 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [h0n2, hn1n2, hc0, hc1, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  have hcoord_gt :
      1 < ‖((Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)ᴴ) x).ofLp ⟨n - 2, by omega⟩‖ := by
    rw [hBHx_n2, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
    have hpow_pos : 0 < (β⁻¹) ^ n := pow_pos (inv_pos.mpr (by linarith)) n
    exact lt_abs.mpr (Or.inr (by linarith))
  have hle_norm :
      ‖((Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)ᴴ) x).ofLp ⟨n - 2, by omega⟩‖ ≤
        ‖Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)ᴴ x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i : Fin n ↦
        ‖((Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)ᴴ) x).ofLp i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have h1 := hcoord_gt.trans_le hle_norm
  rw [← heq x, hBx_norm] at h1
  exact lt_irrefl 1 h1

/-- Boundary remark at $n = 2$: for $\beta = \frac{1}{2} + \mathrm{i}\frac{\sqrt{3}}{2}$
($|\beta| = 1$), $B_2(\beta)$ IS normal, showing the necessity of either $n \ge 3$ or
$\beta \in [1, \infty)$ for non-normality. -/
theorem isStarNormal_betaMatrix_two_exp_pi_div_three :
    IsStarNormal (betaMatrix ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) 2) := by
  let β : ℂ := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let z : ℂ := (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num); exact_mod_cast h
  have hβz : β * z = 1 := by
    dsimp only [β, z]
    calc ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
        = 1 / 4 - (((Real.sqrt 3 : ℂ)) ^ 2 / 4) * Complex.I ^ 2 := by push_cast; ring
      _ = 1 := by rw [hsq, Complex.I_sq]; ring
  have hinv : β⁻¹ = z := inv_eq_of_mul_eq_one_right hβz
  have hz_star : star z = β := by
    dsimp only [β, z]
    rw [Complex.star_def, map_sub, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
      Complex.conj_ofReal]; ring
  have hz_sq : z ^ 2 = z - 1 := by
    dsimp only [z]
    calc ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
        = 1 / 4 + (((Real.sqrt 3 : ℂ)) ^ 2 / 4) * Complex.I ^ 2 -
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) - 1 := by
          rw [hsq, Complex.I_sq]; ring
  have hβ_sq : β ^ 2 = β - 1 := by
    calc β ^ 2 = (star z) ^ 2 := by rw [hz_star]
      _ = star (z ^ 2) := (star_pow z 2).symm
      _ = β - 1 := by rw [hz_sq, star_sub, star_one, hz_star]
  have h2 : β ^ 2 * z ^ 2 = 1 := by rw [← mul_pow, hβz, one_pow]
  let B : Matrix (Fin 2) (Fin 2) ℂ := betaMatrix β 2
  have h00 : B 0 0 = z ^ 2 := by simp [B, betaMatrix_apply, hinv, hz_sq]
  have h01 : B 0 1 = z ^ 2 := by simp [B, betaMatrix_apply, hinv, hz_sq]
  have h10 : B 1 0 = z := by simp [B, betaMatrix_apply, hinv, hz_sq]
  have h11 : B 1 1 = z ^ 2 := by simp [B, betaMatrix_apply, hinv]
  rw [← Matrix.selfCommutator_eq_zero_iff_isStarNormal, Matrix.selfCommutator_def]
  change Bᴴ * B - B * Bᴴ = 0
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.zero_apply]
  simp only [Matrix.conjTranspose_apply]
  have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl <;>
    simp only [h00, h01, h10, h11, star_pow, hz_star]
  · linear_combination hβz - h2
  · linear_combination (β - z ^ 2) * hβz - z ^ 2 * hβ_sq + β * hz_sq
  · linear_combination (z - β ^ 2) * hβz - β ^ 2 * hz_sq + z * hβ_sq
  · linear_combination h2 - hβz

private lemma frobenius_norm_sq_eq_sum_sq_singularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) =
      ∑ j : Fin n, (Matrix.toEuclideanLin A).singularValues j ^ 2 := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin n → ℂ := fun j ↦ ((Matrix.toEuclideanLin A).singularValues j : ℂ)
  change A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal σ * (V : Matrix (Fin n) (Fin n) ℂ)
    at hA
  have hFrob_eq : ‖A‖ ^ 2 = ‖Matrix.diagonal σ‖ ^ 2 := by
    have hUV : ((‖A‖ ^ 2 : ℝ) : ℂ) = ((‖Matrix.diagonal σ‖ ^ 2 : ℝ) : ℂ) := by
      have htr : ∀ M : Matrix (Fin n) (Fin n) ℂ, ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
        intro M
        rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      rw [htr, htr, hA]
      have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
      have hV : (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.2
      have hmul :
          ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal σ * (V : Matrix (Fin n) (Fin n) ℂ))ᴴ *
            ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal σ *
              (V : Matrix (Fin n) (Fin n) ℂ)) =
            (V : Matrix (Fin n) (Fin n) ℂ)ᴴ *
              ((Matrix.diagonal σ)ᴴ * Matrix.diagonal σ) * (V : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]; congr 2
        rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ, hU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
    exact Complex.ofReal_injective hUV
  have hnormSq : ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp only [Complex.normSq_eq_norm_sq]
  have hdiag_frob : ‖Matrix.diagonal σ‖ ^ 2 =
      ∑ j : Fin n, (Matrix.toEuclideanLin A).singularValues j ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [σ, Complex.normSq_eq_norm_sq]
    · intro j _ hij; rw [Matrix.diagonal_apply_ne _ hij.symm, map_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [← hnormSq, hFrob_eq, hdiag_frob]

/-- **Schur characterization of normality**: a complex square matrix $A \in M_n(\mathbb{C})$ is
normal if and only if its singular values coincide with the moduli of its eigenvalues (listed in
nonincreasing order). -/
theorem isStarNormal_iff_singularValues_eq_eigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStarNormal A ↔
      ∀ j : Fin n, (Matrix.toEuclideanLin A).singularValues j = Matrix.eigenModuli A j := by
  constructor
  · intro hnorm j
    obtain ⟨U, hU, d, hA⟩ :=
      (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hnorm
    let e : Equiv.Perm (Fin n) := Tuple.sort (fun k ↦ -‖d k‖)
    have hanti : Antitone (fun k : Fin n ↦ ‖d (e k)‖) := fun a b hab ↦ by
      have hmono := Tuple.monotone_sort (fun k : Fin n ↦ -‖d k‖) hab
      dsimp only [Function.comp_apply, e] at hmono ⊢; linarith
    have hsv : (Matrix.toEuclideanLin A).singularValues j = ‖d (e j)‖ := by
      rw [hA, Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨star U, Unitary.star_mem hU⟩,
        Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨U, hU⟩,
        Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ) d e hanti j
    have heig : Matrix.eigenModuli A j = ‖d (e j)‖ := by
      have hcp : A.charpoly = (Matrix.diagonal d).charpoly := by
        rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
      rw [Matrix.eigenModuli_eq_of_charpoly_eq hcp, Matrix.eigenModuli_diagonal_of_perm d e hanti]
    exact hsv.trans heig.symm
  · intro hEq
    rw [← Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal, Matrix.normalityDepartureSq_def]
    have hsum_eig : (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
        ∑ j : Fin n, (Matrix.eigenModuli A j) ^ 2 := by
      have hmap : A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2) =
          (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).map (fun r : ℝ ↦ r ^ 2) := by
        rw [Multiset.map_map]; rfl
      rw [hmap, ← Matrix.multiset_map_eigenModuli A, Multiset.map_map]; rfl
    rw [frobenius_norm_sq_eq_sum_sq_singularValues, hsum_eig]
    have hsum_eq : (∑ j : Fin n, (Matrix.toEuclideanLin A).singularValues j ^ 2) =
        ∑ j : Fin n, Matrix.eigenModuli A j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hEq j)
    linarith

/-- For $|\beta| \ge 1$ and $\varepsilon > 0$, the proportion of eigenvalue moduli of
$B_n(\beta)$ outside the $\varepsilon$-neighborhood of $1$ vanishes as $n \to \infty$. -/
theorem tendsto_eigenModuli_outlierCount_div {β : ℂ} (hβ : 1 ≤ ‖β‖) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((Finset.univ.filter fun j : Fin n ↦ ε < |Matrix.eigenModuli (betaMatrix β n) j - 1|).card :
        ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  classical
  have hwc := isWeaklyClustered_betaMatrix_of_isWeylEigenDistributed hβ
  rw [isWeaklyClustered_iff_tendsto] at hwc
  refine (hwc ε hε).congr fun n ↦ ?_
  congr 1
  rw [eigenOutlierCount_sphere_zero_one]
  have h1 : (betaMatrix β n).charpoly.roots.countP (fun z : ℂ ↦ ε < |‖z‖ - 1|) =
      ((betaMatrix β n).charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).countP
        (fun r : ℝ ↦ ε < |r - 1|) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
  have h2 : (Finset.univ.val.map (Matrix.eigenModuli (betaMatrix β n))).countP
      (fun r : ℝ ↦ ε < |r - 1|) =
      (Finset.univ.filter fun j : Fin n ↦
        ε < |Matrix.eigenModuli (betaMatrix β n) j - 1|).card := by
    rw [Multiset.countP_map, ← Finset.card_val (Finset.univ.filter _), Finset.filter_val]
  rw [h1, ← Matrix.multiset_map_eigenModuli (betaMatrix β n), h2]

/-- Asymptotic Weyl distribution of the eigenvalue moduli $\{|\lambda_i(B_n)|\}$ as the constant
function $1$ for $|\beta| \ge 1$. -/
theorem tendsto_eigenModuli_weyl_one {β : ℂ} (hβ : 1 ≤ ‖β‖)
    (F : NNReal → ℂ) (hF : Continuous F) (hF_supp : Bornology.IsBounded (Function.support F)) :
    Tendsto (fun n : ℕ ↦
      (∑ j : Fin n, F ⟨Matrix.eigenModuli (betaMatrix β n) j, Matrix.eigenModuli_nonneg _ _⟩) /
        (n : ℂ)) atTop (𝓝 (F 1)) := by
  refine tendsto_sum_map_of_tendsto_outlierCount (1 : NNReal)
    (fun n j ↦ ⟨Matrix.eigenModuli (betaMatrix β n) j, Matrix.eigenModuli_nonneg _ _⟩)
    (fun δ hδ ↦ ?_) hF (exists_norm_le_of_isBounded_support_proper (0 : NNReal) hF hF_supp)
  refine (tendsto_eigenModuli_outlierCount_div hβ hδ).congr fun n ↦ ?_
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (congrArg Finset.card (Finset.filter_congr ?_))
  intro j _
  change δ < |Matrix.eigenModuli (betaMatrix β n) j - 1| ↔
    δ < dist (Matrix.eigenModuli (betaMatrix β n) j : ℝ) (1 : ℝ)
  rw [Real.dist_eq]

/-- Weak $0$-clustering of $|\sigma_j(B_n) - |\lambda_j(B_n)||$ for $|\beta| \ge 1$. -/
theorem tendsto_count_abs_singularValues_sub_eigenModuli_gt_div {β : ℂ} (hβ : 1 ≤ ‖β‖)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((Finset.univ.filter fun j : Fin n ↦
        ε < |(Matrix.toEuclideanLin (betaMatrix β n)).singularValues j -
          Matrix.eigenModuli (betaMatrix β n) j|).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsv := (isStronglySVClusteredPt_one_betaMatrix β).isWeaklySVClusteredPt
  rw [isWeaklySVClusteredPt_iff_tendsto] at hsv
  have hsum : Tendsto (fun n : ℕ ↦
      (svOutlierCountPt (betaMatrix β n) 1 (ε / 2) : ℝ) / (n : ℝ) +
      ((Finset.univ.filter fun j : Fin n ↦
        ε / 2 < |Matrix.eigenModuli (betaMatrix β n) j - 1|).card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (hsv (ε / 2) (by positivity)).add
      (tendsto_eigenModuli_outlierCount_div hβ (ε := ε / 2) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ by positivity) (fun n ↦ ?_)
  rw [← add_div, ← Nat.cast_add, svOutlierCountPt_def]; gcongr; norm_cast
  let S_sv := Finset.univ.filter fun j : Fin n ↦
    ε / 2 < |(Matrix.toEuclideanLin (betaMatrix β n)).singularValues j - 1|
  let S_eig := Finset.univ.filter fun j : Fin n ↦
    ε / 2 < |Matrix.eigenModuli (betaMatrix β n) j - 1|
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le S_sv S_eig)
  rw [Finset.mem_filter] at hj; rw [Finset.mem_union]; by_contra hnot
  rw [not_or, Finset.mem_filter, Finset.mem_filter] at hnot
  have h1 : |(Matrix.toEuclideanLin (betaMatrix β n)).singularValues j - 1| ≤ ε / 2 :=
    not_lt.mp fun hlt ↦ hnot.1 ⟨Finset.mem_univ j, hlt⟩
  have h2 : |Matrix.eigenModuli (betaMatrix β n) j - 1| ≤ ε / 2 :=
    not_lt.mp fun hlt ↦ hnot.2 ⟨Finset.mem_univ j, hlt⟩
  have hid : (Matrix.toEuclideanLin (betaMatrix β n)).singularValues j -
      Matrix.eigenModuli (betaMatrix β n) j =
      ((Matrix.toEuclideanLin (betaMatrix β n)).singularValues j - 1) -
        (Matrix.eigenModuli (betaMatrix β n) j - 1) := by ring
  have htri := (abs_sub _ _).trans (add_le_add h1 h2); rw [← hid] at htri; linarith [hj.2]

/-- **Asymptotic quasi-normality of $\{B_n(\beta)\}$** for $|\beta| \ge 1$: for every continuous
bounded-support function $F : \mathbb{R} \to \mathbb{C}$, the empirical average of
$F(\sigma_j(B_n) - |\lambda_j(B_n)|)$ converges to $F(0)$. -/
theorem tendsto_singularValues_sub_eigenModuli_zero {β : ℂ} (hβ : 1 ≤ ‖β‖)
    (F : ℝ → ℂ) (hF : Continuous F) (hF_supp : Bornology.IsBounded (Function.support F)) :
    Tendsto (fun n : ℕ ↦
      (∑ j : Fin n,
        F ((Matrix.toEuclideanLin (betaMatrix β n)).singularValues j -
          Matrix.eigenModuli (betaMatrix β n) j)) / (n : ℂ)) atTop (𝓝 (F 0)) := by
  refine tendsto_sum_map_of_tendsto_outlierCount (0 : ℝ)
    (fun n j ↦ (Matrix.toEuclideanLin (betaMatrix β n)).singularValues j -
      Matrix.eigenModuli (betaMatrix β n) j)
    (fun δ hδ ↦ ?_) hF (exists_norm_le_of_isBounded_support_proper (0 : ℝ) hF hF_supp)
  refine (tendsto_count_abs_singularValues_sub_eigenModuli_gt_div hβ hδ).congr fun n ↦ ?_
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (congrArg Finset.card (Finset.filter_congr ?_))
  intro j _; rw [Real.dist_eq, sub_zero]

end NonNormalityAndQuasiNormality

end Papers.arxiv_2311_12568

end
