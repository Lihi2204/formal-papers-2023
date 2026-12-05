module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman,
   "Generalized weighted composition-differentiation operators on weighted Bergman spaces",
   arXiv:2308.13197 (v1), https://arxiv.org/abs/2308.13197. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2308_13197.ComplexSymmetryNormality
public import Papers.arxiv_2308_13197.SelfAdjointnessKernel

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexamples and Sharpness Witnesses on $\mathcal{A}^2_0(\mathbb{D})$

Constructs explicit, unconditionally verified operators on the unweighted Bergman Hilbert space
`WeightedBergmanHilbert 0` ($\mathcal{A}^2_0(\mathbb{D})$) demonstrating the exact sharpness
boundaries and counterexamples documented in `README.md#formalization-notes`, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2308_13197.factNegOneLtZero`: scoped `Fact (-1 < (0 : ℝ))` instance for
  $\mathcal{A}^2_0(\mathbb{D})$.
* `Papers.arxiv_2308_13197.counterexample_multiTerm_csymmetric_selfAdjoint_spectrum`: a compact,
  self-adjoint, $\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with
  $\phi(z) = z/2$, $\psi_1(z) = z^2$, and $\psi_2(z) = \frac{1}{3}z + \frac{1}{6}z^3$ whose
  weights are not of linear-fractional symbol form, for which `monomial 0 1` is not an eigenvector,
  and whose spectrum is not `{0}` despite vanishing canonical Taylor parameters $a_1 = a_2 = 0$.
* `Papers.arxiv_2308_13197.counterexample_thm_2_2_not_isStarNormal`: a bounded
  $\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with $\phi(0) = 0$ that fails
  to be normal (`¬ IsStarNormal`).
* `Papers.arxiv_2308_13197.counterexample_thm_3_1_monomial_cancellation`: a bounded
  $\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with canonical monomial
  weights and non-constant $\phi(z) = z/2$ whose kernel strictly contains `polySubmodule 0 1`.
* `Papers.arxiv_2308_13197.counterexample_cor_3_1_const_symbol`: a bounded
  $\mathcal{C}_{1,1}$-symmetric first-order operator $D_{1,\psi,\phi}$ with constant self-map
  $\phi \equiv 0$ whose kernel strictly contains `polySubmodule 0 1`.
* `Papers.arxiv_2308_13197.vacuity_section_4_nonconstant_and_deriv_zero`: proves that
  `IsNonConstantOnDisk φ`, `deriv φ 0 = 0`, nonzero holomorphic `ψ`, and
  $\mathcal{C}_{\mu,\eta}$-symmetry of `weightedCompDiffOp hD` are jointly inconsistent for every
  $-1 < \alpha$.

## Source correspondence

* `main.tex`: Section 2, Section 3, and
  Section 4 (lines 741--750).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context of each counterexample and
the repaired formulations in `ComplexSymmetryNormality.lean` and `SelfAdjointnessKernel.lean`.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_13197

public section
noncomputable section

/-- Scoped positivity witness `-1 < (0 : ℝ)` for the unweighted Bergman Hilbert space
`WeightedBergmanHilbert 0`. -/
scoped instance factNegOneLtZero : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩

/-! ### 1. Compactness, Spectral Radius, and Basis Helpers on `WeightedBergmanHilbert 0` -/

private lemma isCompactOperator_of_summable_orthonormalBasis
    {T : WeightedBergmanHilbert 0 →L[ℂ] WeightedBergmanHilbert 0}
    (hT : Summable fun m : ℕ ↦ ‖T (orthonormalBasis 0 m)‖) :
    IsCompactOperator T := by
  let b := orthonormalBasis 0
  let R : ℕ → WeightedBergmanHilbert 0 →L[ℂ] WeightedBergmanHilbert 0 := fun m ↦
    (innerSL ℂ (b m)).smulRight (T (b m))
  have hR_comp : ∀ m : ℕ, IsCompactOperator (R m) := fun m ↦ by
    let S : ℂ →L[ℂ] WeightedBergmanHilbert 0 :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (T (b m))
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b m))).clm_comp S
  let TN : ℕ → WeightedBergmanHilbert 0 →L[ℂ] WeightedBergmanHilbert 0 := fun N ↦
    ∑ m ∈ Finset.range N, R m
  have hTN_comp : ∀ N : ℕ, IsCompactOperator (TN N) := fun N ↦ by
    change TN N ∈ compactOperator (RingHom.id ℂ)
      (WeightedBergmanHilbert 0) (WeightedBergmanHilbert 0)
    exact (compactOperator (RingHom.id ℂ) _ _).sum_mem fun m _ ↦ hR_comp m
  have hnorm_le : ∀ N : ℕ, ‖T - TN N‖ ≤ ∑' k : ℕ, ‖T (b (k + N))‖ := fun N ↦ by
    have htsum_nn : 0 ≤ ∑' k : ℕ, ‖T (b (k + N))‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ htsum_nn fun f ↦ ?_
    have hrepr : HasSum (fun m : ℕ ↦ ⟪b m, f⟫_ℂ • b m) f := by
      simpa [b.repr_apply_apply] using b.hasSum_repr f
    have hTf : HasSum (fun m : ℕ ↦ ⟪b m, f⟫_ℂ • T (b m)) (T f) := by
      simpa [map_smul] using hrepr.mapL T
    have hsum_term : Summable (fun m : ℕ ↦ ⟪b m, f⟫_ℂ • T (b m)) := hTf.summable
    have hTN_f : TN N f = ∑ m ∈ Finset.range N, ⟪b m, f⟫_ℂ • T (b m) := by
      simp only [TN, R, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hdiff : (T - TN N) f = ∑' k : ℕ, ⟪b (k + N), f⟫_ℂ • T (b (k + N)) := by
      rw [sub_apply, ← hTf.tsum_eq, ← hsum_term.sum_add_tsum_nat_add N, hTN_f,
        add_sub_cancel_left]
    have hshift_summ : Summable (fun k : ℕ ↦ ‖T (b (k + N))‖ * ‖f‖) :=
      ((summable_nat_add_iff N).mpr hT).mul_right ‖f‖
    have hterm_le : ∀ k : ℕ, ‖⟪b (k + N), f⟫_ℂ • T (b (k + N))‖ ≤ ‖T (b (k + N))‖ * ‖f‖ :=
      fun k ↦ by
        rw [norm_smul]
        have hinner : ‖⟪b (k + N), f⟫_ℂ‖ ≤ ‖f‖ := by
          have hb1 : ‖b (k + N)‖ = 1 := b.orthonormal.1 (k + N)
          simpa [hb1] using norm_inner_le_norm (b (k + N)) f
        calc ‖⟪b (k + N), f⟫_ℂ‖ * ‖T (b (k + N))‖
            ≤ ‖f‖ * ‖T (b (k + N))‖ := mul_le_mul_of_nonneg_right hinner (norm_nonneg _)
          _ = ‖T (b (k + N))‖ * ‖f‖ := mul_comm _ _
    have hnorm_summ : Summable (fun k : ℕ ↦ ‖⟪b (k + N), f⟫_ℂ • T (b (k + N))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hshift_summ
    rw [hdiff]
    calc ‖∑' k : ℕ, ⟪b (k + N), f⟫_ℂ • T (b (k + N))‖
        ≤ ∑' k : ℕ, ‖⟪b (k + N), f⟫_ℂ • T (b (k + N))‖ := norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' k : ℕ, ‖T (b (k + N))‖ * ‖f‖ := hnorm_summ.tsum_le_tsum hterm_le hshift_summ
      _ = (∑' k : ℕ, ‖T (b (k + N))‖) * ‖f‖ := tsum_mul_right
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖T (b (k + N))‖) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, ‖T (b (k + N))‖) =
        fun N : ℕ ↦ (∑' m : ℕ, ‖T (b m)‖) - ∑ m ∈ Finset.range N, ‖T (b m)‖ := by
      ext N
      exact eq_sub_of_add_eq' (hT.sum_add_tsum_nat_add N)
    rw [heq]
    have hlim : Tendsto
        (fun N : ℕ ↦ (∑' m : ℕ, ‖T (b m)‖) - ∑ m ∈ Finset.range N, ‖T (b m)‖)
        atTop (𝓝 ((∑' m : ℕ, ‖T (b m)‖) - ∑' m : ℕ, ‖T (b m)‖)) :=
      tendsto_const_nhds.sub hT.hasSum.tendsto_sum_nat
    rwa [sub_self] at hlim
  have htend_op : Tendsto TN atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
      rw [norm_sub_rev]
      exact hnorm_le N) htend_tail
  exact isCompactOperator_of_tendsto htend_op (.of_forall hTN_comp)

private lemma spectrum_ne_singleton_zero_of_isSelfAdjoint_ne_zero
    {T : WeightedBergmanHilbert 0 →L[ℂ] WeightedBergmanHilbert 0}
    (hSA : IsSelfAdjoint T) (hT : T ≠ 0) :
    spectrum ℂ T ≠ {0} := by
  intro hspec
  have hrad := T.spectralRadius_eq_nnNorm hSA
  have hzero : spectralRadius ℂ T = 0 := by
    rw [spectralRadius_eq_of_unital]
    simp [hspec]
  rw [hzero] at hrad
  have hnn : ‖T‖₊ = 0 := ENNReal.coe_eq_zero.mp hrad.symm
  exact hT (nnNorm_eq_zero.mp hnn)

private lemma orthonormalBasis_zero_coeff_le (m : ℕ) :
    Real.sqrt (Real.Gamma ((m : ℝ) + 0 + 2) / ((m.factorial : ℝ) * Real.Gamma (2 + 0))) ≤
      (m : ℝ) + 1 := by
  have hG1 : Real.Gamma ((m : ℝ) + 0 + 2) = ((m + 1).factorial : ℝ) := by
    rw [add_zero, show (m : ℝ) + 2 = (((m + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma (2 + 0) = 1 := by
    rw [add_zero, show (2 : ℝ) = (((1 : ℕ) : ℝ) + 1) by norm_num, Real.Gamma_nat_eq_factorial]
    simp
  have hratio : Real.Gamma ((m : ℝ) + 0 + 2) / ((m.factorial : ℝ) * Real.Gamma (2 + 0)) =
      (m : ℝ) + 1 := by
    rw [hG1, hG2, mul_one, Nat.factorial_succ, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    push_cast; ring
  rw [hratio, Real.sqrt_le_left (by positivity)]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma half_mem_ball_zero_one : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; norm_num

private lemma one_sub_half_mul_ne_zero {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hv : v ∈ ball (0 : ℂ) 1) : 1 - u * ((1 / 2 : ℂ) * v) ≠ 0 := by
  refine one_sub_ne_zero_of_norm_lt_one ?_
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
  have hv1 : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma cpow_ofReal_three (w : ℂ) : w ^ (((((1 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) = w ^ 3 := by
  have h : ((((1 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h, Complex.cpow_natCast]

private lemma cpow_ofReal_four (w : ℂ) : w ^ (((((2 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) = w ^ 4 := by
  have h : ((((2 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [h, Complex.cpow_natCast]

/-! ### 2. Counterexample 1: Compact Self-Adjoint / $\mathcal{C}_{1,1}$-Symmetric Operator -/

private def ce1C : ℕ → ℝ := fun _ ↦ 1

private def ce1Phi : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z

private def ce1Psi : ℕ → ℂ → ℂ
  | 1 => fun z ↦ z ^ 2
  | 2 => fun z ↦ (1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3
  | _ => fun _ ↦ 0

private lemma ce1Psi_one : ce1Psi 1 = fun z : ℂ ↦ z ^ 2 := rfl

private lemma ce1Psi_two : ce1Psi 2 = fun z : ℂ ↦ (1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3 := rfl

private lemma ce1Phi_isAnalyticSelfMap : IsAnalyticSelfMap ce1Phi := by
  refine isAnalyticSelfMap_iff.mpr ⟨differentiableOn_id.const_mul _, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, ce1Phi, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith [mem_ball_zero_iff.mp hz]

private lemma ce1Phi_mapsTo_closedBall :
    Set.MapsTo ce1Phi (ball (0 : ℂ) 1) (closedBall (0 : ℂ) (1 / 2)) := fun z hz ↦ by
  rw [mem_closedBall_zero_iff, ce1Phi, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith [(mem_ball_zero_iff.mp hz).le]

private lemma ce1Phi_isNonConstantOnDisk : IsNonConstantOnDisk ce1Phi := by
  rw [isNonConstantOnDisk_iff]
  rintro ⟨b, hb⟩
  have h0 := hb 0 (mem_ball_self zero_lt_one)
  have h1 := hb (1 / 2) half_mem_ball_zero_one
  norm_num [ce1Phi] at h0 h1
  rw [← h0] at h1
  norm_num at h1

private lemma ce1Psi_hyp :
    ∀ k ∈ Finset.Icc 1 2,
      DifferentiableOn ℂ (ce1Psi k) (ball (0 : ℂ) 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, ce1Psi k z ≠ 0 := by
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  rcases hk_cases with rfl | rfl
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce1Psi_one]
      exact differentiableOn_pow 2
    · rw [ce1Psi_one]
      norm_num
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce1Psi_two]
      exact (differentiableOn_id.const_mul _).add ((differentiableOn_pow 3).const_mul _)
    · rw [ce1Psi_two]
      norm_num

private lemma ce1Bounded :
    IsBoundedGenWeightedCompDiff 0 2 (fun k ↦ (ce1C k : ℂ)) ce1Psi ce1Phi := by
  refine isBoundedGenWeightedCompDiff_of_mapsTo_closedBall 2 _
    (fun k hk ↦ (ce1Psi_hyp k hk).1) ?_ ce1Phi_isAnalyticSelfMap.differentiableOn
    ⟨1 / 2, by norm_num, by norm_num, ce1Phi_mapsTo_closedBall⟩
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  refine ⟨1, zero_le_one, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  rcases hk_cases with rfl | rfl
  · rw [ce1Psi_one, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz1
  · rw [ce1Psi_two]
    calc ‖(1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3‖
        ≤ ‖(1 / 3 : ℂ) * z‖ + ‖(1 / 6 : ℂ) * z ^ 3‖ := norm_add_le _ _
      _ = (1 / 3 : ℝ) * ‖z‖ + (1 / 6 : ℝ) * ‖z‖ ^ 3 := by
          rw [norm_mul, norm_mul, norm_pow,
            show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
            show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
      _ ≤ (1 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg z) hz1
      _ ≤ 1 := by norm_num

private lemma ce1_monomial_norm_le (m : ℕ) :
    ‖genWeightedCompDiffOp ce1Bounded (monomial 0 m)‖ ≤
      ((m : ℝ) + (m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (m - 1) := by
  refine WeightedBergmanHilbert.norm_le_of_forall_mem_ball_norm_le (by positivity) fun z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have heq_mon : Set.EqOn (monomial 0 m : ℂ → ℂ) (· ^ m) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem 0 m hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [genWeightedCompDiffOp_apply_of_mem ce1Bounded _ hz, genWeightedCompDiffFun_apply, hIcc,
    Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    iteratedDeriv_pow, iteratedDeriv_pow]
  simp only [ce1C, ce1Psi_one, ce1Psi_two, ce1Phi, Complex.ofReal_one, one_mul,
    Nat.descFactorial_one]
  have hdesc2 : (Nat.descFactorial m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, sq]
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    exact mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg m)
  have hterm1 : ‖z ^ 2 * ((m : ℂ) * ((1 / 2 : ℂ) * z) ^ (m - 1))‖ ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow]
    have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
    have hzm1 : ‖z‖ ^ (m - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
    calc ‖z‖ ^ 2 * ((m : ℝ) * ((1 / 2 : ℝ) ^ (m - 1) * ‖z‖ ^ (m - 1)))
        ≤ 1 * ((m : ℝ) * ((1 / 2 : ℝ) ^ (m - 1) * 1)) := by gcongr
      _ = (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by ring
  have hterm2 :
      ‖((1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3) *
          ((Nat.descFactorial m 2 : ℂ) * ((1 / 2 : ℂ) * z) ^ (m - 2))‖ ≤
        (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m - 1) := by
    rcases le_or_gt 2 m with hm2 | hm2
    · have hψ2 : ‖(1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3‖ ≤ 1 / 2 := by
        calc ‖(1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3‖
            ≤ ‖(1 / 3 : ℂ) * z‖ + ‖(1 / 6 : ℂ) * z ^ 3‖ := norm_add_le _ _
          _ = (1 / 3 : ℝ) * ‖z‖ + (1 / 6 : ℝ) * ‖z‖ ^ 3 := by
              rw [norm_mul, norm_mul, norm_pow,
                show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
                show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
          _ ≤ (1 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg z) hz1
          _ = 1 / 2 := by norm_num
      have hpow_eq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - 2) = (1 / 2 : ℝ) ^ (m - 1) := by
        have hexp : m - 1 = (m - 2) + 1 := by omega
        rw [hexp, pow_succ, mul_comm]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow]
      have hzm2 : ‖z‖ ^ (m - 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
      calc ‖(1 / 3 : ℂ) * z + (1 / 6 : ℂ) * z ^ 3‖ *
            ((Nat.descFactorial m 2 : ℝ) * ((1 / 2 : ℝ) ^ (m - 2) * ‖z‖ ^ (m - 2)))
          ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (m - 2) * 1)) := by gcongr
        _ = (m : ℝ) ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m - 2)) := by ring
        _ = (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m - 1) := by rw [hpow_eq]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm2, Nat.cast_zero, zero_mul, mul_zero, norm_zero]
      positivity
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma ce1_orthonormalBasis_norm_le (m : ℕ) :
    ‖genWeightedCompDiffOp ce1Bounded (orthonormalBasis 0 m)‖ ≤
      ((m : ℝ) + 1) * ((m : ℝ) + (m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (m - 1) := by
  let γ : ℝ := Real.sqrt
    (Real.Gamma ((m : ℝ) + 0 + 2) / ((m.factorial : ℝ) * Real.Gamma (2 + 0)))
  have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
  rw [orthonormalBasis_apply, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hγ_nn, mul_assoc]
  exact mul_le_mul (orthonormalBasis_zero_coeff_le m) (ce1_monomial_norm_le m)
    (norm_nonneg _) (by positivity)

private lemma ce1_isCompact : IsCompactOperator (genWeightedCompDiffOp ce1Bounded) := by
  refine isCompactOperator_of_summable_orthonormalBasis ?_
  have hgeom : ∀ k : ℕ, Summable fun m : ℕ ↦ (m : ℝ) ^ k * (1 / 2 : ℝ) ^ m := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (r := (1 / 2 : ℝ)) (by norm_num)
  have hgeom1 : Summable fun m : ℕ ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m := by
    simpa [pow_one] using hgeom 1
  have hcomb : Summable fun m : ℕ ↦
      (2 : ℝ) * ((m : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m + 2 * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) +
        (m : ℝ) * (1 / 2 : ℝ) ^ m) := by
    have h12 : Summable fun m : ℕ ↦
        (m : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m + 2 * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) :=
      (hgeom 3).add ((hgeom 2).mul_left 2)
    exact (h12.add hgeom1).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hcomb
  refine (ce1_orthonormalBasis_norm_le m).trans ?_
  have hpow : (1 / 2 : ℝ) ^ (m - 1) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    cases m with
    | zero => norm_num
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      exact le_of_eq (by ring)
  have hpoly : 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) + (m : ℝ) ^ 2) := by positivity
  calc ((m : ℝ) + 1) * ((m : ℝ) + (m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (m - 1)
      ≤ ((m : ℝ) + 1) * ((m : ℝ) + (m : ℝ) ^ 2) * (2 * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hpow hpoly
    _ = (2 : ℝ) * ((m : ℝ) ^ 3 * (1 / 2 : ℝ) ^ m + 2 * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) +
          (m : ℝ) * (1 / 2 : ℝ) ^ m) := by ring

private lemma ce1_kernel_identity (z u : ℂ) (hne : 1 - u * ((1 / 2 : ℂ) * z) ≠ 0) :
    (pochhammerWeight 0 1 : ℂ) * ce1Psi 1 z * u ^ 1 /
        (1 - u * ce1Phi z) ^ (((((1 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) +
      (pochhammerWeight 0 2 : ℂ) * ce1Psi 2 z * u ^ 2 /
        (1 - u * ce1Phi z) ^ (((((2 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) =
    (pochhammerWeight 0 1 : ℂ) * ce1Psi 1 u * z ^ 1 /
        (1 - z * ce1Phi u) ^ (((((1 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) +
      (pochhammerWeight 0 2 : ℂ) * ce1Psi 2 u * z ^ 2 /
        (1 - z * ce1Phi u) ^ (((((2 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ)) := by
  have hp1 : (pochhammerWeight 0 1 : ℂ) = 2 := by simp
  have hp2 : (pochhammerWeight 0 2 : ℂ) = 6 := by
    rw [pochhammerWeight_succ, pochhammerWeight_one]; norm_num
  have hden_ne : 1 - u * ((1 / 2 : ℂ) * z) ≠ 0 := hne
  rw [hp1, hp2, cpow_ofReal_three, cpow_ofReal_three, cpow_ofReal_four, cpow_ofReal_four,
    ce1Psi_one, ce1Psi_two]
  dsimp only [ce1Phi]
  have heq_den : 1 - z * ((1 / 2 : ℂ) * u) = 1 - u * ((1 / 2 : ℂ) * z) := by ring
  rw [heq_den, pow_one, pow_one]
  field_simp [hden_ne]
  ring

private lemma ce1_isCSymmetric :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (genWeightedCompDiffOp ce1Bounded) := by
  rw [genWeightedCompDiffOp_isCSymmetric_iff_kernel norm_one norm_one ce1Phi_isAnalyticSelfMap
    ce1Bounded]
  intro z hz w hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simpa [ce1C, one_mul] using ce1_kernel_identity z w (one_sub_half_mul_ne_zero hw hz)

private lemma ce1_isSelfAdjoint : IsSelfAdjoint (genWeightedCompDiffOp ce1Bounded) := by
  rw [genWeightedCompDiffOp_isSelfAdjoint_iff_kernel ce1Phi_isAnalyticSelfMap ce1Bounded]
  intro z hz w hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have hsw : star w ∈ ball (0 : ℂ) 1 := by simpa using hw
  have hstar1 : star (ce1Psi 1 w) = ce1Psi 1 (star w) := by
    rw [ce1Psi_one, star_pow]
  have hstar2 : star (ce1Psi 2 w) = ce1Psi 2 (star w) := by
    rw [ce1Psi_two]
    simp only [star_add, star_mul', star_pow, star_div₀]
    norm_num
  have hstarφ : star (ce1Phi w) = ce1Phi (star w) := by
    dsimp only [ce1Phi]
    simp only [star_mul', star_div₀]
    norm_num
  have hid := ce1_kernel_identity z (star w) (one_sub_half_mul_ne_zero hsw hz)
  simp only [ce1C, Complex.ofReal_one, one_mul, hstar1, hstar2, hstarφ]
  convert hid using 2
  · rw [mul_comm (ce1Psi 1 (star w)) _, mul_comm (ce1Phi (star w)) z]
  · rw [mul_comm (ce1Psi 2 (star w)) _, mul_comm (ce1Phi (star w)) z]

private lemma ce1_not_symbol_complex :
    ¬ ∃ (a : ℕ → ℂ) (_c₀ b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
      ∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1,
        ce1Psi k z = a k * z ^ k / (1 - (1 : ℂ) * b * z) ^ (((k : ℝ) + 0 + 2 : ℝ) : ℂ) := by
  rintro ⟨a, _, b, _, hψ⟩
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 = a 1 * z / (1 - b * z) ^ 3 := fun z hz ↦ by
    have hz' := hψ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩) z hz
    have h3 : ((((1 : ℕ) : ℝ) + 0 + 2 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    rw [ce1Psi_one, pow_one, one_mul, h3, Complex.cpow_natCast] at hz'
    exact hz'
  have hev : (fun z : ℂ ↦ z ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ a 1 * z / (1 - b * z) ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact h1 z hz
  have hd_lhs : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℂ))
  have hd_num : HasDerivAt (fun z : ℂ ↦ a 1 * z) (a 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (a 1)
  have hd_den : HasDerivAt (fun z : ℂ ↦ (1 - b * z) ^ 3) (-3 * b) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - b * z) (-b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub (1 : ℂ)
    convert hlin.fun_pow 3 using 1
    ring
  have hd_rhs : HasDerivAt (fun z : ℂ ↦ a 1 * z / (1 - b * z) ^ 3) (a 1) 0 := by
    convert hd_num.fun_div hd_den (by norm_num) using 1
    norm_num
  have ha1 : a 1 = 0 := by
    have hdeq := hev.deriv_eq
    rw [hd_lhs.deriv, hd_rhs.deriv] at hdeq
    exact hdeq.symm
  have heval := h1 (1 / 2) half_mem_ball_zero_one
  rw [ha1, zero_mul, zero_div] at heval
  norm_num at heval

private lemma ce1_monomial_one :
    genWeightedCompDiffOp ce1Bounded (monomial 0 1) = monomial 0 2 := by
  ext z hz
  have heq_mon : Set.EqOn (monomial 0 1 : ℂ → ℂ) (· ^ 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem 0 1 hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [genWeightedCompDiffOp_apply_of_mem ce1Bounded _ hz, genWeightedCompDiffFun_apply, hIcc,
    Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    iteratedDeriv_pow, iteratedDeriv_pow, monomial_apply_of_mem 0 2 hz]
  simp [ce1C, ce1Psi_one]

private lemma ce1_taylor_params_zero :
    ∀ k ∈ Finset.Icc 1 2, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (ce1Psi k) 0 = 0 := by
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  rcases hk_cases with rfl | rfl
  · have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ))
    rw [ce1Psi_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one,
      hd.deriv]
  · have hd1 : ∀ z : ℂ,
        HasDerivAt (fun w : ℂ ↦ (1 / 3 : ℂ) * w + (1 / 6 : ℂ) * w ^ 3)
          ((1 / 3 : ℂ) + (1 / 2 : ℂ) * z ^ 2) z := fun z ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ (1 / 3 : ℂ) * w) (1 / 3 : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (1 / 3 : ℂ)
      have h2 : HasDerivAt (fun w : ℂ ↦ (1 / 6 : ℂ) * w ^ 3) ((1 / 2 : ℂ) * z ^ 2) z := by
        convert (hasDerivAt_pow 3 z).const_mul (1 / 6 : ℂ) using 1
        ring
      exact h1.add h2
    have hderiv_fun :
        deriv (fun w : ℂ ↦ (1 / 3 : ℂ) * w + (1 / 6 : ℂ) * w ^ 3) =
          fun z : ℂ ↦ (1 / 3 : ℂ) + (1 / 2 : ℂ) * z ^ 2 :=
      funext fun z ↦ (hd1 z).deriv
    have hd2 : HasDerivAt (fun z : ℂ ↦ (1 / 3 : ℂ) + (1 / 2 : ℂ) * z ^ 2) 0 0 := by
      have hp : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 2 : ℂ)
      simpa using hp.const_add (1 / 3 : ℂ)
    have h2 : iteratedDeriv 2 (fun w : ℂ ↦ (1 / 3 : ℂ) * w + (1 / 6 : ℂ) * w ^ 3) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, hd2.deriv]
    rw [ce1Psi_two, h2, mul_zero]

/-- **Counterexample 1**: On `WeightedBergmanHilbert 0`, there exists a compact, self-adjoint,
$\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with `φ 0 = 0`, non-constant `φ`,
nonzero real coefficients `c k ≠ 0`, and nonzero holomorphic weights `ψ k` (`k = 1, 2`) that:
(1) refutes the necessity of the linear-fractional symbol representations for
$\mathcal{C}_{\mu,\eta}$-symmetry and self-adjointness, (2) does not have `monomial 0 1` as an
eigenvector, and (3) has spectrum strictly larger than `{0}` even though both canonical Taylor
coefficients `(k!)⁻¹ * iteratedDeriv k (ψ k) 0` vanish. -/
theorem counterexample_multiTerm_csymmetric_selfAdjoint_spectrum :
    ∃ (c : ℕ → ℝ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ)
      (hL : IsBoundedGenWeightedCompDiff 0 2 (fun k ↦ (c k : ℂ)) ψ φ),
      IsAnalyticSelfMap φ ∧ IsNonConstantOnDisk φ ∧ φ 0 = 0 ∧
      (∀ k ∈ Finset.Icc 1 2, c k ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 2,
        DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) ∧ ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
      IsCompactOperator (genWeightedCompDiffOp hL) ∧
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
        (genWeightedCompDiffOp hL) ∧
      IsSelfAdjoint (genWeightedCompDiffOp hL) ∧
      (¬ ∃ (a : ℕ → ℂ) (_c₀ b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        ∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1,
          ψ k z = a k * z ^ k / (1 - (1 : ℂ) * b * z) ^ (((k : ℝ) + 0 + 2 : ℝ) : ℂ)) ∧
      (¬ ∃ (a : ℕ → ℝ) (_c₀ : ℝ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        ∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1,
          ψ k z = (a k : ℂ) * z ^ k / (1 - star b * z) ^ (((k : ℝ) + 0 + 2 : ℝ) : ℂ)) ∧
      genWeightedCompDiffOp hL (monomial 0 1) = monomial 0 2 ∧
      (¬ ∃ μ : ℂ, genWeightedCompDiffOp hL (monomial 0 1) = μ • monomial 0 1) ∧
      (∀ k ∈ Finset.Icc 1 2, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (ψ k) 0 = 0) ∧
      spectrum ℂ (genWeightedCompDiffOp hL) ≠ {0} := by
  have hnot_real :
      ¬ ∃ (a : ℕ → ℝ) (_c₀ : ℝ) (b : ℂ), b ∈ ball (0 : ℂ) 1 ∧
        ∀ k ∈ Finset.Icc 1 2, ∀ z ∈ ball (0 : ℂ) 1,
          ce1Psi k z = (a k : ℂ) * z ^ k / (1 - star b * z) ^ (((k : ℝ) + 0 + 2 : ℝ) : ℂ) := by
    rintro ⟨a, c₀, b, hb, hψ⟩
    refine ce1_not_symbol_complex ⟨fun k ↦ (a k : ℂ), (c₀ : ℂ), star b, by simpa using hb,
      fun k hk z hz ↦ ?_⟩
    simpa [one_mul] using hψ k hk z hz
  have hnot_eig :
      ¬ ∃ μ : ℂ, genWeightedCompDiffOp ce1Bounded (monomial 0 1) = μ • monomial 0 1 := by
    rintro ⟨μ, hμ⟩
    rw [ce1_monomial_one] at hμ
    have ht := congrArg (taylorCoeffCLM 0 2) hμ
    rw [map_smul, smul_eq_mul, taylorCoeffCLM_monomial, taylorCoeffCLM_monomial] at ht
    simp at ht
  have hL_ne : genWeightedCompDiffOp ce1Bounded ≠ 0 := by
    intro h0
    have hmon := ce1_monomial_one
    rw [h0, zero_apply] at hmon
    have ht := congrArg (taylorCoeffCLM 0 2) hmon
    rw [map_zero, taylorCoeffCLM_monomial] at ht
    simp at ht
  exact ⟨ce1C, ce1Psi, ce1Phi, ce1Bounded, ce1Phi_isAnalyticSelfMap, ce1Phi_isNonConstantOnDisk,
    by simp [ce1Phi], fun _ _ ↦ by simp [ce1C], ce1Psi_hyp, ce1_isCompact, ce1_isCSymmetric,
    ce1_isSelfAdjoint, ce1_not_symbol_complex, hnot_real, ce1_monomial_one, hnot_eig,
    ce1_taylor_params_zero, spectrum_ne_singleton_zero_of_isSelfAdjoint_ne_zero
      ce1_isSelfAdjoint hL_ne⟩

/-! ### 3. Counterexample 2: Non-Normal $\mathcal{C}_{1,1}$-Symmetric Two-Term Operator -/

private def ce2C : ℕ → ℂ := fun _ ↦ 1

private def ce2Psi : ℕ → ℂ → ℂ
  | 1 => fun z ↦ z + Complex.I * z ^ 2
  | 2 => fun z ↦ (Complex.I / 3) * z + (1 / 6 : ℂ) * z ^ 2 + (Complex.I / 6) * z ^ 3
  | _ => fun _ ↦ 0

private lemma ce2Psi_one : ce2Psi 1 = fun z : ℂ ↦ z + Complex.I * z ^ 2 := rfl

private lemma ce2Psi_two :
    ce2Psi 2 = fun z : ℂ ↦ (Complex.I / 3) * z + (1 / 6 : ℂ) * z ^ 2 + (Complex.I / 6) * z ^ 3 :=
  rfl

private lemma ce2Psi_hyp :
    ∀ k ∈ Finset.Icc 1 2,
      DifferentiableOn ℂ (ce2Psi k) (ball (0 : ℂ) 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, ce2Psi k z ≠ 0 := by
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  rcases hk_cases with rfl | rfl
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce2Psi_one]
      exact differentiableOn_id.add ((differentiableOn_pow 2).const_mul Complex.I)
    · intro h0
      have hre := congrArg Complex.re h0
      rw [ce2Psi_one, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        pow_two] at hre
      norm_num at hre
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce2Psi_two]
      exact ((differentiableOn_id.const_mul _).add ((differentiableOn_pow 2).const_mul _)).add
        ((differentiableOn_pow 3).const_mul _)
    · intro h0
      have hre := congrArg Complex.re h0
      rw [ce2Psi_two] at hre
      dsimp only at hre
      rw [show ((1 / 2 : ℂ) ^ 2) = 1 / 4 by norm_num,
        show ((1 / 2 : ℂ) ^ 3) = 1 / 8 by norm_num] at hre
      norm_num [Complex.add_re, Complex.mul_re, Complex.div_ofNat] at hre

private lemma ce2Bounded : IsBoundedGenWeightedCompDiff 0 2 ce2C ce2Psi ce1Phi := by
  refine isBoundedGenWeightedCompDiff_of_mapsTo_closedBall 2 ce2C
    (fun k hk ↦ (ce2Psi_hyp k hk).1) ?_ ce1Phi_isAnalyticSelfMap.differentiableOn
    ⟨1 / 2, by norm_num, by norm_num, ce1Phi_mapsTo_closedBall⟩
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  refine ⟨2, by norm_num, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
  have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
  rcases hk_cases with rfl | rfl
  · rw [ce2Psi_one]
    calc ‖z + Complex.I * z ^ 2‖
        ≤ ‖z‖ + ‖Complex.I * z ^ 2‖ := norm_add_le _ _
      _ = ‖z‖ + ‖z‖ ^ 2 := by rw [norm_mul, Complex.norm_I, one_mul, norm_pow]
      _ ≤ 1 + 1 := add_le_add hz1 hz2
      _ = 2 := by norm_num
  · rw [ce2Psi_two]
    have h1 : ‖(Complex.I / 3) * z‖ = (1 / 3 : ℝ) * ‖z‖ := by
      rw [norm_mul, norm_div, Complex.norm_I, show ‖(3 : ℂ)‖ = 3 by norm_num, one_div]
    have h2 : ‖(1 / 6 : ℂ) * z ^ 2‖ = (1 / 6 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
    have h3 : ‖(Complex.I / 6) * z ^ 3‖ = (1 / 6 : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_div, Complex.norm_I, show ‖(6 : ℂ)‖ = 6 by norm_num, norm_pow, one_div]
    calc ‖(Complex.I / 3) * z + (1 / 6 : ℂ) * z ^ 2 + (Complex.I / 6) * z ^ 3‖
        ≤ ‖(Complex.I / 3) * z + (1 / 6 : ℂ) * z ^ 2‖ + ‖(Complex.I / 6) * z ^ 3‖ :=
          norm_add_le _ _
      _ ≤ (‖(Complex.I / 3) * z‖ + ‖(1 / 6 : ℂ) * z ^ 2‖) + ‖(Complex.I / 6) * z ^ 3‖ := by
          gcongr
          exact norm_add_le _ _
      _ = (1 / 3 : ℝ) * ‖z‖ + (1 / 6 : ℝ) * ‖z‖ ^ 2 + (1 / 6 : ℝ) * ‖z‖ ^ 3 := by
          rw [h1, h2, h3]
      _ ≤ (1 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by gcongr
      _ ≤ 2 := by norm_num

private lemma ce2_isCSymmetric :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (genWeightedCompDiffOp ce2Bounded) := by
  rw [genWeightedCompDiffOp_isCSymmetric_iff_kernel norm_one norm_one ce1Phi_isAnalyticSelfMap
    ce2Bounded]
  intro z hz w hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have hp1 : (pochhammerWeight 0 1 : ℂ) = 2 := by simp
  have hp2 : (pochhammerWeight 0 2 : ℂ) = 6 := by
    rw [pochhammerWeight_succ, pochhammerWeight_one]; norm_num
  have hden1 : 1 - 1 * w * ((1 / 2 : ℂ) * z) ≠ 0 := by
    simpa [one_mul] using one_sub_half_mul_ne_zero hw hz
  rw [hp1, hp2, cpow_ofReal_three, cpow_ofReal_three, cpow_ofReal_four, cpow_ofReal_four,
    ce2Psi_one, ce2Psi_two]
  dsimp only [ce2C, ce1Phi]
  have heq_den : 1 - 1 * z * ((1 / 2 : ℂ) * w) = 1 - 1 * w * ((1 / 2 : ℂ) * z) := by ring
  rw [heq_den, one_mul, one_mul, one_mul, one_mul, pow_one, pow_one]
  field_simp [hden1]
  ring

private lemma ce2_monomial_one :
    genWeightedCompDiffOp ce2Bounded (monomial 0 1) =
      monomial 0 1 + Complex.I • monomial 0 2 := by
  ext z hz
  have heq_mon : Set.EqOn (monomial 0 1 : ℂ → ℂ) (· ^ 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem 0 1 hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [genWeightedCompDiffOp_apply_of_mem ce2Bounded _ hz, genWeightedCompDiffFun_apply, hIcc,
    Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    iteratedDeriv_pow, iteratedDeriv_pow, WeightedBergmanHilbert.add_apply,
    WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem 0 1 hz,
    monomial_apply_of_mem 0 2 hz]
  simp [ce2C, ce2Psi_one]

private lemma ce2_monomial_two :
    genWeightedCompDiffOp ce2Bounded (monomial 0 2) =
      (2 * Complex.I / 3) • monomial 0 1 + (4 / 3 : ℂ) • monomial 0 2 +
        (4 * Complex.I / 3) • monomial 0 3 := by
  ext z hz
  have heq_mon : Set.EqOn (monomial 0 2 : ℂ → ℂ) (· ^ 2) (ball (0 : ℂ) 1) :=
    fun w hw ↦ monomial_apply_of_mem 0 2 hw
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [genWeightedCompDiffOp_apply_of_mem ce2Bounded _ hz, genWeightedCompDiffFun_apply, hIcc,
    Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
    iteratedDeriv_pow, iteratedDeriv_pow, WeightedBergmanHilbert.add_apply,
    WeightedBergmanHilbert.add_apply, WeightedBergmanHilbert.smul_apply,
    WeightedBergmanHilbert.smul_apply, WeightedBergmanHilbert.smul_apply,
    monomial_apply_of_mem 0 1 hz, monomial_apply_of_mem 0 2 hz,
    monomial_apply_of_mem 0 3 hz]
  simp only [ce2C, ce2Psi_one, ce2Psi_two, ce1Phi, one_mul,
    show Nat.descFactorial 2 1 = 2 by decide, show Nat.descFactorial 2 2 = 2 by decide,
    Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, show (2 - 2 : ℕ) = 0 by decide,
    pow_one, pow_zero, mul_one]
  ring

private lemma ce2_not_isStarNormal : ¬ IsStarNormal (genWeightedCompDiffOp ce2Bounded) := by
  intro hnorm
  let L := genWeightedCompDiffOp ce2Bounded
  let C := weightedBergmanConj 0 1 1 norm_one norm_one
  have hC : InnerProductSpace.IsConjugation C :=
    isConjugation_weightedBergmanConj 0 1 1 norm_one norm_one
  have hadj_apply : ∀ x : WeightedBergmanHilbert 0, L.adjoint x = C (L (C x)) := fun x ↦ by
    have h1 := ce2_isCSymmetric.apply (C x)
    rw [hC.apply_apply] at h1
    exact ((congrArg C h1).trans (hC.apply_apply _)).symm
  have hcomm : L.adjoint (L (monomial 0 1)) = L (L.adjoint (monomial 0 1)) := by
    have hmul : star L * L = L * star L := hnorm.star_comm_self
    rw [ContinuousLinearMap.star_eq_adjoint] at hmul
    exact congrArg (fun T : WeightedBergmanHilbert 0 →L[ℂ] WeightedBergmanHilbert 0 ↦
      T (monomial 0 1)) hmul
  have hC_mon : ∀ m : ℕ, C (monomial 0 m) = monomial 0 m := fun m ↦ by simp [C]
  have hC_m1_add : C (monomial 0 1 + Complex.I • monomial 0 2) =
      monomial 0 1 - Complex.I • monomial 0 2 := by
    rw [map_add, map_smulₛₗ, hC_mon 1, hC_mon 2, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hLadj_m1 : L.adjoint (monomial 0 1) = monomial 0 1 - Complex.I • monomial 0 2 := by
    rw [hadj_apply, hC_mon 1, ce2_monomial_one, hC_m1_add]
  have hL_sub : L (monomial 0 1 - Complex.I • monomial 0 2) =
      (5 / 3 : ℂ) • monomial 0 1 + (-Complex.I / 3) • monomial 0 2 +
        (4 / 3 : ℂ) • monomial 0 3 := by
    rw [map_sub, map_smul, show L (monomial 0 1) = genWeightedCompDiffOp ce2Bounded (monomial 0 1)
      from rfl, ce2_monomial_one, show L (monomial 0 2) =
      genWeightedCompDiffOp ce2Bounded (monomial 0 2) from rfl, ce2_monomial_two]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    calc (monomial 0 1 + Complex.I • monomial 0 2) -
          ((Complex.I * (2 * Complex.I / 3)) • monomial 0 1 +
            (Complex.I * (4 / 3 : ℂ)) • monomial 0 2 +
            (Complex.I * (4 * Complex.I / 3)) • monomial 0 3)
        = (1 - Complex.I * (2 * Complex.I / 3)) • monomial 0 1 +
            (Complex.I - Complex.I * (4 / 3 : ℂ)) • monomial 0 2 +
            (-(Complex.I * (4 * Complex.I / 3))) • monomial 0 3 := by
          module
      _ = (5 / 3 : ℂ) • monomial 0 1 + (-Complex.I / 3) • monomial 0 2 +
            (4 / 3 : ℂ) • monomial 0 3 := by
          congr 2
          · congr 1; linear_combination -(2 / 3 : ℂ) * hI2
          · congr 1; ring
          · linear_combination -(4 / 3 : ℂ) * hI2
  have hLadj_L : L.adjoint (L (monomial 0 1)) =
      (5 / 3 : ℂ) • monomial 0 1 + (Complex.I / 3) • monomial 0 2 +
        (4 / 3 : ℂ) • monomial 0 3 := by
    have hc53 : starRingEnd ℂ (5 / 3 : ℂ) = 5 / 3 := by
      rw [← show ((5 / 3 : ℝ) : ℂ) = 5 / 3 by norm_num, Complex.conj_ofReal]
    have hc43 : starRingEnd ℂ (4 / 3 : ℂ) = 4 / 3 := by
      rw [← show ((4 / 3 : ℝ) : ℂ) = 4 / 3 by norm_num, Complex.conj_ofReal]
    have hcI3 : starRingEnd ℂ (-Complex.I / 3) = Complex.I / 3 := by
      rw [map_div₀, map_neg, Complex.conj_I, ← show ((3 : ℝ) : ℂ) = 3 by norm_num,
        Complex.conj_ofReal, neg_neg]
    rw [hadj_apply, ce2_monomial_one, hC_m1_add, hL_sub, map_add, map_add,
      map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hC_mon 1, hC_mon 2, hC_mon 3, hc53, hc43, hcI3]
  rw [hLadj_L, hLadj_m1, hL_sub] at hcomm
  have ht := congrArg (taylorCoeffCLM 0 2) hcomm
  simp only [map_add, map_smul, smul_eq_mul, taylorCoeffCLM_monomial] at ht
  have him := congrArg Complex.im ht
  norm_num at him

/-- **Counterexample 2**: On `WeightedBergmanHilbert 0`, there exists a bounded
$\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with `φ 0 = 0`, non-constant `φ`,
nonzero coefficients `c k ≠ 0`, and nonzero holomorphic weights `ψ k` (`k = 1, 2`) that is not
normal (`¬ IsStarNormal`). -/
theorem counterexample_thm_2_2_not_isStarNormal :
    ∃ (c : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ)
      (hL : IsBoundedGenWeightedCompDiff 0 2 c ψ φ),
      IsAnalyticSelfMap φ ∧ IsNonConstantOnDisk φ ∧ φ 0 = 0 ∧
      (∀ k ∈ Finset.Icc 1 2, c k ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 2,
        DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) ∧ ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
        (genWeightedCompDiffOp hL) ∧
      ¬ IsStarNormal (genWeightedCompDiffOp hL) :=
  ⟨ce2C, ce2Psi, ce1Phi, ce2Bounded, ce1Phi_isAnalyticSelfMap, ce1Phi_isNonConstantOnDisk,
    by simp [ce1Phi], fun _ _ ↦ by simp [ce2C], ce2Psi_hyp, ce2_isCSymmetric, ce2_not_isStarNormal⟩

/-! ### 4. Counterexamples 3a and 3b: Kernel Strictly Larger Than $\mathbb{P}_{m-1}(\mathbb{C})$ -/

private def ce3aPsi : ℕ → ℂ → ℂ
  | 1 => fun z ↦ 2 * z
  | 2 => fun z ↦ -(z ^ 2)
  | _ => fun _ ↦ 0

private lemma ce3aPsi_one : ce3aPsi 1 = fun z : ℂ ↦ 2 * z := rfl

private lemma ce3aPsi_two : ce3aPsi 2 = fun z : ℂ ↦ -(z ^ 2) := rfl

private lemma ce3aPsi_hyp :
    ∀ k ∈ Finset.Icc 1 2,
      DifferentiableOn ℂ (ce3aPsi k) (ball (0 : ℂ) 1) ∧
        ∃ z ∈ ball (0 : ℂ) 1, ce3aPsi k z ≠ 0 := by
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  rcases hk_cases with rfl | rfl
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce3aPsi_one]
      exact differentiableOn_id.const_mul 2
    · rw [ce3aPsi_one]; norm_num
  · refine ⟨?_, 1 / 2, half_mem_ball_zero_one, ?_⟩
    · rw [ce3aPsi_two]
      exact (differentiableOn_pow 2).neg
    · rw [ce3aPsi_two]; norm_num

private lemma ce3aBounded : IsBoundedGenWeightedCompDiff 0 2 ce2C ce3aPsi ce1Phi := by
  refine isBoundedGenWeightedCompDiff_of_mapsTo_closedBall 2 ce2C
    (fun k hk ↦ (ce3aPsi_hyp k hk).1) ?_ ce1Phi_isAnalyticSelfMap.differentiableOn
    ⟨1 / 2, by norm_num, by norm_num, ce1Phi_mapsTo_closedBall⟩
  intro k hk
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  refine ⟨2, by norm_num, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  rcases hk_cases with rfl | rfl
  · rw [ce3aPsi_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  · rw [ce3aPsi_two, norm_neg, norm_pow]
    exact (pow_le_one₀ (norm_nonneg z) hz1).trans (by norm_num)

private lemma ce3a_isCSymmetric :
    ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (genWeightedCompDiffOp ce3aBounded) := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 2 else if k = 2 then -1 else 0
  refine genWeightedCompDiffOp_isCSymmetric_of_symbol (a := a) (c₀ := 1 / 2)
    (b := 0) norm_one norm_one (mem_ball_self zero_lt_one) ce1Phi_isAnalyticSelfMap
    ce3aBounded (fun k hk z _ ↦ ?_) (fun z _ ↦ by simp [ce1Phi])
  have hk_cases : k = 1 ∨ k = 2 := by
    have := Finset.mem_Icc.mp hk
    omega
  rcases hk_cases with rfl | rfl <;> simp [ce3aPsi_one, ce3aPsi_two, a]

/-- **Counterexample 3a**: On `WeightedBergmanHilbert 0`, there exists a bounded
$\mathcal{C}_{1,1}$-symmetric two-term operator $L_{2,\psi,\phi}$ with canonical monomial weights
$\psi_1(z) = 2z$, $\psi_2(z) = -z^2$, nonzero coefficients $c_1 = c_2 = 1$
(`minNonzeroOrder 2 c = 1`), and non-constant origin-fixing symbol $\phi(z) = z/2$, for which
`monomial 0 2` lies in the kernel even though `monomial 0 2 ∉ polySubmodule 0 1`, so
`LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap ≠ polySubmodule 0 (minNonzeroOrder 2 c)`. -/
theorem counterexample_thm_3_1_monomial_cancellation :
    ∃ (c : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ)
      (hL : IsBoundedGenWeightedCompDiff 0 2 c ψ φ),
      IsAnalyticSelfMap φ ∧ IsNonConstantOnDisk φ ∧ φ 0 = 0 ∧
      minNonzeroOrder 2 c = 1 ∧
      (∀ k ∈ Finset.Icc 1 2, c k ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 2,
        DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1) ∧ ∃ z ∈ ball (0 : ℂ) 1, ψ k z ≠ 0) ∧
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
        (genWeightedCompDiffOp hL) ∧
      monomial 0 2 ∈ LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap ∧
      monomial 0 2 ∉ polySubmodule 0 (minNonzeroOrder 2 c) ∧
      LinearMap.ker (genWeightedCompDiffOp hL).toLinearMap ≠
        polySubmodule 0 (minNonzeroOrder 2 c) := by
  have hmin : minNonzeroOrder 2 ce2C = 1 := by
    have hset : {k : ℕ | k ∈ Finset.Icc 1 2 ∧ ce2C k ≠ 0} = {1, 2} := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
        ce2C, ne_eq, one_ne_zero, not_false_eq_true, and_true]
      omega
    rw [minNonzeroOrder_def, hset]
    exact le_antisymm (Nat.sInf_le (Set.mem_insert 1 {2}))
      (le_csInf (Set.insert_nonempty 1 {2}) fun b hb ↦ by rcases hb with rfl | rfl <;> omega)
  have hker_mem : monomial 0 2 ∈ LinearMap.ker (genWeightedCompDiffOp ce3aBounded).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext z hz
    have heq_mon : Set.EqOn (monomial 0 2 : ℂ → ℂ) (· ^ 2) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem 0 2 hw
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [genWeightedCompDiffOp_apply_of_mem ce3aBounded _ hz, genWeightedCompDiffFun_apply, hIcc,
      Finset.sum_pair (by decide), weightedCompDiffFun_apply, weightedCompDiffFun_apply,
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball 2 (ce1Phi_isAnalyticSelfMap.mapsTo hz),
      iteratedDeriv_pow, iteratedDeriv_pow, WeightedBergmanHilbert.zero_apply]
    simp only [ce2C, ce3aPsi_one, ce3aPsi_two, ce1Phi, one_mul,
      show Nat.descFactorial 2 1 = 2 by decide, show Nat.descFactorial 2 2 = 2 by decide,
      Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, show (2 - 2 : ℕ) = 0 by decide,
      pow_one, pow_zero, mul_one]
    ring
  have hnot_poly : monomial 0 2 ∉ polySubmodule 0 (minNonzeroOrder 2 ce2C) := by
    rw [hmin, mem_polySubmodule_iff_taylorCoeffCLM]
    intro h
    have h2 := h 2 (by decide)
    rw [taylorCoeffCLM_monomial] at h2
    simp at h2
  have hneq : LinearMap.ker (genWeightedCompDiffOp ce3aBounded).toLinearMap ≠
      polySubmodule 0 (minNonzeroOrder 2 ce2C) := by
    intro heq
    exact hnot_poly (heq ▸ hker_mem)
  exact ⟨ce2C, ce3aPsi, ce1Phi, ce3aBounded, ce1Phi_isAnalyticSelfMap, ce1Phi_isNonConstantOnDisk,
    by simp [ce1Phi], hmin, fun _ _ ↦ by simp [ce2C], ce3aPsi_hyp, ce3a_isCSymmetric, hker_mem,
    hnot_poly, hneq⟩

private lemma ce3bBounded :
    IsBoundedWeightedCompDiff 0 1 (fun z : ℂ ↦ z) (fun _ : ℂ ↦ 0) :=
  isBoundedWeightedCompDiff_of_mapsTo_closedBall 1 differentiableOn_id
    ⟨1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp hz).le⟩
    (differentiableOn_const 0)
    ⟨0, zero_lt_one, le_rfl, fun _ _ ↦ mem_closedBall_self le_rfl⟩

/-- **Counterexample 3b**: On `WeightedBergmanHilbert 0`, the bounded first-order operator
$D_{1,\psi,\phi}$ with $\psi(z) = z$ and constant self-map $\phi(z) \equiv 0$ is
$\mathcal{C}_{1,1}$-symmetric, has nonzero holomorphic weight $\psi$, and satisfies
`monomial 0 2 ∈ LinearMap.ker (weightedCompDiffOp hD).toLinearMap` while
`monomial 0 2 ∉ polySubmodule 0 1`, demonstrating that a non-constancy hypothesis on `φ` is
essential for the kernel equality `ker D_{n,ψ,φ} = polySubmodule α n`. -/
theorem counterexample_cor_3_1_const_symbol :
    ∃ (ψ φ : ℂ → ℂ) (hD : IsBoundedWeightedCompDiff 0 1 ψ φ),
      IsAnalyticSelfMap φ ∧ ¬ IsNonConstantOnDisk φ ∧
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ (∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
        (weightedCompDiffOp hD) ∧
      monomial 0 2 ∈ LinearMap.ker (weightedCompDiffOp hD).toLinearMap ∧
      monomial 0 2 ∉ polySubmodule 0 1 ∧
      LinearMap.ker (weightedCompDiffOp hD).toLinearMap ≠ polySubmodule 0 1 := by
  let ψ : ℂ → ℂ := fun z ↦ z
  let φ : ℂ → ℂ := fun _ ↦ 0
  have hφ : IsAnalyticSelfMap φ :=
    isAnalyticSelfMap_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  have hφ_const : ¬ IsNonConstantOnDisk φ := by
    rw [isNonConstantOnDisk_iff, not_not]
    exact ⟨0, fun _ _ ↦ rfl⟩
  have hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0 :=
    ⟨1 / 2, half_mem_ball_zero_one, by norm_num [ψ]⟩
  have hCS : ContinuousLinearMap.IsCSymmetric (weightedBergmanConj 0 1 1 norm_one norm_one)
      (weightedCompDiffOp ce3bBounded) :=
    weightedCompDiffOp_isCSymmetric_of_symbol (a := 1) (c₀ := 0) (b := 0) norm_one norm_one
      (mem_ball_self zero_lt_one) hφ ce3bBounded
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [φ])
  have hker_mem : monomial 0 2 ∈ LinearMap.ker (weightedCompDiffOp ce3bBounded).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext z hz
    have heq_mon : Set.EqOn (monomial 0 2 : ℂ → ℂ) (· ^ 2) (ball (0 : ℂ) 1) :=
      fun w hw ↦ monomial_apply_of_mem 0 2 hw
    rw [weightedCompDiffOp_apply_of_mem ce3bBounded _ hz, weightedCompDiffFun_apply,
      heq_mon.iteratedDeriv_of_isOpen isOpen_ball 1 (hφ.mapsTo hz), iteratedDeriv_pow,
      WeightedBergmanHilbert.zero_apply]
    dsimp only [φ]
    simp
  have hnot_poly : monomial 0 2 ∉ polySubmodule 0 1 := by
    rw [mem_polySubmodule_iff_taylorCoeffCLM]
    intro h
    have h2 := h 2 (by decide)
    rw [taylorCoeffCLM_monomial] at h2
    simp at h2
  have hneq : LinearMap.ker (weightedCompDiffOp ce3bBounded).toLinearMap ≠ polySubmodule 0 1 := by
    intro heq
    exact hnot_poly (heq ▸ hker_mem)
  exact ⟨ψ, φ, ce3bBounded, hφ, hφ_const, differentiableOn_id, hψ_ne, hCS, hker_mem, hnot_poly,
    hneq⟩

/-! ### 5. Joint Inconsistency in Section 4 (`IsNonConstantOnDisk φ` and `deriv φ 0 = 0`) -/

/-- **Joint inconsistency in Section 4**: For any `-1 < α`, differentiation order `n : ℕ`,
unimodular parameters `‖μ‖ = 1` and `‖η‖ = 1`, analytic self-map `φ`, and nonzero holomorphic
weight `ψ` such that `weightedCompDiffOp hD` is bounded, the conjunction of `IsNonConstantOnDisk φ`,
`deriv φ 0 = 0`, and $\mathcal{C}_{\mu,\eta}$-symmetry of `weightedCompDiffOp hD` is
uninhabited (`False`), since $\mathcal{C}_{\mu,\eta}$-symmetry forces
$\phi(z) = \phi(0) + \phi'(0)z / (1 - \eta\phi(0)z)$. -/
theorem vacuity_section_4_nonconstant_and_deriv_zero {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} {μ η : ℂ} (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (hφ : IsAnalyticSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (hψ_ne : ∃ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    ¬ (IsNonConstantOnDisk φ ∧ deriv φ 0 = 0 ∧
      ContinuousLinearMap.IsCSymmetric (weightedBergmanConj α μ η hμ hη)
        (weightedCompDiffOp hD)) := by
  rintro ⟨hφ_nc, hderiv0, hSymm⟩
  obtain ⟨_, _, _, hφ_eq⟩ :=
    weightedCompDiffOp_eq_symbol_of_isCSymmetric hμ hη hφ hψ hψ_ne hD hSymm
  refine (isNonConstantOnDisk_iff.mp hφ_nc) ⟨φ 0, fun z hz ↦ ?_⟩
  have h := hφ_eq z hz
  rwa [hderiv0, zero_mul, zero_div, add_zero] at h

end
end

end Papers.arxiv_2308_13197
