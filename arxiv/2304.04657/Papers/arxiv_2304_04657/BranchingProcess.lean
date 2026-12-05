module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2304_04657.BranchingRecursion

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Generalized Multi-Type Galton--Watson Process with Immigration

This module formalizes Proposition 5, Remark 9, and the coupled 2-type non-vacuity witness for
Section 6 (*Generalized multi-type Galton--Watson process*, `main.tex`, lines 895–1034) of
Györfi, Lovas, and Rásonyi, *On the strong stability of ergodic
iterations* (`arXiv:2304.04657`), under standard Lean axioms, building on the carriers and lattice
recursion in `Papers.arxiv_2304_04657.BranchingRecursion`:

1. **Conditional Mean Vectors and Proposition 5 (`\label{mos}`, `main.tex`, lines 966–1009)**:
   - Conditional offspring mean vector `gwiCondMean` and the exact $\ell_1$-norm conditional
     expectation identity `lpNorm_one_gwiCondMean_ae_eq`.
   - Proposition 5 (`gwi_isStronglyStable_and_slln`) proving both `IsStronglyStable` and
     `SatisfiesSLLNMap` on `NatOrthant d`, plus the forward coupling corollary
     `gwi_isForwardCoupled` on `Fin d → ℕ`.
2. **Remark 9 (`\label{sept}`, `main.tex`, lines 1022–1033)**:
   - Deterministic mean matrix `gwiMeanMatrix`, unconditional reduction under independence,
     spectral radius bound `norm_eigenvalue_le_of_row_l1_le` showing `\eqref{mos} → \eqref{sept}`,
     and strictness witness `exists_nonneg_matrix_spectral_lt_one_and_row_l1_gt_one`.
3. **Genuine 2-Type Multi-Type GWI Non-Vacuity Witness**:
   - `exists_nonvacuous_gwi_dim2` instantiating all hypotheses and conclusions of Proposition 5 on
     `(ℤ → Bool)` with i.i.d. fair coin flips and nonzero coupled immigration.

## Main declarations

- `Papers.arxiv_2304_04657.gwiCondMean`,
  `Papers.arxiv_2304_04657.lpNorm_one_gwiCondMean_ae_eq`,
  `Papers.arxiv_2304_04657.gwi_isStronglyStable_and_slln`,
  `Papers.arxiv_2304_04657.gwi_isForwardCoupled`.
- `Papers.arxiv_2304_04657.gwiMeanMatrix`,
  `Papers.arxiv_2304_04657.norm_eigenvalue_le_of_row_l1_le`,
  `Papers.arxiv_2304_04657.exists_nonneg_matrix_spectral_lt_one_and_row_l1_gt_one`.
- `Papers.arxiv_2304_04657.exists_nonvacuous_gwi_dim2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 6,
lines 895–1034.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section ConditionalMeanAndProp5

/-- Conditional offspring mean vector `m_i := E[A_{1, 0; i} | F_0]` (`main.tex`, line 966). -/
noncomputable def gwiCondMean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (μ : Measure Ω) (i : Fin d) : Ω → EuclideanSpace ℝ (Fin d) :=
  μ[fun ω ↦ natVecToEuclidean d ((Z 1 ω).1 0 i) | pastFiltration Z 0]

/-- Definitional expansion of `gwiCondMean`. -/
lemma gwiCondMean_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (μ : Measure Ω) (i : Fin d) :
    gwiCondMean Z μ i = μ[fun ω ↦ natVecToEuclidean d ((Z 1 ω).1 0 i) | pastFiltration Z 0] := by
  rfl

private lemma measurable_offspring_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Z : ℤ → Ω → GwiDrive d} (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (t : ℤ) (j : ℕ)
    (i : Fin d) : Measurable (fun ω ↦ (Z t ω).1 j i) :=
  (measurable_pi_apply i).comp ((measurable_pi_apply j).comp (measurable_fst.comp (hZ_meas t)))

private lemma measurable_immig_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Z : ℤ → Ω → GwiDrive d} (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (t : ℤ) :
    Measurable (fun ω ↦ (Z t ω).2) :=
  measurable_snd.comp (hZ_meas t)

/-- Integrability of `natVecToEuclidean d ∘ f` from integrability of its $\ell_1$ norm. -/
theorem integrable_natVecToEuclidean_of_lpNorm_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {f : Ω → Fin d → ℕ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d (f ω))) μ) :
    Integrable (fun ω ↦ natVecToEuclidean d (f ω)) μ := by
  refine Integrable.mono' (hf_int.const_mul (Real.sqrt (d : ℝ)))
    ((measurable_natVecToEuclidean d).comp hf_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_le_sqrt_dim_mul_lpNorm le_rfl _)

/-- Key identity: for nonnegative integer-valued offspring vectors, the $\ell_1$ norm of the
conditional mean `gwiCondMean Z μ i` equals the conditional expectation of the $\ell_1$ norm
`μ[|A_{1, 0; i}|_1 | F_0]` almost surely. -/
theorem lpNorm_one_gwiCondMean_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (i : Fin d)
    (hA_int : Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 0 i))) μ) :
    (fun ω ↦ lpNorm 1 (gwiCondMean Z μ i ω)) =ᵐ[μ]
      μ[fun ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 0 i)) | pastFiltration Z 0] := by
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ natVecToEuclidean d ((Z 1 ω).1 0 i)
  have hX_int : Integrable X μ :=
    integrable_natVecToEuclidean_of_lpNorm_one (measurable_offspring_coord hZ_meas 1 0 i) hA_int
  have hcoord_nn : ∀ k : Fin d, ∀ᵐ ω ∂μ, 0 ≤ (gwiCondMean Z μ i ω) k := fun k ↦ by
    let projk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
    have hcomm := projk.comp_condExp_comm (m := pastFiltration Z 0) hX_int
    have hpos : 0 ≤ᵐ[μ] μ[projk ∘ X | pastFiltration Z 0] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ by simp [projk, X, Nat.cast_nonneg])
    filter_upwards [hcomm, hpos] with ω hω1 hω2
    change 0 ≤ projk (gwiCondMean Z μ i ω)
    rw [show projk (gwiCondMean Z μ i ω) = (projk ∘ μ[X | pastFiltration Z 0]) ω by rfl, hω1]
    exact hω2
  let sumCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ∑ k : Fin d, PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k
  have hsum_comm := sumCLM.comp_condExp_comm (m := pastFiltration Z 0) hX_int
  have hsum_X : (sumCLM ∘ X) = fun ω ↦ lpNorm 1 (X ω) := by
    ext ω
    simp only [Function.comp_apply, sumCLM, FunLike.coe_sum, Finset.sum_apply,
      PiLp.proj_apply, lpNorm_one]
    exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (by simp [X])).symm
  rw [hsum_X] at hsum_comm
  filter_upwards [ae_all_iff.mpr hcoord_nn, hsum_comm] with ω hω_nn hω_sum
  have h1 : lpNorm 1 (gwiCondMean Z μ i ω) = sumCLM (gwiCondMean Z μ i ω) := by
    rw [lpNorm_one]
    simp only [sumCLM, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hω_nn k)
  rw [h1]
  exact hω_sum

private lemma lpNorm_one_gwiLatStep_sub {d : ℕ} {x x' : NatOrthant d} (hxx' : x ≤ x')
    (z : GwiDrive d) :
    lpNorm 1 ((gwiLatStep x' z).1.1 - (gwiLatStep x z).1.1) =
      ∑ i : Fin d,
        ∑ j ∈ Finset.Ico ((natVecEquivNatOrthant d).symm x i)
          ((natVecEquivNatOrthant d).symm x' i),
          lpNorm 1 (natVecToEuclidean d (z.1 j i)) := by
  let u := (natVecEquivNatOrthant d).symm x
  let u' := (natVecEquivNatOrthant d).symm x'
  have hu : u ≤ u' := natVecEquivNatOrthant_symm_le_iff.mpr hxx'
  have hx : natVecToNatOrthant d u = x := by
    rw [← natVecEquivNatOrthant_apply]; exact (natVecEquivNatOrthant d).apply_symm_apply x
  have hx' : natVecToNatOrthant d u' = x' := by
    rw [← natVecEquivNatOrthant_apply]; exact (natVecEquivNatOrthant d).apply_symm_apply x'
  have hstep_sub : (gwiLatStep x' z).1.1 - (gwiLatStep x z).1.1 =
      (natVecToNatOrthant d (gwiStep u' z)).1.1 - (natVecToNatOrthant d (gwiStep u z)).1.1 := by
    rw [← hx, ← hx', gwiLatStep_natVecToNatOrthant, gwiLatStep_natVecToNatOrthant]
  rw [hstep_sub, lpNorm_one]
  have hcoord : ∀ k : Fin d,
      |((natVecToNatOrthant d (gwiStep u' z)).1.1 - (natVecToNatOrthant d (gwiStep u z)).1.1) k| =
        ∑ i : Fin d, ∑ j ∈ Finset.Ico (u i) (u' i), (z.1 j i k : ℝ) := fun k ↦ by
    have hle : gwiStep u z k ≤ gwiStep u' z k := monotone_gwiStep z hu k
    have hnn : 0 ≤ (gwiStep u' z k : ℝ) - (gwiStep u z k : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hle)
    simp only [PiLp.sub_apply, natVecToNatOrthant_apply]
    rw [abs_of_nonneg hnn, gwiStep_apply, gwiStep_apply]
    push_cast
    have hsub : (∑ i : Fin d, ∑ j ∈ Finset.range (u' i), (z.1 j i k : ℝ)) -
        (∑ i : Fin d, ∑ j ∈ Finset.range (u i), (z.1 j i k : ℝ)) =
        ∑ i : Fin d, ∑ j ∈ Finset.Ico (u i) (u' i), (z.1 j i k : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : ∑ j ∈ Finset.range (u' i), (z.1 j i k : ℝ) =
          (∑ j ∈ Finset.range (u i), (z.1 j i k : ℝ)) +
            ∑ j ∈ Finset.Ico (u i) (u' i), (z.1 j i k : ℝ) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (u i)) (hu i)).symm
      linarith
    linarith
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lpNorm_one]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private lemma measurable_lpNorm_one_gwiLatStep_sub {d : ℕ} (x x' : NatOrthant d) :
    Measurable fun z : GwiDrive d ↦ lpNorm 1 ((gwiLatStep x' z).1.1 - (gwiLatStep x z).1.1) :=
  (measurable_lpNorm le_rfl).comp
    (((Measurable.of_discrete (f := fun y : NatOrthant d ↦ y.1.1)).comp
      (measurable_gwiLatStep_fixed x')).sub
      ((Measurable.of_discrete (f := fun y : NatOrthant d ↦ y.1.1)).comp
        (measurable_gwiLatStep_fixed x)))

private lemma condExp_lpNorm_one_gwiLatStep_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hSameLaw : ∀ (j : ℕ) (i : Fin d),
      HasSameCondLaw (fun ω ↦ (Z 1 ω).1 j i) (fun ω ↦ (Z 1 ω).1 0 i) (pastFiltration Z 0) μ)
    (hA_int : ∀ i : Fin d,
      Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 0 i))) μ)
    {ρ : ℝ} (hMean : ∀ i : Fin d, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean Z μ i ω) ≤ ρ)
    (x x' : NatOrthant d) (hxx' : x ≤ x') :
    Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z 1 ω)).1.1 - (gwiLatStep x (Z 1 ω)).1.1)) μ ∧
      μ[fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z 1 ω)).1.1 - (gwiLatStep x (Z 1 ω)).1.1) |
        pastFiltration Z 0] ≤ᵐ[μ] fun _ ↦ ρ * lpNorm 1 (x'.1.1 - x.1.1) := by
  let u := (natVecEquivNatOrthant d).symm x
  let u' := (natVecEquivNatOrthant d).symm x'
  have hu : u ≤ u' := natVecEquivNatOrthant_symm_le_iff.mpr hxx'
  let term : Fin d → ℕ → Ω → ℝ := fun i j ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 j i))
  have hterm : ∀ (i : Fin d) (j : ℕ), Integrable (term i j) μ ∧
      μ[term i j | pastFiltration Z 0] ≤ᵐ[μ] fun _ ↦ ρ := fun i j ↦ by
    have hcomp := (hSameLaw j i).symm.condExp_comp_ae_eq (pastFiltration_le hZ_meas 0)
      (measurable_offspring_coord hZ_meas 1 0 i) (measurable_offspring_coord hZ_meas 1 j i)
      (f := fun v : Fin d → ℕ ↦ lpNorm 1 (natVecToEuclidean d v))
      (fun v ↦ lpNorm_nonneg le_rfl _) (hA_int i)
    refine ⟨hcomp.1, ?_⟩
    filter_upwards [hcomp.2, (lpNorm_one_gwiCondMean_ae_eq hZ_meas i (hA_int i)).symm,
      hMean i] with ω h1 h2 h3
    dsimp only [term]
    dsimp only [Function.comp_def] at h1
    rw [← h1, h2]
    exact h3
  let innerSum : Fin d → Ω → ℝ := fun i ↦ ∑ j ∈ Finset.Ico (u i) (u' i), term i j
  have hrew : (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z 1 ω)).1.1 - (gwiLatStep x (Z 1 ω)).1.1)) =
      ∑ i : Fin d, innerSum i := funext fun ω ↦ by
    simp only [Finset.sum_apply, innerSum, term]
    exact lpNorm_one_gwiLatStep_sub hxx' (Z 1 ω)
  have hint_inner : ∀ i : Fin d, Integrable (innerSum i) μ := fun i ↦
    integrable_finsetSum' _ fun j _ ↦ (hterm i j).1
  have hint_total : Integrable
      (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z 1 ω)).1.1 - (gwiLatStep x (Z 1 ω)).1.1)) μ := by
    rw [hrew]; exact integrable_finsetSum' _ fun i _ ↦ hint_inner i
  refine ⟨hint_total, ?_⟩
  have hce_outer : μ[∑ i : Fin d, innerSum i | pastFiltration Z 0] =ᵐ[μ]
      ∑ i : Fin d, μ[innerSum i | pastFiltration Z 0] :=
    condExp_finsetSum (fun i _ ↦ hint_inner i) (pastFiltration Z 0)
  have hce_inner : ∀ i : Fin d,
      μ[innerSum i | pastFiltration Z 0] =ᵐ[μ]
        ∑ j ∈ Finset.Ico (u i) (u' i), μ[term i j | pastFiltration Z 0] := fun i ↦
    condExp_finsetSum (fun j _ ↦ (hterm i j).1) (pastFiltration Z 0)
  have hae_sum_le : ∀ i : Fin d, ∀ᵐ ω ∂μ,
      (∑ j ∈ Finset.Ico (u i) (u' i), μ[term i j | pastFiltration Z 0] ω) ≤
        ((u' i - u i : ℕ) : ℝ) * ρ := fun i ↦ by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hterm i j).2] with ω hω
    calc ∑ j ∈ Finset.Ico (u i) (u' i), μ[term i j | pastFiltration Z 0] ω
        ≤ ∑ _j ∈ Finset.Ico (u i) (u' i), ρ := Finset.sum_le_sum fun j _ ↦ hω j
      _ = ((u' i - u i : ℕ) : ℝ) * ρ := by simp [Nat.card_Ico]
  have hrhs_eq : ∑ i : Fin d, ((u' i - u i : ℕ) : ℝ) * ρ = ρ * lpNorm 1 (x'.1.1 - x.1.1) := by
    rw [lpNorm_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle_r : x.1.1 i ≤ x'.1.1 i := NonnegOrthant.le_iff.mp (NatOrthant.le_iff.mp hxx') i
    rw [PiLp.sub_apply, abs_of_nonneg (sub_nonneg.mpr hle_r), Nat.cast_sub (hu i),
      natVecEquivNatOrthant_symm_apply_cast, natVecEquivNatOrthant_symm_apply_cast, mul_comm]
  rw [hrew]
  filter_upwards [hce_outer, ae_all_iff.mpr hce_inner, ae_all_iff.mpr hae_sum_le]
    with ω h1 h2 h3
  have h1' : μ[∑ i : Fin d, innerSum i | pastFiltration Z 0] ω =
      ∑ i : Fin d, μ[innerSum i | pastFiltration Z 0] ω := by
    simpa [Finset.sum_apply] using h1
  rw [h1']
  calc ∑ i : Fin d, μ[innerSum i | pastFiltration Z 0] ω
      = ∑ i : Fin d, ∑ j ∈ Finset.Ico (u i) (u' i), μ[term i j | pastFiltration Z 0] ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [Finset.sum_apply] using h2 i
    _ ≤ ∑ i : Fin d, ((u' i - u i : ℕ) : ℝ) * ρ := Finset.sum_le_sum fun i _ ↦ h3 i
    _ = ρ * lpNorm 1 (x'.1.1 - x.1.1) := hrhs_eq

private lemma integral_lpNorm_diff_gwiLatStep_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) {t : ℤ} {X X' : Ω → NatOrthant d}
    (hX_meas : Measurable[pastFiltration Z t] X) (hX'_meas : Measurable[pastFiltration Z t] X')
    (hXX' : ∀ ω, X ω ≤ X' ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hDiff_int : Integrable (fun ω ↦ lpNorm 1 ((X' ω).1.1 - (X ω).1.1)) μ)
    (hContract : ∀ x x' : NatOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1)) μ ∧
      μ[fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1) | pastFiltration Z t] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm 1 (x'.1.1 - x.1.1)) :
    Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep (X' ω) (Z (t + 1) ω)).1.1 -
      (gwiLatStep (X ω) (Z (t + 1) ω)).1.1)) μ ∧
      ∫ ω, lpNorm 1 ((gwiLatStep (X' ω) (Z (t + 1) ω)).1.1 -
        (gwiLatStep (X ω) (Z (t + 1) ω)).1.1) ∂μ ≤
        ρ * ∫ ω, lpNorm 1 ((X' ω).1.1 - (X ω).1.1) ∂μ := by
  have hm := pastFiltration_le hZ_meas t
  have hX_amb : Measurable X := hX_meas.mono hm le_rfl
  have hX'_amb : Measurable X' := hX'_meas.mono hm le_rfl
  let Φ : (NatOrthant d × NatOrthant d) → GwiDrive d → ℝ := fun uv z ↦
    lpNorm 1 ((gwiLatStep uv.2 z).1.1 - (gwiLatStep uv.1 z).1.1)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_countable_discrete fun uv ↦
      measurable_lpNorm_one_gwiLatStep_sub uv.1 uv.2
  have hf_meas : Measurable (fun ω ↦ lpNorm 1 ((gwiLatStep (X' ω) (Z (t + 1) ω)).1.1 -
      (gwiLatStep (X ω) (Z (t + 1) ω)).1.1)) :=
    hΦ_meas.comp ((hX_amb.prodMk hX'_amb).prodMk (hZ_meas (t + 1)))
  have hidx_m : Measurable[pastFiltration Z t] (fun ω ↦ (X ω, X' ω)) := hX_meas.prodMk hX'_meas
  have hlint := lintegral_le_of_countable_partition_condExp hm hidx_m
    (f := fun ω ↦ lpNorm 1 ((gwiLatStep (X' ω) (Z (t + 1) ω)).1.1 -
      (gwiLatStep (X ω) (Z (t + 1) ω)).1.1))
    (hDiff_int.const_mul ρ) (fun _ ↦ mul_nonneg hρ₀ (lpNorm_nonneg le_rfl _))
    fun uv ⟨ω₀, hω₀⟩ ↦ by
      obtain ⟨hω₀1, hω₀2⟩ := Prod.ext_iff.mp hω₀
      have huv : uv.1 ≤ uv.2 := by rw [← hω₀1, ← hω₀2]; exact hXX' ω₀
      refine ⟨fun ω ↦ lpNorm 1 ((gwiLatStep uv.2 (Z (t + 1) ω)).1.1 -
          (gwiLatStep uv.1 (Z (t + 1) ω)).1.1),
        ρ * lpNorm 1 (uv.2.1.1 - uv.1.1.1),
        (measurable_lpNorm_one_gwiLatStep_sub uv.1 uv.2).comp (hZ_meas (t + 1)),
        (hContract uv.1 uv.2 huv).1, fun _ ↦ lpNorm_nonneg le_rfl _, fun ω hω ↦ ?_,
        (hContract uv.1 uv.2 huv).2⟩
      have h1 : X ω = uv.1 := congrArg Prod.fst hω
      have h2 : X' ω = uv.2 := congrArg Prod.snd hω
      exact ⟨by rw [h1, h2], by rw [h1, h2]⟩
  rw [integral_const_mul] at hlint
  have hf_int : Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep (X' ω) (Z (t + 1) ω)).1.1 -
      (gwiLatStep (X ω) (Z (t + 1) ω)).1.1)) μ :=
    (integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal (lpNorm_nonneg le_rfl _))
  refine ⟨hf_int, ?_⟩
  have hnn_rhs : 0 ≤ ρ * ∫ ω, lpNorm 1 ((X' ω).1.1 - (X ω).1.1) ∂μ :=
    mul_nonneg hρ₀ (integral_nonneg fun _ ↦ lpNorm_nonneg le_rfl _)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs, ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun _ ↦ lpNorm_nonneg le_rfl _)]
  exact hlint

private lemma measurable_iSup_enat {Ω : Type*} {m : MeasurableSpace Ω} {f : ℕ → Ω → ℕ∞}
    (hf : ∀ n : ℕ, Measurable[m] (f n)) : Measurable[m] (fun ω ↦ ⨆ n : ℕ, f n ω) := by
  have hle_set : ∀ k : ℕ, MeasurableSet[m] {ω | ⨆ n : ℕ, f n ω ≤ (k : ℕ∞)} := fun k ↦ by
    have heq : {ω | ⨆ n : ℕ, f n ω ≤ (k : ℕ∞)} = ⋂ n : ℕ, {ω | f n ω ≤ (k : ℕ∞)} := by
      ext ω; simp [iSup_le_iff]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      hf n (DiscreteMeasurableSpace.forall_measurableSet (Set.Iic (k : ℕ∞)))
  have hsing : ∀ k : ℕ, MeasurableSet[m] ((fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({(k : ℕ∞)} : Set ℕ∞)) :=
    fun k ↦ by
    cases k with
    | zero =>
      have heq : (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({((0 : ℕ) : ℕ∞)} : Set ℕ∞) =
          {ω | ⨆ n : ℕ, f n ω ≤ ((0 : ℕ) : ℕ∞)} := by
        ext ω; simp [nonpos_iff_eq_zero]
      rw [heq]; exact hle_set 0
    | succ k =>
      have heq : (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({((k + 1 : ℕ) : ℕ∞)} : Set ℕ∞) =
          {ω | ⨆ n : ℕ, f n ω ≤ ((k + 1 : ℕ) : ℕ∞)} \ {ω | ⨆ n : ℕ, f n ω ≤ (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · intro h; rw [h]; exact ⟨le_rfl, fun hle ↦ by
            have := ENat.natCast_le_natCast.mp hle; omega⟩
        · rintro ⟨h1, h2⟩
          cases hsup : ⨆ n : ℕ, f n ω with
          | top => rw [hsup] at h1; exact absurd h1 (not_le_of_gt (ENat.natCast_lt_top (k + 1)))
          | coe c =>
            rw [hsup] at h1 h2
            have hc1 : c ≤ k + 1 := ENat.natCast_le_natCast.mp h1
            have hc2 : ¬ c ≤ k := fun h ↦ h2 (ENat.natCast_le_natCast.mpr h)
            congr; omega
      rw [heq]; exact (hle_set (k + 1)).diff (hle_set k)
  intro s _
  have hs_eq : (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' s =
      ⋃ a ∈ s, (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({a} : Set ℕ∞) := by ext ω; simp
  rw [hs_eq]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦ ?_
  cases a with
  | coe k => exact hsing k
  | top =>
    have htop : (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({(⊤ : ℕ∞)} : Set ℕ∞) =
        (⋃ k : ℕ, (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' ({(k : ℕ∞)} : Set ℕ∞))ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
      cases h : ⨆ n : ℕ, f n ω <;> simp
    rw [htop]
    exact MeasurableSet.compl (MeasurableSet.iUnion hsing)

private noncomputable def gwiLimitFactor (d : ℕ) (z : ℤ → GwiDrive d) : NatOrthant d :=
  natVecToNatOrthant d fun j ↦ ENat.toNat (⨆ n : ℕ,
    (((natVecEquivNatOrthant d).symm
      (negIter gwiLatStep (fun i x ↦ x i) (-(n : ℤ)) 0 0 z) j : ℕ) : ℕ∞))

private lemma measurable_gwiLimitFactor (d : ℕ) : Measurable (gwiLimitFactor d) := by
  refine Measurable.of_discrete.comp (measurable_pi_iff.mpr fun j ↦ Measurable.of_discrete.comp ?_)
  refine measurable_iSup_enat fun n ↦
    (Measurable.of_discrete (f := fun x : NatOrthant d ↦
      (((natVecEquivNatOrthant d).symm x j : ℕ) : ℕ∞))).comp
      (measurable_negIter measurable_uncurry_gwiLatStep (fun i ↦ measurable_pi_apply i)
        (-(n : ℤ)) 0 0)

private noncomputable def gwiLimitProcess {Ω : Type*} {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) : ℤ → Ω → NatOrthant d :=
  twoSidedSlidingFactor (gwiLimitFactor d) Z

private lemma negIter_coord_twoSidedProcessShift_gwi {Ω : Type*} {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (t k n : ℤ) (v : NatOrthant d) (ω : Ω) :
    negIter gwiLatStep (fun i (x : ℤ → GwiDrive d) ↦ x i) k n v (twoSidedProcessShift Z t ω) =
      negIter gwiLatStep Z (k + t) (n + t) v ω := by
  rw [← negIter_shift_int gwiLatStep Z t k n v ω]
  by_cases hkn : k ≤ n
  · simp [negIter_def, hkn, iterSteps_coord_twoSidedProcessShift]
  · simp [negIter_def, hkn]

private lemma gwiLimitProcess_apply_coord {Ω : Type*} {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (t : ℤ) (ω : Ω) (j : Fin d) :
    (natVecEquivNatOrthant d).symm (gwiLimitProcess Z t ω) j =
      ENat.toNat (⨆ n : ℕ,
        (((natVecEquivNatOrthant d).symm (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) j : ℕ) :
          ℕ∞)) := by
  simp only [gwiLimitProcess, twoSidedSlidingFactor_apply, gwiLimitFactor,
    natVecEquivNatOrthant_symm_natVecToNatOrthant]
  congr 2; ext n
  rw [negIter_coord_twoSidedProcessShift_gwi, show -(n : ℤ) + t = t - (n : ℤ) by omega, zero_add]

private lemma monotone_negIter_sub_zero_gwi {Ω : Type*} {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (t : ℤ) (ω : Ω) :
    Monotone (fun n : ℕ ↦ negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [show t - ((n + 1 : ℕ) : ℤ) = (t - (n : ℤ)) - 1 by omega,
      negIter_step_left gwiLatStep Z (by omega : t - (n : ℤ) ≤ t) 0 ω]
    exact monotone_negIter monotone_gwiLatStep Z (t - (n : ℤ)) t ω (NatOrthant.zero_le _)

private lemma measurable_pastFiltration_gwiLimitProcess {Ω : Type*} {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (t : ℤ) :
    Measurable[pastFiltration Z t] (gwiLimitProcess Z t) := by
  have heq : gwiLimitProcess Z t = fun ω ↦ natVecToNatOrthant d fun j ↦
      ENat.toNat (⨆ n : ℕ, (((natVecEquivNatOrthant d).symm
        (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) j : ℕ) : ℕ∞)) := by
    funext ω
    apply (natVecEquivNatOrthant d).symm.injective
    rw [natVecEquivNatOrthant_symm_natVecToNatOrthant]
    ext j; exact gwiLimitProcess_apply_coord Z t ω j
  rw [heq]
  refine @Measurable.comp _ (Fin d → ℕ) _ (pastFiltration Z t) _ _ (natVecToNatOrthant d) _
    Measurable.of_discrete (@measurable_pi_iff _ (Fin d) (fun _ ↦ ℕ) (pastFiltration Z t) _ _ |>.mpr
      fun j ↦ Measurable.of_discrete.comp (measurable_iSup_enat fun n ↦
        (Measurable.of_discrete (f := fun x : NatOrthant d ↦
          (((natVecEquivNatOrthant d).symm x j : ℕ) : ℕ∞))).comp
          (measurable_pastFiltration_negIter measurable_uncurry_gwiLatStep Z (t - (n : ℤ)) t 0)))

private lemma gwi_isStronglyStable_dim_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : ℤ → Ω → GwiDrive 0) :
    IsStronglyStable (gwiLatStep (d := 0)) Z μ ∧
      SatisfiesSLLNMap (fun x : NatOrthant 0 ↦ x.1.1) gwiLatStep Z μ := by
  have hsub : Subsingleton (NatOrthant 0) :=
    ⟨fun x y ↦ NatOrthant.ext_euclidean (PiLp.ext fun i ↦ Fin.elim0 i)⟩
  let VStar : Ω → NatOrthant 0 := fun _ ↦ 0
  let Y := forwardIterRand (gwiLatStep (d := 0)) Z VStar
  have hY_eq : ∀ n : ℕ, Y n = fun _ ↦ 0 := fun n ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) μ := fun n ↦ by
    rw [hY_eq n]; exact measurable_const.aemeasurable
  have hmp : MeasurePreserving (TauCeti.Probability.shift (NatOrthant 0))
      (TauCeti.Probability.pathLaw μ Y) (TauCeti.Probability.pathLaw μ Y) := by
    refine ⟨TauCeti.Probability.measurable_shift, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply TauCeti.Probability.measurable_shift ‹_›]
    exact Subsingleton.set_cases (p := fun s : Set (ℕ → NatOrthant 0) ↦
        TauCeti.Probability.pathLaw μ Y (TauCeti.Probability.shift (NatOrthant 0) ⁻¹' s) =
        TauCeti.Probability.pathLaw μ Y s) (by simp) (by simp) s
  have hErg : IsErgodicProcess Y μ := by
    refine isErgodicProcess_iff.mpr ⟨hY_meas, Ergodic.of_preimage_eq hmp fun s _ _ ↦ ?_⟩
    exact Subsingleton.set_cases (p := fun s : Set (ℕ → NatOrthant 0) ↦
        EventuallyEmptyOrUniv s (ae (TauCeti.Probability.pathLaw μ Y)))
      (by rw [Filter.eventuallyEmptyOrUniv_iff]; exact Or.inr (by simp))
      (by rw [Filter.eventuallyEmptyOrUniv_iff]; exact Or.inl (by simp)) s
  have hConv : ∀ V : Ω → NatOrthant 0, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ dist (forwardIterRand gwiLatStep Z V n ω) (Y n ω)) atTop (𝓝 0) :=
    fun V _ ↦ Eventually.of_forall fun ω ↦ by
      have h1 : ∀ n, forwardIterRand gwiLatStep Z V n ω = Y n ω := fun n ↦ Subsingleton.elim _ _
      simp [h1]
  have hInt : Integrable (fun ω ↦ (VStar ω).1.1) μ := by simp [VStar]
  refine ⟨isStronglyStable_iff.mpr ⟨VStar, hErg, hConv⟩,
    satisfiesSLLNMap_iff.mpr ⟨VStar, hErg, hConv, hInt, fun v ↦ Eventually.of_forall fun ω ↦ ?_⟩⟩
  have h0 : ∀ n : ℕ, (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.Icc 1 n, (forwardIter gwiLatStep Z v i ω).1.1 = 0 := fun n ↦ by
    have hsum : ∑ i ∈ Finset.Icc 1 n, (forwardIter gwiLatStep Z v i ω).1.1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ PiLp.ext fun j ↦ Fin.elim0 j
    rw [hsum, smul_zero]
  have hint0 : ∫ ω', (VStar ω').1.1 ∂μ = 0 := by simp [VStar]
  simp_rw [h0, hint0]; exact tendsto_const_nhds

private lemma geom_sum_le_inv_one_sub_gwi {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  rw [geom_sum_eq hρ₁.ne n, div_le_iff_of_neg (by linarith : ρ - 1 < 0)]
  have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ₀ n
  have hmul : (1 - ρ)⁻¹ * (ρ - 1) = -1 := by field_simp [h1ρ.ne']; ring
  linarith

private lemma negIter_gwiLatStep_l1_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_stat : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hF0_int : Integrable (fun ω ↦ lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1) μ)
    (hContractAll : ∀ t : ℤ, ∀ x x' : NatOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1)) μ ∧
      μ[fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1) | pastFiltration Z t] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm 1 (x'.1.1 - x.1.1))
    (n : ℕ) :
    Integrable (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1) μ ∧
      ∫ ω, lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1 ∂μ ≤
        (∫ ω, lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1 ∂μ) / (1 - ρ) := by
  let C₀ : ℝ := ∫ ω, lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1 ∂μ
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ lpNorm_nonneg le_rfl _
  have hgap : ∀ k : ℕ,
      Integrable (fun ω ↦ lpNorm 1 ((negIter gwiLatStep Z (-(k : ℤ) - 1) 0 0 ω).1.1 -
        (negIter gwiLatStep Z (-(k : ℤ)) 0 0 ω).1.1)) μ ∧
      ∫ ω, lpNorm 1 ((negIter gwiLatStep Z (-(k : ℤ) - 1) 0 0 ω).1.1 -
        (negIter gwiLatStep Z (-(k : ℤ)) 0 0 ω).1.1) ∂μ ≤ ρ ^ k * C₀ := fun k ↦ by
    have hm_step : ∀ m : ℕ, m ≤ k →
        Integrable (fun ω ↦ lpNorm 1
          ((negIter gwiLatStep Z (-(k : ℤ) - 1) (-(k : ℤ) + (m : ℤ)) 0 ω).1.1 -
            (negIter gwiLatStep Z (-(k : ℤ)) (-(k : ℤ) + (m : ℤ)) 0 ω).1.1)) μ ∧
        ∫ ω, lpNorm 1
          ((negIter gwiLatStep Z (-(k : ℤ) - 1) (-(k : ℤ) + (m : ℤ)) 0 ω).1.1 -
            (negIter gwiLatStep Z (-(k : ℤ)) (-(k : ℤ) + (m : ℤ)) 0 ω).1.1) ∂μ ≤ ρ ^ m * C₀ := by
      intro m hmk; induction m with
      | zero =>
        have h1 : ∀ ω, negIter gwiLatStep Z (-(k : ℤ) - 1) (-(k : ℤ) + (0 : ℕ)) 0 ω =
            gwiLatStep 0 (Z (-(k : ℤ)) ω) := fun ω ↦ by
          have hs := negIter_succ_of_le gwiLatStep Z (le_refl (-(k : ℤ) - 1)) 0 ω
          rw [negIter_self, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hs; simpa using hs
        have h2 : ∀ ω, negIter gwiLatStep Z (-(k : ℤ)) (-(k : ℤ) + (0 : ℕ)) 0 ω = 0 := fun ω ↦ by
          simp
        simp_rw [h1, h2, NatOrthant.val_zero, NonnegOrthant.val_zero, sub_zero, pow_zero, one_mul]
        have hid := (hZ_stat.identDistrib_coord (-(k : ℤ)) 0).comp
          ((measurable_lpNorm le_rfl).comp ((Measurable.of_discrete (f := fun x : NatOrthant d ↦
            x.1.1)).comp (measurable_gwiLatStep_fixed 0)))
        exact ⟨hid.integrable_iff.mpr hF0_int, le_of_eq hid.integral_eq⟩
      | succ m ih =>
        obtain ⟨hint_m, hle_m⟩ := ih (by omega)
        let t : ℤ := -(k : ℤ) + (m : ℤ)
        have hle_pt : ∀ ω, negIter gwiLatStep Z (-(k : ℤ)) t 0 ω ≤
            negIter gwiLatStep Z (-(k : ℤ) - 1) t 0 ω := fun ω ↦ by
          rw [negIter_step_left gwiLatStep Z (by omega : -(k : ℤ) ≤ t) 0 ω]
          exact monotone_negIter monotone_gwiLatStep Z (-(k : ℤ)) t ω (NatOrthant.zero_le _)
        obtain ⟨hint_s, hle_s⟩ := integral_lpNorm_diff_gwiLatStep_le hZ_meas
          (measurable_pastFiltration_negIter measurable_uncurry_gwiLatStep Z (-(k : ℤ)) t 0)
          (measurable_pastFiltration_negIter measurable_uncurry_gwiLatStep Z (-(k : ℤ) - 1) t 0)
          hle_pt hρ₀ hint_m (hContractAll t)
        have hr1 : ∀ ω, negIter gwiLatStep Z (-(k : ℤ) - 1) (-(k : ℤ) + ((m + 1 : ℕ) : ℤ)) 0 ω =
            gwiLatStep (negIter gwiLatStep Z (-(k : ℤ) - 1) t 0 ω) (Z (t + 1) ω) := fun ω ↦ by
          rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 by omega,
            negIter_succ_of_le gwiLatStep Z (by omega : -(k : ℤ) - 1 ≤ t) 0 ω]
        have hr2 : ∀ ω, negIter gwiLatStep Z (-(k : ℤ)) (-(k : ℤ) + ((m + 1 : ℕ) : ℤ)) 0 ω =
            gwiLatStep (negIter gwiLatStep Z (-(k : ℤ)) t 0 ω) (Z (t + 1) ω) := fun ω ↦ by
          rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 by omega,
            negIter_succ_of_le gwiLatStep Z (by omega : -(k : ℤ) ≤ t) 0 ω]
        simp_rw [← hr1, ← hr2] at hint_s hle_s
        refine ⟨hint_s, hle_s.trans ?_⟩
        calc ρ * ∫ ω, lpNorm 1 ((negIter gwiLatStep Z (-(k : ℤ) - 1) t 0 ω).1.1 -
              (negIter gwiLatStep Z (-(k : ℤ)) t 0 ω).1.1) ∂μ
            ≤ ρ * (ρ ^ m * C₀) := by gcongr
          _ = ρ ^ (m + 1) * C₀ := by rw [pow_succ', mul_assoc]
    simpa using hm_step k le_rfl
  have htel : ∀ m : ℕ, Integrable (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1) μ ∧
      ∫ ω, lpNorm 1 (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1 ∂μ ≤
        ∑ k ∈ Finset.range m, ρ ^ k * C₀ := fun m ↦ by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, negIter_self, NatOrthant.val_zero, NonnegOrthant.val_zero,
        lpNorm_zero le_rfl]
      exact ⟨integrable_const 0, by simp⟩
    | succ m ih =>
      have hpt : ∀ ω, lpNorm 1 (negIter gwiLatStep Z (-((m + 1 : ℕ) : ℤ)) 0 0 ω).1.1 ≤
          lpNorm 1 (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1 +
            lpNorm 1 ((negIter gwiLatStep Z (-(m : ℤ) - 1) 0 0 ω).1.1 -
              (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1) := fun ω ↦ by
        rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega]
        simpa [add_sub_cancel] using lpNorm_add_le (p := 1) le_rfl
          (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1
          ((negIter gwiLatStep Z (-(m : ℤ) - 1) 0 0 ω).1.1 -
            (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1)
      have hint_s : Integrable
          (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-((m + 1 : ℕ) : ℤ)) 0 0 ω).1.1) μ :=
        Integrable.mono' (ih.1.add (hgap m).1)
          ((measurable_lpNorm le_rfl).comp ((NatOrthant.measurable_euclidean d).comp
            (measurable_negIter measurable_uncurry_gwiLatStep hZ_meas
              (-((m + 1 : ℕ) : ℤ)) 0 0))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _)]; exact hpt ω)
      refine ⟨hint_s, ?_⟩
      rw [Finset.sum_range_succ]
      calc ∫ ω, lpNorm 1 (negIter gwiLatStep Z (-((m + 1 : ℕ) : ℤ)) 0 0 ω).1.1 ∂μ
          ≤ ∫ ω, (lpNorm 1 (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1 +
              lpNorm 1 ((negIter gwiLatStep Z (-(m : ℤ) - 1) 0 0 ω).1.1 -
                (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1)) ∂μ :=
            integral_mono hint_s (ih.1.add (hgap m).1) hpt
        _ = ∫ ω, lpNorm 1 (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1 ∂μ +
              ∫ ω, lpNorm 1 ((negIter gwiLatStep Z (-(m : ℤ) - 1) 0 0 ω).1.1 -
                (negIter gwiLatStep Z (-(m : ℤ)) 0 0 ω).1.1) ∂μ :=
            integral_add ih.1 (hgap m).1
        _ ≤ ∑ k ∈ Finset.range m, ρ ^ k * C₀ + ρ ^ m * C₀ := add_le_add ih.2 (hgap m).2
  refine ⟨(htel n).1, (htel n).2.trans ?_⟩
  rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm C₀]
  exact mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub_gwi hρ₀ hρ n) hC₀_nn

private lemma ae_tendsto_negIter_gwiLimitProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_stat : IsTwoSidedStationaryProcess Z μ) (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    {M : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1) μ)
    (hbdd : ∀ n : ℕ, ∫ ω, lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1 ∂μ ≤ M)
    (t : ℤ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) atTop
      (𝓝 (gwiLimitProcess Z t ω)) := by
  have hmeas_n : ∀ n : ℕ, Measurable (fun ω ↦
      ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)) := fun n ↦
    ENNReal.measurable_ofReal.comp ((measurable_lpNorm le_rfl).comp
      ((NatOrthant.measurable_euclidean d).comp
        (measurable_negIter measurable_uncurry_gwiLatStep hZ_meas (t - (n : ℤ)) t 0)))
  have hmono_n : Monotone (fun (n : ℕ) (ω : Ω) ↦
      ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)) :=
    fun _ _ hab ω ↦ ENNReal.ofReal_le_ofReal (lpNorm_mono_nonnegOrthant le_rfl
      (monotone_negIter_sub_zero_gwi Z t ω hab))
  have hlint_le : ∫⁻ ω,
      (⨆ n : ℕ, ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)) ∂μ ≤
        ENNReal.ofReal M := by
    rw [lintegral_iSup hmeas_n hmono_n]; refine iSup_le fun n ↦ ?_
    let Ψ : (ℤ → GwiDrive d) → ℝ := fun z ↦
      lpNorm 1 (negIter gwiLatStep (fun i x ↦ x i) (-(n : ℤ)) 0 0 z).1.1
    have hΨ_meas : Measurable Ψ := (measurable_lpNorm le_rfl).comp
      ((NatOrthant.measurable_euclidean d).comp
        (measurable_negIter measurable_uncurry_gwiLatStep (fun i ↦ measurable_pi_apply i)
          (-(n : ℤ)) 0 0))
    have heq_t : (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1) =
        Ψ ∘ twoSidedProcessShift Z t := funext fun ω ↦ by
      dsimp [Ψ]; rw [negIter_coord_twoSidedProcessShift_gwi,
        show -(n : ℤ) + t = t - (n : ℤ) by omega, zero_add]
    have heq_0 : (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1) =
        Ψ ∘ (fun ω i ↦ Z i ω) := funext fun ω ↦ by
      dsimp [Ψ]
      have hsh := negIter_coord_twoSidedProcessShift_gwi Z 0 (-(n : ℤ)) 0 0 ω
      simp only [add_zero, twoSidedProcessShift_def] at hsh; rw [hsh]
    have hident_n : IdentDistrib
        (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)
        (fun ω ↦ lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1) μ μ := by
      rw [heq_t, heq_0]; exact identDistrib_twoSidedShift hZ_stat hZ_meas hΨ_meas t
    rw [← ofReal_integral_eq_lintegral_ofReal (hident_n.integrable_iff.mpr (hint n))
      (Eventually.of_forall fun _ ↦ lpNorm_nonneg le_rfl _), hident_n.integral_eq]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  filter_upwards [ae_lt_top (Measurable.iSup hmeas_n)
    (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne] with ω hω_lt
  let S : ℝ≥0∞ :=
    ⨆ n : ℕ, ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)
  have hB : ∀ n : ℕ, lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1 ≤ S.toReal :=
    fun n ↦ by
    have hle : ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1) ≤ S := by
      dsimp only [S]
      exact le_iSup (fun n : ℕ ↦
        ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1)) n
    simpa [ENNReal.toReal_ofReal (lpNorm_nonneg le_rfl _)] using ENNReal.toReal_mono hω_lt.ne hle
  have hcoord_const : ∀ j : Fin d, ∃ N : ℕ, ∀ n ≥ N,
      (natVecEquivNatOrthant d).symm (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) j =
        (natVecEquivNatOrthant d).symm (gwiLimitProcess Z t ω) j := fun j ↦ by
    let u : ℕ → ℕ := fun n ↦
      (natVecEquivNatOrthant d).symm (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) j
    have hu_mono : Monotone u := fun a b hab ↦
      natVecEquivNatOrthant_symm_le_iff.mpr (monotone_negIter_sub_zero_gwi Z t ω hab) j
    have hu_bdd : ∀ n : ℕ, u n ≤ Nat.floor S.toReal := fun n ↦ by
      refine Nat.le_floor ?_
      have h1 : (u n : ℝ) = (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1 j :=
        natVecEquivNatOrthant_symm_apply_cast d _ j
      have h2 : |(negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1 j| ≤
          lpNorm 1 (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1 :=
        abs_apply_le_lpNorm le_rfl _ j
      have h3 : 0 ≤ (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.1 j :=
        (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω).1.2 j
      rw [abs_of_nonneg h3] at h2
      linarith [hB n]
    have hsup_le : (⨆ n : ℕ, (u n : ℕ∞)) ≤ (Nat.floor S.toReal : ℕ∞) :=
      iSup_le fun n ↦ ENat.natCast_le_natCast.mpr (hu_bdd n)
    have hsup_ne : (⨆ n : ℕ, (u n : ℕ∞)) ≠ ⊤ :=
      (lt_of_le_of_lt hsup_le (ENat.natCast_lt_top _)).ne
    let M_j : ℕ := ENat.toNat (⨆ n : ℕ, (u n : ℕ∞))
    have hM_eq : (M_j : ℕ∞) = ⨆ n : ℕ, (u n : ℕ∞) := ENat.natCast_toNat hsup_ne
    have hex : ∃ N : ℕ, u N = M_j := by
      by_contra hnone
      push Not at hnone
      have hlt : ∀ n, u n < M_j := fun n ↦ by
        have hle : (u n : ℕ∞) ≤ (M_j : ℕ∞) := hM_eq ▸ le_iSup (fun n ↦ (u n : ℕ∞)) n
        exact lt_of_le_of_ne (ENat.natCast_le_natCast.mp hle) (hnone n)
      cases hM_cases : M_j with
      | zero => exact absurd (hM_cases ▸ hlt 0) (Nat.not_lt_zero _)
      | succ k =>
        have hle_k : (⨆ n : ℕ, (u n : ℕ∞)) ≤ (k : ℕ∞) := iSup_le fun n ↦ by
          have hn := hM_cases ▸ hlt n
          exact ENat.natCast_le_natCast.mpr (by omega)
        rw [← hM_eq, hM_cases] at hle_k
        exact absurd (ENat.natCast_le_natCast.mp hle_k) (by omega)
    obtain ⟨N, hN⟩ := hex
    refine ⟨N, fun n hn ↦ ?_⟩
    change u n = (natVecEquivNatOrthant d).symm (gwiLimitProcess Z t ω) j
    rw [gwiLimitProcess_apply_coord Z t ω j]
    change u n = M_j
    have hle1 : u N ≤ u n := hu_mono hn
    have hle2 : u n ≤ M_j := ENat.natCast_le_natCast.mp (hM_eq ▸ le_iSup (fun n ↦ (u n : ℕ∞)) n)
    exact le_antisymm hle2 (by rw [← hN]; exact hle1)
  choose N_j hN_j using hcoord_const
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.univ.sup N_j) fun n hn ↦ ?_
  apply (natVecEquivNatOrthant d).symm.injective
  ext j
  exact hN_j j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)

private lemma ae_tendsto_dist_forwardIterRand_gwi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hContractAll : ∀ t : ℤ, ∀ x x' : NatOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1)) μ ∧
      μ[fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1) | pastFiltration Z t] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm 1 (x'.1.1 - x.1.1))
    {X X' : Ω → NatOrthant d}
    (hX_m : Measurable[pastFiltration Z 0] X) (hX'_m : Measurable[pastFiltration Z 0] X')
    (hXX' : ∀ ω, X ω ≤ X' ω)
    (hDiff_int : Integrable (fun ω ↦ lpNorm 1 ((X' ω).1.1 - (X ω).1.1)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist (forwardIterRand gwiLatStep Z X' n ω) (forwardIterRand gwiLatStep Z X n ω))
      atTop (𝓝 0) := by
  let D₀ : ℝ := ∫ ω, lpNorm 1 ((X' ω).1.1 - (X ω).1.1) ∂μ
  have hD₀_nn : 0 ≤ D₀ := integral_nonneg fun _ ↦ lpNorm_nonneg le_rfl _
  have hstep : ∀ n : ℕ,
      Integrable (fun ω ↦
        lpNorm 1 ((forwardIterRand gwiLatStep Z X' n ω).1.1 -
          (forwardIterRand gwiLatStep Z X n ω).1.1)) μ ∧
      ∫ ω, lpNorm 1 ((forwardIterRand gwiLatStep Z X' n ω).1.1 -
        (forwardIterRand gwiLatStep Z X n ω).1.1) ∂μ ≤ ρ ^ n * D₀ := fun n ↦ by
    induction n with
    | zero => simp only [forwardIterRand_zero, pow_zero, one_mul]; exact ⟨hDiff_int, le_rfl⟩
    | succ n ih =>
      have hXn_m : Measurable[pastFiltration Z (n : ℤ)] (forwardIterRand gwiLatStep Z X n) := by
        have heq : forwardIterRand gwiLatStep Z X n =
            fun ω ↦ iterSteps gwiLatStep Z 0 n ω (X ω) :=
          funext fun ω ↦ (forwardIterRand_def _ _ _ _ _).trans (forwardIter_def _ _ _ _ _)
        rw [heq]
        exact measurable_pastFiltration_iterSteps measurable_uncurry_gwiLatStep Z (by omega) hX_m
      have hX'n_m : Measurable[pastFiltration Z (n : ℤ)] (forwardIterRand gwiLatStep Z X' n) := by
        have heq : forwardIterRand gwiLatStep Z X' n =
            fun ω ↦ iterSteps gwiLatStep Z 0 n ω (X' ω) :=
          funext fun ω ↦ (forwardIterRand_def _ _ _ _ _).trans (forwardIter_def _ _ _ _ _)
        rw [heq]
        exact measurable_pastFiltration_iterSteps measurable_uncurry_gwiLatStep Z (by omega) hX'_m
      have hle_n : ∀ ω, forwardIterRand gwiLatStep Z X n ω ≤
          forwardIterRand gwiLatStep Z X' n ω := fun ω ↦ by
        rw [forwardIterRand_def, forwardIterRand_def]
        exact monotone_forwardIter monotone_gwiLatStep Z n ω (hXX' ω)
      obtain ⟨hint_succ, hle_succ⟩ := integral_lpNorm_diff_gwiLatStep_le hZ_meas hXn_m hX'n_m
        hle_n hρ₀ ih.1 (hContractAll (n : ℤ))
      simp_rw [← forwardIterRand_succ] at hint_succ hle_succ
      refine ⟨hint_succ, hle_succ.trans ?_⟩
      calc ρ * ∫ ω, lpNorm 1 ((forwardIterRand gwiLatStep Z X' n ω).1.1 -
            (forwardIterRand gwiLatStep Z X n ω).1.1) ∂μ
          ≤ ρ * (ρ ^ n * D₀) := by gcongr; exact ih.2
        _ = ρ ^ (n + 1) * D₀ := by rw [pow_succ', mul_assoc]
  have hg_meas : ∀ n : ℕ, Measurable (fun ω ↦
      lpNorm 1 ((forwardIterRand gwiLatStep Z X' n ω).1.1 -
        (forwardIterRand gwiLatStep Z X n ω).1.1)) := fun n ↦
    (measurable_lpNorm le_rfl).comp
      (((NatOrthant.measurable_euclidean d).comp
        (measurable_forwardIterRand measurable_uncurry_gwiLatStep hZ_meas
          (hX'_m.mono (pastFiltration_le hZ_meas 0) le_rfl) n)).sub
        ((NatOrthant.measurable_euclidean d).comp
          (measurable_forwardIterRand measurable_uncurry_gwiLatStep hZ_meas
            (hX_m.mono (pastFiltration_le hZ_meas 0) le_rfl) n)))
  have hae_sum := ae_summable_of_integral_le_summable hg_meas
    (fun _ _ ↦ lpNorm_nonneg le_rfl _) (fun n ↦ (hstep n).1)
    (fun n ↦ mul_nonneg (pow_nonneg hρ₀ n) hD₀_nn)
    ((summable_geometric_of_lt_one hρ₀ hρ).mul_right D₀) (fun n ↦ (hstep n).2)
  filter_upwards [hae_sum] with ω hsumm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hsumm.tendsto_atTop_zero.const_mul (Real.sqrt (d : ℝ)))
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [NatOrthant.dist_eq, NonnegOrthant.dist_eq, dist_eq_norm]
  exact norm_le_sqrt_dim_mul_lpNorm le_rfl _

/-- **Proposition 5** (`\label{mos}`, `main.tex`, lines 976–1009): for a two-sided ergodic
driving sequence `Z` with equal conditional offspring laws `A_{1, j; i}` given `F_0`, integrable
`A_{1, 0; i}` and `B_1`, and conditional mean bound `max_i |m_i|_1 ≤ ρ < 1` a.s., the lifted
Galton--Watson process with immigration on `NatOrthant d` is strongly stable and satisfies the
strong law of large numbers. -/
theorem gwi_isStronglyStable_and_slln {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hSameLaw : ∀ (j : ℕ) (i : Fin d),
      HasSameCondLaw (fun ω ↦ (Z 1 ω).1 j i) (fun ω ↦ (Z 1 ω).1 0 i)
        (pastFiltration Z 0) μ)
    (hA_int : ∀ i : Fin d,
      Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 0 i))) μ)
    (hB_int : Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d (Z 1 ω).2)) μ)
    {ρ : ℝ} (hρ : ρ < 1)
    (hMean : ∀ i : Fin d, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean Z μ i ω) ≤ ρ) :
    IsStronglyStable gwiLatStep Z μ ∧
      SatisfiesSLLNMap (fun x : NatOrthant d ↦ x.1.1) gwiLatStep Z μ := by
  by_cases hd : d = 0
  · subst hd; exact gwi_isStronglyStable_dim_zero Z
  have hρ₀ : 0 ≤ ρ := by
    obtain ⟨ω, hω⟩ := (hMean ⟨0, Nat.pos_of_ne_zero hd⟩).exists
    exact (lpNorm_nonneg le_rfl _).trans hω
  have hZ_stat := hZ.isTwoSidedStationaryProcess
  have hContractAll : ∀ t : ℤ, ∀ x x' : NatOrthant d, x ≤ x' →
      Integrable (fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1)) μ ∧
      μ[fun ω ↦ lpNorm 1 ((gwiLatStep x' (Z (t + 1) ω)).1.1 -
        (gwiLatStep x (Z (t + 1) ω)).1.1) | pastFiltration Z t] ≤ᵐ[μ]
        fun _ ↦ ρ * lpNorm 1 (x'.1.1 - x.1.1) := fun t x x' hxx' ↦
    have hc0 := condExp_lpNorm_one_gwiLatStep_sub_le hZ_meas hSameLaw hA_int hMean x x' hxx'
    condExp_pastFiltration_le_of_zero hZ_stat hZ_meas (measurable_lpNorm_one_gwiLatStep_sub x x')
      hc0.1 hc0.2 t
  have hF0_int : Integrable (fun ω ↦ lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1) μ := by
    have heq : (fun ω ↦ lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1) =
        fun ω ↦ lpNorm 1 (natVecToEuclidean d (Z 0 ω).2) := funext fun ω ↦ by
      simp [gwiLatStep_zero]
    rw [heq]
    have hid := (hZ_stat.identDistrib_coord 0 1).comp
      ((measurable_lpNorm le_rfl).comp ((measurable_natVecToEuclidean d).comp measurable_snd))
    exact hid.integrable_iff.mpr hB_int
  let M : ℝ := (∫ ω, lpNorm 1 (gwiLatStep 0 (Z 0 ω)).1.1 ∂μ) / (1 - ρ)
  have hbound := fun n ↦ negIter_gwiLatStep_l1_bound hZ_stat hZ_meas hρ₀ hρ hF0_int hContractAll n
  have htend : ∀ t : ℤ, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) atTop
        (𝓝 (gwiLimitProcess Z t ω)) := fun t ↦
    ae_tendsto_negIter_gwiLimitProcess hZ_stat hZ_meas (fun n ↦ (hbound n).1)
      (fun n ↦ (hbound n).2) t
  have hstrong : IsStrongIterSolution gwiLatStep (gwiLimitProcess Z) Z μ := by
    refine isStrongIterSolution_iff.mpr
      ⟨hZ_stat.twoSidedSlidingFactor (measurable_gwiLimitFactor d), fun t ↦ ?_⟩
    filter_upwards [htend t, htend (t + 1)] with ω hω_t hω_t1
    have hshift : Tendsto (fun n : ℕ ↦
        negIter gwiLatStep Z ((t + 1) - ((n + 1 : ℕ) : ℤ)) (t + 1) 0 ω)
        atTop (𝓝 (gwiLimitProcess Z (t + 1) ω)) := hω_t1.comp (tendsto_add_atTop_nat 1)
    have hrec : (fun n : ℕ ↦ negIter gwiLatStep Z ((t + 1) - ((n + 1 : ℕ) : ℤ)) (t + 1) 0 ω) =
        fun n : ℕ ↦ gwiLatStep (negIter gwiLatStep Z (t - (n : ℤ)) t 0 ω) (Z (t + 1) ω) :=
      funext fun n ↦ by
        rw [show (t + 1) - ((n + 1 : ℕ) : ℤ) = t - (n : ℤ) by omega,
          negIter_succ_of_le gwiLatStep Z (by omega : t - (n : ℤ) ≤ t) 0 ω]
    rw [hrec] at hshift
    exact tendsto_nhds_unique hshift ((continuous_gwiLatStep (Z (t + 1) ω)).tendsto _ |>.comp hω_t)
  let VStar : Ω → NatOrthant d := gwiLimitProcess Z 0
  have hVStar_m0 : Measurable[pastFiltration Z 0] VStar :=
    measurable_pastFiltration_gwiLimitProcess Z 0
  have hVStar_meas : Measurable VStar := hVStar_m0.mono (pastFiltration_le hZ_meas 0) le_rfl
  have hVStar_erg : IsErgodicProcess (forwardIterRand gwiLatStep Z VStar) μ :=
    hstrong.isErgodicProcess_forwardIterRand
      (hZ.twoSidedSlidingFactor (measurable_gwiLimitFactor d))
  have hVStar_int_lp : Integrable (fun ω ↦ lpNorm 1 (VStar ω).1.1) μ := by
    have h0_lint : ∫⁻ ω, ENNReal.ofReal (lpNorm 1 (VStar ω).1.1) ∂μ ≤ ENNReal.ofReal M := by
      have h_ae : (fun ω ↦ ENNReal.ofReal (lpNorm 1 (VStar ω).1.1)) =ᵐ[μ]
          fun ω ↦ liminf (fun n : ℕ ↦
            ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1)) atTop := by
        filter_upwards [htend 0] with ω hω
        exact ((ENNReal.continuous_ofReal.comp ((continuous_lpNorm le_rfl).comp
          ((NonnegOrthant.continuous_val d).comp (NatOrthant.continuous_val d)))).tendsto _ |>.comp
          (by simpa using hω : Tendsto (fun n : ℕ ↦ negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω)
            atTop (𝓝 (VStar ω)))).liminf_eq.symm
      rw [lintegral_congr_ae h_ae]
      refine (lintegral_liminf_le (f := fun (n : ℕ) ω ↦
        ENNReal.ofReal (lpNorm 1 (negIter gwiLatStep Z (-(n : ℤ)) 0 0 ω).1.1))
        fun n ↦ ENNReal.measurable_ofReal.comp ((measurable_lpNorm le_rfl).comp
          ((NatOrthant.measurable_euclidean d).comp
            (measurable_negIter measurable_uncurry_gwiLatStep hZ_meas (-(n : ℤ)) 0 0)))).trans ?_
      refine liminf_le_of_frequently_le' ((Eventually.of_forall fun n ↦ ?_).frequently)
      rw [← ofReal_integral_eq_lintegral_ofReal (hbound n).1
        (Eventually.of_forall fun _ ↦ lpNorm_nonneg le_rfl _)]
      exact ENNReal.ofReal_le_ofReal (hbound n).2
    exact (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp ((measurable_lpNorm le_rfl).comp
        ((NatOrthant.measurable_euclidean d).comp hVStar_meas))).aemeasurable
      (lt_of_le_of_lt h0_lint ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal (lpNorm_nonneg le_rfl _))
  have hVStar_int_euc : Integrable (fun ω ↦ (VStar ω).1.1) μ :=
    Integrable.mono' (hVStar_int_lp.const_mul (Real.sqrt (d : ℝ)))
      ((NatOrthant.measurable_euclidean d).comp hVStar_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_le_sqrt_dim_mul_lpNorm le_rfl _)
  have hae_lo : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist (forwardIterRand gwiLatStep Z (fun _ ↦ 0) n ω)
        (forwardIterRand gwiLatStep Z VStar n ω)) atTop (𝓝 0) := by
    simpa [dist_comm] using ae_tendsto_dist_forwardIterRand_gwi hZ_meas hρ₀ hρ hContractAll
      (@measurable_const _ _ _ (pastFiltration Z 0) 0) hVStar_m0
      (fun ω ↦ NatOrthant.zero_le (VStar ω)) (by simpa using hVStar_int_lp)
  have hae_hi : ∀ m : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist (forwardIterRand gwiLatStep Z (fun ω' ↦ VStar ω' + constNatOrthant d m) n ω)
        (forwardIterRand gwiLatStep Z VStar n ω)) atTop (𝓝 0) := fun m ↦ by
    let addC : NatOrthant d → NatOrthant d := fun v ↦ v + constNatOrthant d m
    have hm_meas : Measurable[pastFiltration Z 0] (fun ω' ↦ addC (VStar ω')) :=
      @Measurable.comp _ _ _ (pastFiltration Z 0) _ _ addC VStar
        continuous_of_discreteTopology.measurable hVStar_m0
    have hm_int : Integrable (fun ω ↦ lpNorm 1 ((addC (VStar ω)).1.1 - (VStar ω).1.1)) μ := by
      simp only [addC, NatOrthant.val_add, NonnegOrthant.val_add, add_sub_cancel_left]
      exact integrable_const _
    exact ae_tendsto_dist_forwardIterRand_gwi hZ_meas hρ₀ hρ hContractAll hVStar_m0 hm_meas
      (fun ω ↦ by
        rw [NatOrthant.le_iff, NonnegOrthant.le_iff]; intro j
        simp only [NatOrthant.val_add, NonnegOrthant.val_add, PiLp.add_apply,
          constNatOrthant_apply]
        linarith [Nat.cast_nonneg (α := ℝ) m]) hm_int
  have hconv_all : ∀ V : Ω → NatOrthant d, Measurable V → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        dist (forwardIterRand gwiLatStep Z V n ω) (forwardIterRand gwiLatStep Z VStar n ω))
        atTop (𝓝 0) := fun V _ ↦ by
    filter_upwards [hae_lo, ae_all_iff.mpr hae_hi] with ω hω_lo hω_hi
    let m : ℕ := Finset.univ.sup fun j : Fin d ↦ (natVecEquivNatOrthant d).symm (V ω) j
    have hV_le : V ω ≤ VStar ω + constNatOrthant d m := by
      rw [NatOrthant.le_iff, NonnegOrthant.le_iff]; intro j
      have hj : (V ω).1.1 j ≤ (m : ℝ) := by
        rw [← natVecEquivNatOrthant_symm_apply_cast d (V ω) j]
        exact Nat.cast_le.mpr
          (Finset.le_sup (f := fun j ↦ (natVecEquivNatOrthant d).symm (V ω) j) (Finset.mem_univ j))
      simp only [NatOrthant.val_add, NonnegOrthant.val_add, PiLp.add_apply, constNatOrthant_apply]
      linarith [(VStar ω).1.2 j]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hω_lo.add (hω_hi m)).const_mul (Real.sqrt (d : ℝ)))
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    let a := forwardIterRand gwiLatStep Z (fun _ ↦ 0) n ω
    let x := forwardIterRand gwiLatStep Z V n ω
    let b := forwardIterRand gwiLatStep Z (fun ω' ↦ VStar ω' + constNatOrthant d m) n ω
    let y := forwardIterRand gwiLatStep Z VStar n ω
    have hax : a ≤ x := by
      dsimp only [a, x]; rw [forwardIterRand_def, forwardIterRand_def]
      exact monotone_forwardIter monotone_gwiLatStep Z n ω (NatOrthant.zero_le (V ω))
    have hxb : x ≤ b := by
      dsimp only [x, b]; rw [forwardIterRand_def, forwardIterRand_def]
      exact monotone_forwardIter monotone_gwiLatStep Z n ω hV_le
    have hcoord : ∀ j : Fin d, |x.1.1 j - y.1.1 j| ≤ dist a y + dist b y := fun j ↦ by
      have h1 := sub_le_sub_right (NonnegOrthant.le_iff.mp (NatOrthant.le_iff.mp hax) j) (y.1.1 j)
      have h2 := sub_le_sub_right (NonnegOrthant.le_iff.mp (NatOrthant.le_iff.mp hxb) j) (y.1.1 j)
      have ha : |a.1.1 j - y.1.1 j| ≤ dist a y := by
        simpa [NatOrthant.dist_eq, NonnegOrthant.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
          PiLp.norm_apply_le (a.1.1 - y.1.1) j
      have hb : |b.1.1 j - y.1.1 j| ≤ dist b y := by
        simpa [NatOrthant.dist_eq, NonnegOrthant.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
          PiLp.norm_apply_le (b.1.1 - y.1.1) j
      rw [abs_le] at ha hb ⊢
      exact ⟨by linarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := b) (y := y)],
        by linarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := b) (y := y)]⟩
    have hnn : 0 ≤ dist a y + dist b y := add_nonneg dist_nonneg dist_nonneg
    change dist x y ≤ Real.sqrt d * (dist a y + dist b y)
    rw [NatOrthant.dist_eq, NonnegOrthant.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq,
      ← Real.sqrt_sq hnn, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.sqrt_le_sqrt <|
      (Finset.sum_le_sum (g := fun _ : Fin d ↦ (dist a y + dist b y) ^ 2) fun j _ ↦ ?_).trans_eq
        (by simp)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x.1.1 j - y.1.1 j), hcoord j]) (hcoord j)
  exact ⟨isStronglyStable_iff.mpr ⟨VStar, hVStar_erg, hconv_all⟩,
    satisfiesSLLNMap_of_witness_integrable (NatOrthant.lipschitzWith_euclidean d)
      (NatOrthant.measurable_euclidean d) hVStar_erg hconv_all hVStar_int_euc⟩

/-- Forward coupling and SLLN corollary of Proposition 5 directly on `Fin d → ℕ`. -/
theorem gwi_isForwardCoupled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ : IsTwoSidedErgodicProcess Z μ) (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hSameLaw : ∀ (j : ℕ) (i : Fin d),
      HasSameCondLaw (fun ω ↦ (Z 1 ω).1 j i) (fun ω ↦ (Z 1 ω).1 0 i)
        (pastFiltration Z 0) μ)
    (hA_int : ∀ i : Fin d,
      Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d ((Z 1 ω).1 0 i))) μ)
    (hB_int : Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean d (Z 1 ω).2)) μ)
    {ρ : ℝ} (hρ : ρ < 1)
    (hMean : ∀ i : Fin d, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean Z μ i ω) ≤ ρ) :
    ∃ VStar : Ω → (Fin d → ℕ),
      Measurable VStar ∧
      IsErgodicProcess (forwardIterRand gwiStep Z VStar) μ ∧
      (∀ V : Ω → (Fin d → ℕ), Measurable V →
        IsForwardCoupled (forwardIterRand gwiStep Z V) (forwardIterRand gwiStep Z VStar) μ) ∧
      Integrable (fun ω ↦ natVecToEuclidean d (VStar ω)) μ ∧
      ∀ v : Fin d → ℕ, ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, natVecToEuclidean d (forwardIter gwiStep Z v i ω))
          atTop (𝓝 (∫ ω', natVecToEuclidean d (VStar ω') ∂μ)) := by
  obtain ⟨_, hslln⟩ := gwi_isStronglyStable_and_slln hZ hZ_meas hSameLaw hA_int hB_int hρ hMean
  obtain ⟨VStarLat, hErgLat, hConvLat, hIntLat, hCesLat⟩ := satisfiesSLLNMap_iff.mp hslln
  have hVStarLat_ae : AEMeasurable VStarLat μ := by simpa using hErgLat.aemeasurable 0
  let VStar : Ω → (Fin d → ℕ) :=
    fun ω ↦ (natVecEquivNatOrthant d).symm (hVStarLat_ae.mk VStarLat ω)
  have hVStar_meas : Measurable VStar := Measurable.of_discrete.comp hVStarLat_ae.measurable_mk
  have hLat_ae : (fun ω ↦ natVecToNatOrthant d (VStar ω)) =ᵐ[μ] VStarLat := by
    filter_upwards [hVStarLat_ae.ae_eq_mk] with ω hω
    dsimp [VStar]
    rw [← natVecEquivNatOrthant_apply, (natVecEquivNatOrthant d).apply_symm_apply]
    exact hω.symm
  have hErg_eq : ∀ n : ℕ, (fun ω ↦ (natVecEquivNatOrthant d).symm
      (forwardIterRand gwiLatStep Z VStarLat n ω)) =ᵐ[μ] forwardIterRand gwiStep Z VStar n := by
    intro n
    filter_upwards [hLat_ae] with ω hω
    rw [forwardIterRand_def, ← hω, forwardIter_gwiLatStep_natVecToNatOrthant,
      natVecEquivNatOrthant_symm_natVecToNatOrthant, ← forwardIterRand_def]
  have hErg : IsErgodicProcess (forwardIterRand gwiStep Z VStar) μ :=
    (hErgLat.comp_measurable
      (Measurable.of_discrete (f := (natVecEquivNatOrthant d).symm))).congr_ae hErg_eq
  have hCoupled : ∀ V : Ω → (Fin d → ℕ), Measurable V →
      IsForwardCoupled (forwardIterRand gwiStep Z V) (forwardIterRand gwiStep Z VStar) μ := by
    intro V hV_meas
    let VLat : Ω → NatOrthant d := fun ω ↦ natVecToNatOrthant d (V ω)
    have hVLat_meas : Measurable VLat := Measurable.of_discrete.comp hV_meas
    rw [isForwardCoupled_iff]
    filter_upwards [hConvLat VLat hVLat_meas, hLat_ae] with ω hω hmk
    obtain ⟨τ, hτ⟩ := eventually_atTop.mp (hω.eventually_lt_const zero_lt_one)
    refine ⟨τ, fun n hn ↦ ?_⟩
    have heqLat := NatOrthant.eq_of_dist_lt_one (hτ n hn.le)
    have h1 := congrArg (natVecEquivNatOrthant d).symm heqLat
    rw [forwardIterRand_gwiLatStep_natVecToNatOrthant,
      natVecEquivNatOrthant_symm_natVecToNatOrthant] at h1
    have h2 : (natVecEquivNatOrthant d).symm (forwardIterRand gwiLatStep Z VStarLat n ω) =
        forwardIterRand gwiStep Z VStar n ω := by
      rw [forwardIterRand_def, ← hmk, forwardIter_gwiLatStep_natVecToNatOrthant,
        natVecEquivNatOrthant_symm_natVecToNatOrthant, ← forwardIterRand_def]
    exact (h1.trans h2).symm
  have hEuc_ae : (fun ω ↦ natVecToEuclidean d (VStar ω)) =ᵐ[μ] fun ω ↦ (VStarLat ω).1.1 := by
    filter_upwards [hLat_ae] with ω hω
    have h := congrArg (fun x : NatOrthant d ↦ x.1.1) hω
    simpa only [val_natVecToNatOrthant, val_natVecToNonneg] using h
  have hInt : Integrable (fun ω ↦ natVecToEuclidean d (VStar ω)) μ :=
    hIntLat.congr hEuc_ae.symm
  have hInt_eq : ∫ ω', natVecToEuclidean d (VStar ω') ∂μ = ∫ ω', (VStarLat ω').1.1 ∂μ :=
    integral_congr_ae hEuc_ae
  refine ⟨VStar, hVStar_meas, hErg, hCoupled, hInt, fun v ↦ ?_⟩
  rw [hInt_eq]
  filter_upwards [hCesLat (natVecToNatOrthant d v)] with ω hω
  refine hω.congr fun n ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [forwardIter_gwiLatStep_natVecToNatOrthant]; simp

end ConditionalMeanAndProp5

section Remark9MeanMatrix

/-- Deterministic offspring mean matrix `M` whose `i`-th row is
`∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ` (`main.tex`, lines 1022–1028). -/
noncomputable def gwiMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (μ : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  fun i k ↦ (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ) k

/-- Definitional expansion of `gwiMeanMatrix`. -/
lemma gwiMeanMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (μ : Measure Ω) :
    gwiMeanMatrix Z μ = fun i k ↦ (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ) k := by rfl

@[simp, grind =] lemma gwiMeanMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (μ : Measure Ω) (i k : Fin d) :
    gwiMeanMatrix Z μ i k = (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ) k := by rfl

/-- Nonnegativity of every entry of `gwiMeanMatrix`. -/
theorem gwiMeanMatrix_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (i k : Fin d) : 0 ≤ gwiMeanMatrix Z μ i k := by
  by_cases hint : Integrable (fun ω ↦ natVecToEuclidean d ((Z 1 ω).1 0 i)) μ
  · let projk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) k
    have hcomm := projk.integral_comp_comm hint
    rw [gwiMeanMatrix_apply]
    change 0 ≤ projk (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ)
    rw [← hcomm]
    exact integral_nonneg fun ω ↦ by simp [projk]
  · simp [gwiMeanMatrix_apply, integral_undef hint]

/-- Row sum of `gwiMeanMatrix Z μ` equals
`lpNorm 1 (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ)`. -/
theorem gwiMeanMatrix_row_sum_eq_lpNorm_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (Z : ℤ → Ω → GwiDrive d) (i : Fin d) :
    ∑ k : Fin d, gwiMeanMatrix Z μ i k =
      lpNorm 1 (∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ) := by
  rw [lpNorm_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← abs_of_nonneg (gwiMeanMatrix_nonneg Z i k), gwiMeanMatrix_apply]

/-- When `(Z 1 ·).1 0 i` is independent of `pastFiltration Z 0` (the i.i.d. setting of Remark 9),
`gwiCondMean Z μ i` equals the constant deterministic mean vector
`∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ` almost surely. -/
theorem gwiCondMean_eq_integral_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (i : Fin d)
    (hIndep : Indep (MeasurableSpace.comap (fun ω ↦ (Z 1 ω).1 0 i) inferInstance)
      (pastFiltration Z 0) μ) :
    gwiCondMean Z μ i =ᵐ[μ] fun _ ↦ ∫ ω, natVecToEuclidean d ((Z 1 ω).1 0 i) ∂μ := by
  have hm1 : MeasurableSpace.comap (fun ω ↦ (Z 1 ω).1 0 i) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (measurable_offspring_coord hZ_meas 1 0 i).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Z 1 ω).1 0 i) inferInstance]
      (fun ω ↦ natVecToEuclidean d ((Z 1 ω).1 0 i)) :=
    ((measurable_natVecToEuclidean d).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact condExp_indep_eq hm1 (pastFiltration_le hZ_meas 0) hsm hIndep

/-- Under independence from `pastFiltration Z 0`, the conditional mean bound `\eqref{mos}` implies
that every row sum of `gwiMeanMatrix Z μ` is at most `ρ`. -/
theorem gwiMeanMatrix_row_sum_le_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hIndep : ∀ i : Fin d, Indep (MeasurableSpace.comap (fun ω ↦ (Z 1 ω).1 0 i) inferInstance)
      (pastFiltration Z 0) μ)
    {ρ : ℝ} (hMean : ∀ i : Fin d, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean Z μ i ω) ≤ ρ)
    (i : Fin d) :
    ∑ k : Fin d, gwiMeanMatrix Z μ i k ≤ ρ := by
  obtain ⟨ω, hω1, hω2⟩ := ((gwiCondMean_eq_integral_of_indep hZ_meas i (hIndep i)).and
    (hMean i)).exists
  dsimp only at hω1
  rw [gwiMeanMatrix_row_sum_eq_lpNorm_one, ← hω1]
  exact hω2

/-- If a nonnegative real matrix `M` has every row sum bounded by `ρ`, then every complex
eigenvalue `lam` of `M.map (algebraMap ℝ ℂ)` satisfies `‖lam‖ ≤ ρ` (`\eqref{mos} → \eqref{sept}`,
`main.tex`, lines 1025–1029). -/
theorem norm_eigenvalue_le_of_row_l1_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM_nn : ∀ i k, 0 ≤ M i k) {ρ : ℝ} (hRow : ∀ i : Fin d, ∑ k : Fin d, M i k ≤ ρ)
    {lam : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : (M.map (algebraMap ℝ ℂ)).mulVec v = lam • v) :
    ‖lam‖ ≤ ρ := by
  have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : v = 0 := funext fun i ↦ absurd (Finset.mem_univ i) (hemp ▸ Finset.notMem_empty i)
    exact hv hzero
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) hd_ne
  have hv_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    have h0 : ‖v i₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    exact hv (funext fun i ↦ norm_eq_zero.mp (le_antisymm ((hi₀ i (Finset.mem_univ i)).trans_eq h0)
      (norm_nonneg _)))
  have hrow_eq := congrFun heig i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
    smul_eq_mul] at hrow_eq
  have hnorm_le : ‖lam‖ * ‖v i₀‖ ≤ ρ * ‖v i₀‖ := by
    calc ‖lam‖ * ‖v i₀‖ = ‖lam * v i₀‖ := (norm_mul lam (v i₀)).symm
      _ = ‖∑ k : Fin d, (M i₀ k : ℂ) * v k‖ := by rw [← hrow_eq]
      _ ≤ ∑ k : Fin d, ‖(M i₀ k : ℂ) * v k‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, M i₀ k * ‖v k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM_nn i₀ k)]
      _ ≤ ∑ k : Fin d, M i₀ k * ‖v i₀‖ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hi₀ k (Finset.mem_univ k)) (hM_nn i₀ k)
      _ = (∑ k : Fin d, M i₀ k) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ρ * ‖v i₀‖ := mul_le_mul_of_nonneg_right (hRow i₀) hv_pos.le
  exact le_of_mul_le_mul_right hnorm_le hv_pos

/-- Corollary showing `\eqref{mos} → \eqref{sept}` directly on `gwiMeanMatrix Z μ` in the
independent setting of Remark 9. -/
theorem gwiMeanMatrix_norm_eigenvalue_lt_one_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Z : ℤ → Ω → GwiDrive d}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t))
    (hIndep : ∀ i : Fin d, Indep (MeasurableSpace.comap (fun ω ↦ (Z 1 ω).1 0 i) inferInstance)
      (pastFiltration Z 0) μ)
    {ρ : ℝ} (hρ : ρ < 1)
    (hMean : ∀ i : Fin d, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean Z μ i ω) ≤ ρ)
    {lam : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : ((gwiMeanMatrix Z μ).map (algebraMap ℝ ℂ)).mulVec v = lam • v) :
    ‖lam‖ ≤ ρ ∧ ‖lam‖ < 1 :=
  have hle := norm_eigenvalue_le_of_row_l1_le (gwiMeanMatrix_nonneg Z)
    (gwiMeanMatrix_row_sum_le_of_indep hZ_meas hIndep hMean) hv heig
  ⟨hle, hle.trans_lt hρ⟩

/-- Strictness of Remark 9 (`main.tex`, line 1029): the nonnegative $2 \times 2$ matrix
`Matrix.of ![![0, 2], ![1 / 4, 0]]` has spectral radius `Real.sqrt (1 / 2) < 1` (`\eqref{sept}`
holds) while row `0` has $\ell_1$-sum `2 > 1` (`\eqref{mos}` fails). -/
theorem exists_nonneg_matrix_spectral_lt_one_and_row_l1_gt_one :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i k, 0 ≤ M i k) ∧
      (∃ i, 1 < ∑ k, M i k) ∧
      (∃ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)).mulVec v = lam • v) ∧
      (∀ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
        (M.map (algebraMap ℝ ℂ)).mulVec v = lam • v →
        ‖lam‖ = Real.sqrt (1 / 2) ∧ ‖lam‖ < 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![1 / 4, 0]]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [M]
  · refine ⟨0, ?_⟩; simp [M, Fin.sum_univ_two]
  · refine ⟨(Real.sqrt (1 / 2) : ℂ), ![2, (Real.sqrt (1 / 2) : ℂ)], ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; norm_num at h0
    · ext i; fin_cases i
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_algebraMap]
        ring
      · have hL : ((M.map (algebraMap ℝ ℂ)).mulVec ![2, (Real.sqrt (1 / 2) : ℂ)]) 1 =
            (1 / 2 : ℂ) := by
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_algebraMap]
          norm_num
        have hR : ((Real.sqrt (1 / 2) : ℂ) • ![2, (Real.sqrt (1 / 2) : ℂ)]) 1 = (1 / 2 : ℂ) := by
          change (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = (1 / 2 : ℂ)
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        exact hL.trans hR.symm
  · intro lam v hv heig
    have h0 := congrFun heig 0
    have h1 := congrFun heig 1
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have h0' : (2 : ℂ) * v 1 = lam * v 0 := by simpa using h0
    have h1' : (1 / 4 : ℂ) * v 0 = lam * v 1 := by
      simpa [show ((4⁻¹ : ℝ) : ℂ) = 1 / 4 by norm_num] using h1
    have hsq0 : lam ^ 2 * v 0 = (1 / 2 : ℂ) * v 0 := by
      calc lam ^ 2 * v 0 = lam * (lam * v 0) := by ring
        _ = lam * ((2 : ℂ) * v 1) := by rw [← h0']
        _ = (2 : ℂ) * (lam * v 1) := by ring
        _ = (2 : ℂ) * ((1 / 4 : ℂ) * v 0) := by rw [← h1']
        _ = (1 / 2 : ℂ) * v 0 := by ring
    have hsq1 : lam ^ 2 * v 1 = (1 / 2 : ℂ) * v 1 := by
      calc lam ^ 2 * v 1 = lam * (lam * v 1) := by ring
        _ = lam * ((1 / 4 : ℂ) * v 0) := by rw [← h1']
        _ = (1 / 4 : ℂ) * (lam * v 0) := by ring
        _ = (1 / 4 : ℂ) * ((2 : ℂ) * v 1) := by rw [← h0']
        _ = (1 / 2 : ℂ) * v 1 := by ring
    have hsq : lam ^ 2 = (1 / 2 : ℂ) := by
      by_cases hv0 : v 0 ≠ 0
      · exact mul_right_cancel₀ hv0 (by simpa [sub_eq_zero] using hsq0)
      · have hv1 : v 1 ≠ 0 := fun h10 ↦ hv (funext fun i ↦ by fin_cases i <;> simp_all)
        exact mul_right_cancel₀ hv1 (by simpa [sub_eq_zero] using hsq1)
    have hnorm_sq : ‖lam‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [← norm_pow, hsq]
      norm_num
    have hnorm_eq : ‖lam‖ = Real.sqrt (1 / 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg lam)]
    refine ⟨hnorm_eq, ?_⟩
    rw [hnorm_eq, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Remark9MeanMatrix

section Dim2NonVacuityWitness

/-- Single-coin GWI driving realization in dimension `d = 2`: type-0 offspring is `(0, 1)` on
`true` and `(0, 0)` on `false`, type-1 offspring is `(1, 0)` on `true` and `(0, 0)` on `false`,
and immigration is `(1, 0)` on `true` and `(0, 1)` on `false`. -/
def gwiWitnessBoolDrive (b : Bool) : GwiDrive 2 :=
  (fun _ i k ↦ if b then (if i = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 1 else 0))
    else 0,
   fun k ↦ if b then (if k = 0 then 1 else 0) else (if k = 0 then 0 else 1))

/-- Definitional expansion of `gwiWitnessBoolDrive`. -/
lemma gwiWitnessBoolDrive_def (b : Bool) :
    gwiWitnessBoolDrive b =
      (fun _ i k ↦ if b then (if i = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 1 else 0))
        else 0,
       fun k ↦ if b then (if k = 0 then 1 else 0) else (if k = 0 then 0 else 1)) := by rfl

/-- Two-sided driving sequence on `ℤ → Bool` obtained by evaluating `gwiWitnessBoolDrive` at
coordinate `t`. -/
def gwiWitnessDrive2D (t : ℤ) (ω : ℤ → Bool) : GwiDrive 2 := gwiWitnessBoolDrive (ω t)

/-- Definitional expansion of `gwiWitnessDrive2D`. -/
lemma gwiWitnessDrive2D_def (t : ℤ) (ω : ℤ → Bool) :
    gwiWitnessDrive2D t ω = gwiWitnessBoolDrive (ω t) := by rfl

private lemma indep_comap_eval_pastFiltration (t : ℤ)
    {μ : Measure (ℤ → Bool)}
    (hindep : iIndepFun (fun i (ω : ℤ → Bool) ↦ ω i) μ) (φ : ℤ → Bool → GwiDrive 2) :
    Indep (MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω (t + 1)) inferInstance)
      (pastFiltration (fun s ω ↦ φ s (ω s)) t) μ := by
  have hdisj : Disjoint ({t + 1} : Set ℤ) {j : ℤ | j ≤ t} :=
    Set.disjoint_singleton_left.mpr (by simp only [Set.mem_ofPred_eq]; omega)
  have hind := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hindep hdisj
  have hS : (⨆ i ∈ ({t + 1} : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω i)
      inferInstance) =
      MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω (t + 1)) inferInstance := by simp
  have hT : pastFiltration (fun s ω ↦ φ s (ω s)) t ≤
      ⨆ i ∈ ({j : ℤ | j ≤ t} : Set ℤ), MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω i)
        inferInstance := by
    rw [pastFiltration_def]; refine iSup_le fun j ↦ ?_
    have hm : Measurable[⨆ i ∈ ({j : ℤ | j ≤ t} : Set ℤ),
        MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω i) inferInstance]
        (fun ω : ℤ → Bool ↦ ω j.1) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ {j : ℤ | j ≤ t}) ↦
        MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω i) inferInstance) j.1 j.2)
    exact (Measurable.of_discrete.comp hm).comap_le
  rw [hS] at hind; exact indep_of_indep_of_le hind le_rfl hT

/-- Joint non-vacuity witness in dimension `d = 2` on `(ℤ → Bool)` with i.i.d. fair coin flips,
verifying all hypotheses and obtaining strong stability, SLLN, and forward coupling for the
coupled 2-type Galton--Watson process with nonzero immigration. -/
theorem exists_nonvacuous_gwi_dim2 :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    IsProbabilityMeasure μ ∧
      IsTwoSidedErgodicProcess gwiWitnessDrive2D μ ∧
      (∀ t : ℤ, Measurable (gwiWitnessDrive2D t)) ∧
      (∀ (j : ℕ) (i : Fin 2),
        HasSameCondLaw (fun ω ↦ (gwiWitnessDrive2D 1 ω).1 j i)
          (fun ω ↦ (gwiWitnessDrive2D 1 ω).1 0 i) (pastFiltration gwiWitnessDrive2D 0) μ) ∧
      (∀ i : Fin 2,
        Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean 2 ((gwiWitnessDrive2D 1 ω).1 0 i))) μ) ∧
      Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean 2 (gwiWitnessDrive2D 1 ω).2)) μ ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, lpNorm 1 (gwiCondMean gwiWitnessDrive2D μ i ω) ≤ (1 / 2 : ℝ)) ∧
      (∀ ω, (gwiWitnessDrive2D 1 ω).2 ≠ 0) ∧
      IsStronglyStable gwiLatStep gwiWitnessDrive2D μ ∧
      SatisfiesSLLNMap (fun x : NatOrthant 2 ↦ x.1.1) gwiLatStep gwiWitnessDrive2D μ ∧
      (∃ VStar : (ℤ → Bool) → (Fin 2 → ℕ),
        Measurable VStar ∧
        IsErgodicProcess (forwardIterRand gwiStep gwiWitnessDrive2D VStar) μ ∧
        (∀ V : (ℤ → Bool) → (Fin 2 → ℕ), Measurable V →
          IsForwardCoupled (forwardIterRand gwiStep gwiWitnessDrive2D V)
            (forwardIterRand gwiStep gwiWitnessDrive2D VStar) μ) ∧
        Integrable (fun ω ↦ natVecToEuclidean 2 (VStar ω)) μ ∧
        ∀ v : Fin 2 → ℕ, ∀ᵐ ω ∂μ,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
            ∑ i ∈ Finset.Icc 1 n,
              natVecToEuclidean 2 (forwardIter gwiStep gwiWitnessDrive2D v i ω))
            atTop (𝓝 (∫ ω', natVecToEuclidean 2 (VStar ω') ∂μ))) := by
  intro μ
  have hZ_erg : IsTwoSidedErgodicProcess gwiWitnessDrive2D μ :=
    isTwoSidedErgodicProcess_coinFlip.comp_measurable Measurable.of_discrete
  have hZ_meas : ∀ t : ℤ, Measurable (gwiWitnessDrive2D t) := fun t ↦
    Measurable.of_discrete.comp (measurable_pi_apply t)
  have hSameLaw : ∀ (j : ℕ) (i : Fin 2),
      HasSameCondLaw (fun ω ↦ (gwiWitnessDrive2D 1 ω).1 j i)
        (fun ω ↦ (gwiWitnessDrive2D 1 ω).1 0 i) (pastFiltration gwiWitnessDrive2D 0) μ := by
    intro j i
    rw [hasSameCondLaw_iff]
    intro s _
    exact .rfl
  have hA_int : ∀ i : Fin 2,
      Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean 2 ((gwiWitnessDrive2D 1 ω).1 0 i))) μ :=
    fun i ↦ Integrable.of_bound
      ((measurable_lpNorm le_rfl).comp ((measurable_natVecToEuclidean 2).comp
        (measurable_offspring_coord hZ_meas 1 0 i))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _), lpNorm_one, Fin.sum_univ_two]
        cases h : ω 1 <;> fin_cases i <;> simp [gwiWitnessDrive2D_def, gwiWitnessBoolDrive_def, h])
  have hB_int : Integrable (fun ω ↦ lpNorm 1 (natVecToEuclidean 2 (gwiWitnessDrive2D 1 ω).2)) μ :=
    Integrable.of_bound
      ((measurable_lpNorm le_rfl).comp ((measurable_natVecToEuclidean 2).comp
        (measurable_immig_coord hZ_meas 1))).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _), lpNorm_one, Fin.sum_univ_two]
        cases h : ω 1 <;> simp [gwiWitnessDrive2D_def, gwiWitnessBoolDrive_def, h])
  have hMean : ∀ i : Fin 2, ∀ᵐ ω ∂μ,
      lpNorm 1 (gwiCondMean gwiWitnessDrive2D μ i ω) ≤ (1 / 2 : ℝ) := fun i ↦ by
    have hindep_coord : iIndepFun (fun t (ω : ℤ → Bool) ↦ ω t) μ :=
      iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
    have hind := indep_comap_eval_pastFiltration 0 hindep_coord (fun _ b ↦ gwiWitnessBoolDrive b)
    have hsub : MeasurableSpace.comap (fun ω : ℤ → Bool ↦ (gwiWitnessDrive2D 1 ω).1 0 i)
        inferInstance ≤
        MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω (0 + 1)) inferInstance := by
      have hm1 : Measurable[MeasurableSpace.comap (fun ω : ℤ → Bool ↦ ω (0 + 1)) inferInstance]
          (fun ω : ℤ → Bool ↦ ω 1) := by
        simpa only [zero_add] using Measurable.of_comap_le le_rfl
      exact (Measurable.of_discrete (f := fun b : Bool ↦ (gwiWitnessBoolDrive b).1 0 i)).comp hm1
        |>.comap_le
    have hind_i := indep_of_indep_of_le hind hsub le_rfl
    have heq_int := gwiCondMean_eq_integral_of_indep hZ_meas i hind_i
    have hmap1 : μ.map (fun ω : ℤ → Bool ↦ ω 1) = uniformBoolMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ uniformBoolMeasure) 1
    let g_i : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ natVecToEuclidean 2 ((gwiWitnessBoolDrive b).1 0 i)
    have hint_val : ∫ ω, natVecToEuclidean 2 ((gwiWitnessDrive2D 1 ω).1 0 i) ∂μ =
        (1 / 2 : ℝ) • (g_i true + g_i false) := by
      have hm : ∫ ω, g_i (ω 1) ∂μ = ∫ b, g_i b ∂(μ.map (fun ω : ℤ → Bool ↦ ω 1)) :=
        (integral_map (measurable_pi_apply 1).aemeasurable
          (Measurable.of_discrete (f := g_i)).aestronglyMeasurable).symm
      change ∫ ω, g_i (ω 1) ∂μ = _
      rw [hm, hmap1, integral_fintype (Integrable.of_finite)]
      simp only [Fintype.sum_bool, measureReal_uniformBoolMeasure_singleton]
      norm_num [smul_add, add_smul]
    have hnorm_val : lpNorm 1 ((1 / 2 : ℝ) • (g_i true + g_i false)) = (1 / 2 : ℝ) := by
      rw [lpNorm_smul (p := 1) le_rfl, abs_of_nonneg (by norm_num), lpNorm_one, Fin.sum_univ_two]
      fin_cases i <;> simp [g_i, gwiWitnessBoolDrive_def]
    filter_upwards [heq_int] with ω hω
    rw [hω, hint_val, hnorm_val]
  have hB_nz : ∀ ω, (gwiWitnessDrive2D 1 ω).2 ≠ 0 := fun ω h ↦ by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    cases hb : ω 1 <;> simp [gwiWitnessDrive2D_def, gwiWitnessBoolDrive_def, hb] at h0 h1
  obtain ⟨hstab, hslln⟩ :=
    gwi_isStronglyStable_and_slln hZ_erg hZ_meas hSameLaw hA_int hB_int (by norm_num) hMean
  have hfc := gwi_isForwardCoupled hZ_erg hZ_meas hSameLaw hA_int hB_int (by norm_num) hMean
  exact ⟨inferInstance, hZ_erg, hZ_meas, hSameLaw, hA_int, hB_int, hMean, hB_nz, hstab, hslln, hfc⟩

end Dim2NonVacuityWitness

end Papers.arxiv_2304_04657
