module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdalmoaty, Jared Miller, Mingzhou
   Yin, Roy S. Smith, "Frequency-Domain Identification of Discrete-Time Systems using
   Sum-of-Rational Optimization", arXiv:2312.15722 (v1), https://arxiv.org/abs/2312.15722v1, DOI:
   https://doi.org/10.3929/ethz-b-000646581. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15722.Defs

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Measure Linear Program Relaxation for Sum-of-Rational System Identification

This module develops the denominator sign properties, objective nonnegativity, repaired measure LP
lower bounds on `K_0`, measure LP equivalence on the stabilized locus `K_s`, and equivalence with
the single-measure Bugarin–Henrion–Lasserre formulation (`arXiv:2312.15722v1`), proved under
standard Lean axioms.

## Main declarations

- **Denominator signs and objective nonnegativity**: `lem_qPoly_nonneg_K0`, `sysidRatOpt_nonneg`,
  `sysidOptEReal_nonneg`, `sysidRatOptEReal_nonneg`, `cor_sysidOpt_nonneg`,
  `KsSet_subset_regularLocus`, `lem_qPoly_pos_Ks`, `sysidOpt_Ks_eq_sysidRatOpt_Ks`,
  `sysidOptEReal_Ks_eq_sysidRatOptEReal_Ks`.
- **Measure LP boundedness and repaired `K_0` lower bounds**: `bddBelow_sysidMeasLP`,
  `sysidMeasLP_nonneg`, `sysidMeasLPEReal_nonneg`,
  `sysidMeasLPEReal_K0_le_optEReal_regularLocus`, `sysidMeasLP_K0_le_eval_regularLocus`,
  `sysidMeasLP_K0_le_opt_regularLocus`, `sysidMeasLP_K0_le_opt_of_minimizer_regularLocus`.
- **Measure LP equivalence on `K_s`**: `sysidMeasLPEReal_Ks_eq_optEReal`,
  `sysidMeasLPEReal_Ks_eq_optEReal_of_assumption1`, `sysidMeasLP_Ks_eq_opt`,
  `sysidMeasLP_Ks_eq_opt_of_assumption1`.
- **Single-measure LP equivalence**: `IsSingleMeasFeasible`, `sysidSingleMeasObj`,
  `sysidSingleMeasLP`, `sysidSingleMeasLPEReal`, `bddBelow_sysidSingleMeasLP`,
  `sysidSingleMeasLP_nonneg`, `isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_Ks`,
  `exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_Ks`,
  `sysidSingleMeasLPEReal_eq_sysidMeasLPEReal_Ks`, `sysidSingleMeasLPEReal_eq_sysidOptEReal_Ks`,
  `sysidSingleMeasLP_eq_sysidMeasLP_Ks`, `sysidSingleMeasLP_eq_sysidOpt_Ks`.

## Source correspondence

Corresponds to `arXiv:2312.15722v1`:
- `sections/rational_sysid.tex`:
  - `\label{lem:nonneg_unstab}`: `lem_qPoly_nonneg_K0`.
  - Corollary (`rational_sysid.tex:129-132`): `sysidRatOpt_nonneg`, `sysidOptEReal_nonneg`,
    `sysidRatOptEReal_nonneg`, `cor_sysidOpt_nonneg`.
  - `\label{lem:q_pos_stab}`: `KsSet_subset_regularLocus`, `lem_qPoly_pos_Ks`,
    `sysidOpt_Ks_eq_sysidRatOpt_Ks`.
  - `\eqref{eq:rational_meas_sparse}`: `bddBelow_sysidMeasLP`, `sysidMeasLP_nonneg`,
    `sysidMeasLPEReal_nonneg`.
  - Repaired `\label{thm:meas_lower_bound}` (`rational_sysid.tex:171-202`):
    `sysidMeasLPEReal_K0_le_optEReal_regularLocus`, `sysidMeasLP_K0_le_eval_regularLocus`,
    `sysidMeasLP_K0_le_opt_regularLocus`, `sysidMeasLP_K0_le_opt_of_minimizer_regularLocus`.
  - Equivalence over `\K_s` (`rational_sysid.tex:205-210`): `sysidMeasLPEReal_Ks_eq_optEReal`,
    `sysidMeasLP_Ks_eq_opt`.
- `sections/prelim_sos_rat.tex`:
  - `\eqref{eq:sum_of_rational_meas}`, `\eqref{eq:abscont}`,
    `\eqref{eq:sum_of_rational_meas_abscont}` (`prelim_sos_rat.tex:11-37`):
    `IsSingleMeasFeasible`, `sysidSingleMeasObj`, `sysidSingleMeasLP`,
    `sysidSingleMeasLPEReal`, `sysidSingleMeasLP_eq_sysidMeasLP_Ks`,
    `sysidSingleMeasLP_eq_sysidOpt_Ks`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the source-paper discrepancy in the
unguarded `\label{thm:meas_lower_bound}` statement (`sections/rational_sysid.tex:171-202`), which
requires restricting the upper bound to points in `regularLocus` (or assuming the minimizer on
`K_0` lies in `regularLocus`).
-/

public section

namespace Papers.arxiv_2312_15722

open Complex MvPolynomial MeasureTheory Optimization.SumOfSquares
open scoped Matrix

/-! ### 1. Denominator signs and objective nonnegativity -/

/-- Every denominator polynomial `q_f(a)` is nonnegative on `K_0`. -/
theorem lem_qPoly_nonneg_K0 {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
    ∀ x ∈ K0Set Gset, ∀ f : Fin N_f, 0 ≤ MvPolynomial.eval x (qPoly n (ω f)) :=
  fun x _ f ↦ eval_qPoly_nonneg x (ω f)

private lemma sumOfRatiosEval_pPoly_qPoly_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (x : Fin n ⊕ Fin n → ℝ) :
    0 ≤ sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) x := by
  rw [sumOfRatiosEval_apply]
  exact Finset.sum_nonneg fun f _ ↦
    div_nonneg (eval_pPoly_nonneg x (ω f) (G f) (W f)) (eval_qPoly_nonneg x (ω f))

/-- Real-valued sum-of-ratios objective `sysidRatOpt` is nonnegative on every set `K`. -/
theorem sysidRatOpt_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidRatOpt ω G W K := by
  rw [sysidRatOpt_def, sumOfRatiosOpt_def]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · exact le_csInf (hKne.image _) fun _ ⟨x, _, hv⟩ ↦
      hv ▸ sumOfRatiosEval_pPoly_qPoly_nonneg ω G W x

/-- Extended-real identification objective `sysidOptEReal` is nonnegative on every set `K`. -/
theorem sysidOptEReal_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidOptEReal ω G W K := by
  rw [sysidOptEReal_def]
  exact le_iInf₂ fun x _ ↦ EReal.coe_nonneg.mpr (weightedFreqMSE_nonneg ω G W _ _)

/-- Extended-real sum-of-ratios objective `sysidRatOptEReal` is nonnegative on every set `K`. -/
theorem sysidRatOptEReal_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidRatOptEReal ω G W K := by
  rw [sysidRatOptEReal_def, sumOfRatiosOptEReal_def]
  exact le_iInf₂ fun x _ ↦ EReal.coe_nonneg.mpr (sumOfRatiosEval_pPoly_qPoly_nonneg ω G W x)

/-- All four primal optimization objectives (`sysidOpt`, `sysidOptEReal`, `sysidRatOpt`, and
`sysidRatOptEReal`) are nonnegative over every feasible set `K`. -/
theorem cor_sysidOpt_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    0 ≤ sysidOpt ω G W K ∧ 0 ≤ sysidOptEReal ω G W K ∧
      0 ≤ sysidRatOpt ω G W K ∧ 0 ≤ sysidRatOptEReal ω G W K :=
  ⟨sysidOpt_nonneg ω G W K, sysidOptEReal_nonneg ω G W K,
    sysidRatOpt_nonneg ω G W K, sysidRatOptEReal_nonneg ω G W K⟩

/-- For any positive stability margin `0 < δ`, the stabilized set `KsSet Gset δ` lies inside
`regularLocus n N_f ω`, so `1 + A(e^{-I ω_f}) ≠ 0` at every frequency `ω_f`. -/
theorem KsSet_subset_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    KsSet Gset δ ⊆ regularLocus n N_f ω := by
  intro x hx
  rw [mem_regularLocus_iff]
  intro f
  have hmargin :
      (Polynomial.schurCohnMatrix n (aPart x) -
        δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    mem_schurStableMargin_iff.mp (mem_KsSet_iff.mp hx).2
  have hz : ‖Complex.exp (-Complex.I * ω f)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hne := Polynomial.ne_zero_unitCircle_of_posSemidef_schurCohnMatrix_sub hδ hmargin hz
  rw [denPolyVal_exp_eq_aeval_antiRecip (aPart x) (ω f), Polynomial.aeval_schurCohnAntiRecipPoly]
  simp only [Complex.coe_algebraMap]
  exact hne

/-- For any positive stability margin `0 < δ`, every denominator polynomial `q_f(a)` is strictly
positive on `KsSet Gset δ`. -/
theorem lem_qPoly_pos_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ KsSet Gset δ, ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)) :=
  fun x hx f ↦
    (eval_qPoly_pos_iff x (ω f)).mpr
      (mem_regularLocus_iff.mp (KsSet_subset_regularLocus ω Gset hδ hx) f)

/-- Over `KsSet Gset δ` (`0 < δ`), `sysidOpt` coincides with `sysidRatOpt`. -/
theorem sysidOpt_Ks_eq_sysidRatOpt_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    sysidOpt ω G W (KsSet Gset δ) = sysidRatOpt ω G W (KsSet Gset δ) :=
  sysidOpt_eq_sysidRatOpt_of_subset_regularLocus ω G W (KsSet_subset_regularLocus ω Gset hδ)

/-- Over `KsSet Gset δ` (`0 < δ`), `sysidOptEReal` coincides with `sysidRatOptEReal`. -/
theorem sysidOptEReal_Ks_eq_sysidRatOptEReal_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    sysidOptEReal ω G W (KsSet Gset δ) = sysidRatOptEReal ω G W (KsSet Gset δ) :=
  sysidOptEReal_eq_sysidRatOptEReal_of_subset_regularLocus ω G W
    (KsSet_subset_regularLocus ω Gset hδ)

/-! ### 2. Measure LP boundedness, repaired `K_0` lower bounds, and `K_s` equivalence -/

private lemma sumOfRatiosMeasObj_pPoly_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ)) :
    0 ≤ sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν := by
  rw [sumOfRatiosMeasObj_apply]
  exact Finset.sum_nonneg fun f _ ↦
    MeasureTheory.integral_nonneg fun x ↦ eval_pPoly_nonneg x (ω f) (G f) (W f)

/-- Unconditional boundedness below of the measure LP objective set for any `K` (since each
`p_f` is globally nonnegative). -/
theorem bddBelow_sysidMeasLP {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    BddBelow {v | ∃ μ ν,
      IsSumOfRatiosMeasFeasible K (fun f ↦ qPoly n (ω f)) μ ν ∧
      v = sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν} :=
  ⟨0, fun _ ⟨_, ν, _, hv⟩ ↦ hv ▸ sumOfRatiosMeasObj_pPoly_nonneg ω G W ν⟩

/-- Unconditional nonnegativity of the real-valued measure LP relaxation `sysidMeasLP`. -/
theorem sysidMeasLP_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidMeasLP ω G W K := by
  rw [sysidMeasLP_def, sumOfRatiosMeasLP_def]
  set S : Set ℝ := {v | ∃ μ ν,
    IsSumOfRatiosMeasFeasible K (fun f ↦ qPoly n (ω f)) μ ν ∧
      v = sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν}
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  · exact le_csInf h_ne fun _ ⟨_, ν, _, hv⟩ ↦ hv ▸ sumOfRatiosMeasObj_pPoly_nonneg ω G W ν

/-- Unconditional nonnegativity of the extended-real measure LP relaxation `sysidMeasLPEReal`. -/
theorem sysidMeasLPEReal_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidMeasLPEReal ω G W K := by
  rw [sysidMeasLPEReal_def, sumOfRatiosMeasLPEReal_def]
  exact le_iInf fun _ ↦ le_iInf₂ fun ν _ ↦
    EReal.coe_nonneg.mpr (sumOfRatiosMeasObj_pPoly_nonneg ω G W ν)

private lemma inter_regularLocus_eq_setOf_pos {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    K ∩ regularLocus n N_f ω =
      {x ∈ K | ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f))} := by
  ext x
  simp only [Set.mem_inter_iff, mem_regularLocus_iff, Set.mem_ofPred_eq, eval_qPoly_pos_iff]

/-- Extended-real lower bound over `K_0`: unconditionally, the measure LP over `K0Set Gset`
lower-bounds the extended-real identification infimum over `K0Set Gset ∩ regularLocus n N_f ω`. -/
theorem sysidMeasLPEReal_K0_le_optEReal_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) :
    sysidMeasLPEReal ω G W (K0Set Gset) ≤
      sysidOptEReal ω G W (K0Set Gset ∩ regularLocus n N_f ω) := by
  rw [sysidOptEReal_eq_sysidRatOptEReal_of_subset_regularLocus ω G W Set.inter_subset_right,
    sysidMeasLPEReal_def, sysidRatOptEReal_def, inter_regularLocus_eq_setOf_pos]
  exact sumOfRatiosMeasLPEReal_le_of_pos_point _ _ _

/-- Pointwise lower bound: at every pole-free parameter `x ∈ K0Set Gset ∩ regularLocus n N_f ω`,
`sysidMeasLP ω G W (K0Set Gset)` lower-bounds `weightedFreqMSE ω G W (aPart x) (bPart x)`. -/
theorem sysidMeasLP_K0_le_eval_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K0Set Gset ∩ regularLocus n N_f ω) :
    sysidMeasLP ω G W (K0Set Gset) ≤ weightedFreqMSE ω G W (aPart x) (bPart x) := by
  rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W (mem_regularLocus_iff.mp hx.2),
    sysidMeasLP_def]
  exact sumOfRatiosMeasLP_le_eval (bddBelow_sysidMeasLP ω G W (K0Set Gset)) hx.1
    fun f ↦ (eval_qPoly_pos_iff x (ω f)).mpr (mem_regularLocus_iff.mp hx.2 f)

/-- Real-valued lower bound over `K_0` restricted to the regular locus: under `Assumption2`
(ensuring `K0Set Gset ∩ regularLocus n N_f ω` is nonempty), `sysidMeasLP` over `K0Set Gset`
lower-bounds `sysidOpt` over `K0Set Gset ∩ regularLocus n N_f ω`. Only `Assumption2` is required
here since `bddBelow_sysidMeasLP` holds unconditionally. -/
theorem sysidMeasLP_K0_le_opt_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (h2 : Assumption2 Gset ω) :
    sysidMeasLP ω G W (K0Set Gset) ≤ sysidOpt ω G W (K0Set Gset ∩ regularLocus n N_f ω) := by
  rw [sysidOpt_def]
  exact le_csInf ((assumption2_iff.mp h2).image _) fun _ ⟨_, hx, hv⟩ ↦
    hv ▸ sysidMeasLP_K0_le_eval_regularLocus ω G W Gset hx

/-- Repaired lower bound over all of `K_0`: if `(aStar, bStar)` satisfies `Assumption1`, minimizes
`weightedFreqMSE` over `K0Set Gset`, and lies in `regularLocus n N_f ω`, then `sysidMeasLP`
lower-bounds `sysidOpt` over all of `K0Set Gset`. -/
theorem sysidMeasLP_K0_le_opt_of_minimizer_regularLocus {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    {aStar bStar : Fin n → ℝ} (h1 : Assumption1 Gset aStar bStar)
    (hmin : IsMinOn (fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x))
      (K0Set Gset) (mkParam aStar bStar))
    (hreg : mkParam aStar bStar ∈ regularLocus n N_f ω) :
    sysidMeasLP ω G W (K0Set Gset) ≤ sysidOpt ω G W (K0Set Gset) := by
  have hx0 : mkParam aStar bStar ∈ K0Set Gset := (assumption1_iff.mp h1).2.2
  have hopt : sysidOpt ω G W (K0Set Gset) =
      weightedFreqMSE ω G W (aPart (mkParam aStar bStar)) (bPart (mkParam aStar bStar)) :=
    le_antisymm (sysidOpt_le_eval ω G W hx0)
      (sysidOpt_def ω G W (K0Set Gset) ▸
        le_csInf (Set.Nonempty.image _ ⟨mkParam aStar bStar, hx0⟩)
          fun _ ⟨_, hy, hv⟩ ↦ hv ▸ hmin hy)
  exact hopt ▸ sysidMeasLP_K0_le_eval_regularLocus ω G W Gset ⟨hx0, hreg⟩

/-- Extended-real measure LP equivalence over `KsSet Gset δ`: for `0 < δ` and Archimedean
`Gset`, `sysidMeasLPEReal ω G W (KsSet Gset δ) = sysidOptEReal ω G W (KsSet Gset δ)`. -/
theorem sysidMeasLPEReal_Ks_eq_optEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule) :
    sysidMeasLPEReal ω G W (KsSet Gset δ) = sysidOptEReal ω G W (KsSet Gset δ) := by
  rw [sysidOptEReal_Ks_eq_sysidRatOptEReal_Ks ω G W Gset hδ, sysidMeasLPEReal_def,
    sysidRatOptEReal_def]
  exact sumOfRatiosMeasLPEReal_eq_optEReal (isCompact_KsSet hArch δ) (lem_qPoly_pos_Ks ω Gset hδ)

/-- Extended-real measure LP equivalence over `KsSet Gset δ` packaged with `Assumption1`. -/
theorem sysidMeasLPEReal_Ks_eq_optEReal_of_assumption1 {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {aStar bStar : Fin n → ℝ} (h1 : Assumption1 Gset aStar bStar) :
    sysidMeasLPEReal ω G W (KsSet Gset δ) = sysidOptEReal ω G W (KsSet Gset δ) :=
  sysidMeasLPEReal_Ks_eq_optEReal ω G W Gset hδ (assumption1_iff.mp h1).2.1

/-- Real-valued measure LP equivalence over `KsSet Gset δ`: for `0 < δ`, Archimedean `Gset`, and
nonempty `KsSet Gset δ`, `sysidMeasLP ω G W (KsSet Gset δ) = sysidOpt ω G W (KsSet Gset δ)`. -/
theorem sysidMeasLP_Ks_eq_opt {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    (hKne : (KsSet Gset δ).Nonempty) :
    sysidMeasLP ω G W (KsSet Gset δ) = sysidOpt ω G W (KsSet Gset δ) := by
  rw [sysidOpt_Ks_eq_sysidRatOpt_Ks ω G W Gset hδ, sysidMeasLP_def, sysidRatOpt_def]
  exact sumOfRatiosMeasLP_eq_opt hKne (isCompact_KsSet hArch δ) (lem_qPoly_pos_Ks ω Gset hδ)

/-- Real-valued measure LP equivalence over `KsSet Gset δ` packaged with `Assumption1` and
nonemptiness of `KsSet Gset δ`. -/
theorem sysidMeasLP_Ks_eq_opt_of_assumption1 {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {aStar bStar : Fin n → ℝ} (h1 : Assumption1 Gset aStar bStar)
    (hKne : (KsSet Gset δ).Nonempty) :
    sysidMeasLP ω G W (KsSet Gset δ) = sysidOpt ω G W (KsSet Gset δ) :=
  sysidMeasLP_Ks_eq_opt ω G W Gset hδ (assumption1_iff.mp h1).2.1 hKne

/-! ### 3. Single-measure Bugarin–Henrion–Lasserre LP equivalence -/

/-- Feasibility of the single-measure LP relaxation: `μ` is a probability measure supported on `K`
for which all multivariate polynomials and all frequency-residual ratios `p_f / q_f` are
`μ`-integrable. -/
def IsSingleMeasFeasible {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) (μ : Measure (Fin n ⊕ Fin n → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ = 1 ∧
    (∀ r : MvPolynomial (Fin n ⊕ Fin n) ℝ, Integrable (fun x ↦ MvPolynomial.eval x r) μ) ∧
    (∀ f : Fin N_f, Integrable (fun x ↦
      MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
        MvPolynomial.eval x (qPoly n (ω f))) μ)

/-- Definitional formula for `IsSingleMeasFeasible`. -/
theorem isSingleMeasFeasible_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) (μ : Measure (Fin n ⊕ Fin n → ℝ)) :
    IsSingleMeasFeasible ω G W K μ = (IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ = 1 ∧
      (∀ r : MvPolynomial (Fin n ⊕ Fin n) ℝ, Integrable (fun x ↦ MvPolynomial.eval x r) μ) ∧
      (∀ f : Fin N_f, Integrable (fun x ↦
        MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
          MvPolynomial.eval x (qPoly n (ω f))) μ)) := by
  rfl

/-- Characterization of `IsSingleMeasFeasible`. -/
@[simp, grind =] theorem isSingleMeasFeasible_iff {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)}
    {μ : Measure (Fin n ⊕ Fin n → ℝ)} :
    IsSingleMeasFeasible ω G W K μ ↔ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ = 1 ∧
      (∀ r : MvPolynomial (Fin n ⊕ Fin n) ℝ, Integrable (fun x ↦ MvPolynomial.eval x r) μ) ∧
      (∀ f : Fin N_f, Integrable (fun x ↦
        MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
          MvPolynomial.eval x (qPoly n (ω f))) μ) := by
  rfl

/-- Objective `∑ f, ∫ (p_f / q_f) ∂μ` of the single-measure LP relaxation. -/
noncomputable def sysidSingleMeasObj {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (μ : Measure (Fin n ⊕ Fin n → ℝ)) : ℝ :=
  ∑ f : Fin N_f, ∫ x,
    MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
      MvPolynomial.eval x (qPoly n (ω f)) ∂μ

/-- Definitional formula for `sysidSingleMeasObj`. -/
theorem sysidSingleMeasObj_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ) :
    sysidSingleMeasObj (n := n) ω G W = fun μ ↦ ∑ f : Fin N_f, ∫ x,
      MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
        MvPolynomial.eval x (qPoly n (ω f)) ∂μ := by
  rfl

/-- Evaluation formula for `sysidSingleMeasObj`. -/
@[simp, grind =] theorem sysidSingleMeasObj_apply {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (μ : Measure (Fin n ⊕ Fin n → ℝ)) :
    sysidSingleMeasObj (n := n) ω G W μ = ∑ f : Fin N_f, ∫ x,
      MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
        MvPolynomial.eval x (qPoly n (ω f)) ∂μ := by
  rfl

/-- Nonnegativity of `sysidSingleMeasObj` for every measure `μ`. -/
theorem sysidSingleMeasObj_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (μ : Measure (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidSingleMeasObj (n := n) ω G W μ := by
  rw [sysidSingleMeasObj_apply]
  exact Finset.sum_nonneg fun f _ ↦ MeasureTheory.integral_nonneg fun x ↦
    div_nonneg (eval_pPoly_nonneg x (ω f) (G f) (W f)) (eval_qPoly_nonneg x (ω f))

/-- Any point `x ∈ K` induces a Dirac feasible measure for `IsSingleMeasFeasible`. -/
theorem isSingleMeasFeasible_dirac {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    {K : Set (Fin n ⊕ Fin n → ℝ)} {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
    IsSingleMeasFeasible ω G W K (Measure.dirac x) :=
  isSingleMeasFeasible_iff.mpr
    ⟨inferInstance, by simp [Measure.dirac_apply, hx], Measure.dirac_apply_of_mem (Set.mem_univ x),
      fun _ ↦ integrable_dirac (by simp), fun _ ↦ integrable_dirac (by simp)⟩

/-- At a Dirac measure `Measure.dirac x`, `sysidSingleMeasObj` equals `sumOfRatiosEval`. -/
theorem sysidSingleMeasObj_dirac {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (x : Fin n ⊕ Fin n → ℝ) :
    sysidSingleMeasObj (n := n) ω G W (Measure.dirac x) =
      sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f)) (fun f ↦ qPoly n (ω f)) x := by
  simp [sysidSingleMeasObj_apply, sumOfRatiosEval_apply]

/-- When `IsSingleMeasFeasible` holds, `sysidSingleMeasObj` equals the single integral
`∫ x, sumOfRatiosEval ... x ∂μ`. -/
theorem sysidSingleMeasObj_eq_integral_sumOfRatiosEval {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)} {μ : Measure (Fin n ⊕ Fin n → ℝ)}
    (hfeas : IsSingleMeasFeasible ω G W K μ) :
    sysidSingleMeasObj (n := n) ω G W μ =
      ∫ x, sumOfRatiosEval (fun f ↦ pPoly n (ω f) (G f) (W f))
        (fun f ↦ qPoly n (ω f)) x ∂μ := by
  have hint := (isSingleMeasFeasible_iff.mp hfeas).2.2.2.2
  rw [sysidSingleMeasObj_apply, ← integral_finsetSum Finset.univ fun f _ ↦ hint f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sumOfRatiosEval_apply _ _ x).symm)

/-- When `IsSingleMeasFeasible` holds on `K ⊆ regularLocus n N_f ω`, `sysidSingleMeasObj` equals
the probability expectation `∫ x, weightedFreqMSE ω G W (aPart x) (bPart x) ∂μ`. -/
theorem sysidSingleMeasObj_eq_integral_weightedFreqMSE {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)} {μ : Measure (Fin n ⊕ Fin n → ℝ)}
    (hK : K ⊆ regularLocus n N_f ω) (hfeas : IsSingleMeasFeasible ω G W K μ) :
    sysidSingleMeasObj (n := n) ω G W μ =
      ∫ x, weightedFreqMSE ω G W (aPart x) (bPart x) ∂μ := by
  rw [sysidSingleMeasObj_eq_integral_sumOfRatiosEval hfeas]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (isSingleMeasFeasible_iff.mp hfeas).2.1] with x hx
  exact (weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω G W
    (mem_regularLocus_iff.mp (hK hx))).symm

/-- Real-valued single-measure LP relaxation over `K`. -/
noncomputable def sysidSingleMeasLP {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : ℝ :=
  sInf {v | ∃ μ, IsSingleMeasFeasible ω G W K μ ∧ v = sysidSingleMeasObj (n := n) ω G W μ}

/-- Definitional formula for `sysidSingleMeasLP`. -/
theorem sysidSingleMeasLP_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    sysidSingleMeasLP ω G W K = sInf {v | ∃ μ,
      IsSingleMeasFeasible ω G W K μ ∧ v = sysidSingleMeasObj (n := n) ω G W μ} := by
  rfl

/-- Unconditional boundedness below of the single-measure LP objective set. -/
theorem bddBelow_sysidSingleMeasLP {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    BddBelow {v | ∃ μ,
      IsSingleMeasFeasible ω G W K μ ∧ v = sysidSingleMeasObj (n := n) ω G W μ} :=
  ⟨0, fun _ ⟨μ, _, hv⟩ ↦ hv ▸ sysidSingleMeasObj_nonneg ω G W μ⟩

/-- Unconditional nonnegativity of `sysidSingleMeasLP`. -/
theorem sysidSingleMeasLP_nonneg {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : 0 ≤ sysidSingleMeasLP ω G W K := by
  rw [sysidSingleMeasLP_def]
  set S : Set ℝ := {v | ∃ μ,
    IsSingleMeasFeasible ω G W K μ ∧ v = sysidSingleMeasObj (n := n) ω G W μ}
  rcases S.eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  · exact le_csInf h_ne fun _ ⟨μ, _, hv⟩ ↦ hv ▸ sysidSingleMeasObj_nonneg ω G W μ

/-- Extended-real single-measure LP relaxation over `K` (`⊤` when infeasible). -/
noncomputable def sysidSingleMeasLPEReal {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) : EReal :=
  ⨅ (μ) (_ : IsSingleMeasFeasible ω G W K μ), (sysidSingleMeasObj (n := n) ω G W μ : EReal)

/-- Definitional formula for `sysidSingleMeasLPEReal`. -/
theorem sysidSingleMeasLPEReal_def {n N_f : ℕ} (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
    (K : Set (Fin n ⊕ Fin n → ℝ)) :
    sysidSingleMeasLPEReal ω G W K = ⨅ (μ) (_ : IsSingleMeasFeasible ω G W K μ),
      (sysidSingleMeasObj (n := n) ω G W μ : EReal) := by
  rfl

/-- Over `∅`, no probability measure is supported on `∅`, so `sysidSingleMeasLPEReal` is `⊤`. -/
@[simp] theorem sysidSingleMeasLPEReal_empty {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) : sysidSingleMeasLPEReal (n := n) ω G W ∅ = ⊤ := by
  rw [sysidSingleMeasLPEReal_def]
  refine iInf_eq_top.mpr fun μ ↦ iInf_eq_top.mpr fun hf ↦ ?_
  have hf' := isSingleMeasFeasible_iff.mp hf
  exact absurd ((by simpa using hf'.2.1 : μ Set.univ = 0).symm.trans hf'.2.2.1) zero_ne_one

/-- Any feasible `μ` upper-bounds `sysidSingleMeasLPEReal`. -/
theorem sysidSingleMeasLPEReal_le_obj {n N_f : ℕ} {ω : Fin N_f → ℝ} {G W : Fin N_f → ℂ}
    {K : Set (Fin n ⊕ Fin n → ℝ)} {μ : Measure (Fin n ⊕ Fin n → ℝ)}
    (hfeas : IsSingleMeasFeasible ω G W K μ) :
    sysidSingleMeasLPEReal ω G W K ≤ (sysidSingleMeasObj (n := n) ω G W μ : EReal) :=
  sysidSingleMeasLPEReal_def ω G W K ▸ iInf₂_le μ hfeas

private lemma integrable_div_of_isCompact_of_pos {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)))
    {μ : Measure (Fin n ⊕ Fin n → ℝ)} [IsFiniteMeasure μ] (hμKc : μ Kᶜ = 0) (f : Fin N_f) :
    Integrable (fun x ↦ MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
      MvPolynomial.eval x (qPoly n (ω f))) μ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [Measure.measure_univ_eq_zero.mp (by simpa using hμKc)]
  · have hcont : ContinuousOn (fun x ↦ |MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
        MvPolynomial.eval x (qPoly n (ω f))|) K :=
      ((MvPolynomial.continuous_eval (pPoly n (ω f) (G f) (W f))).continuousOn.div
        (MvPolynomial.continuous_eval (qPoly n (ω f))).continuousOn
        fun x hx ↦ (hq x hx f).ne').abs
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
    have hmeas : Measurable (fun x ↦ MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
        MvPolynomial.eval x (qPoly n (ω f))) :=
      (MvPolynomial.continuous_eval _).measurable.div (MvPolynomial.continuous_eval _).measurable
    exact (integrable_const M).mono' hmeas.aestronglyMeasurable
      ((ae_iff.mpr hμKc).mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hM ⟨x, hx, rfl⟩))

private lemma isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_of_isCompact {n N_f : ℕ}
    {ω : Fin N_f → ℝ} {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)))
    {μ : Measure (Fin n ⊕ Fin n → ℝ)} {ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible K (fun f ↦ qPoly n (ω f)) μ ν) :
    IsSingleMeasFeasible ω G W K μ ∧
      sysidSingleMeasObj (n := n) ω G W μ =
        sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨hfin, hμKc, hμ1, hIntμ, _, _⟩
  refine ⟨isSingleMeasFeasible_iff.mpr ⟨hfin, hμKc, hμ1, hIntμ, fun f ↦
    integrable_div_of_isCompact_of_pos hK hq hμKc f⟩, ?_⟩
  rw [sysidSingleMeasObj_apply, sumOfRatiosMeasObj_apply]
  exact Finset.sum_congr rfl fun f _ ↦
    (integral_eq_integral_div_of_isSumOfRatiosMeasFeasible
      (p := fun f ↦ pPoly n (ω f) (G f) (W f)) hK hq hfeas f).symm

private lemma exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_of_isCompact {n N_f : ℕ}
    {ω : Fin N_f → ℝ} {G W : Fin N_f → ℂ} {K : Set (Fin n ⊕ Fin n → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ f : Fin N_f, 0 < MvPolynomial.eval x (qPoly n (ω f)))
    {μ : Measure (Fin n ⊕ Fin n → ℝ)} (hfeas : IsSingleMeasFeasible ω G W K μ) :
    ∃ ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ),
      IsSumOfRatiosMeasFeasible K (fun f ↦ qPoly n (ω f)) μ ν ∧
      sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν =
        sysidSingleMeasObj (n := n) ω G W μ := by
  rcases isSingleMeasFeasible_iff.mp hfeas with ⟨hfin, hμKc, hμ1, hIntμ, _⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    absurd ((by simpa [h] using hμKc : μ Set.univ = 0).symm.trans hμ1) zero_ne_one
  have hbuild (f : Fin N_f) : ∃ ν_f : Measure (Fin n ⊕ Fin n → ℝ),
      (IsFiniteMeasure ν_f ∧ ν_f Kᶜ = 0 ∧
        ∀ r : MvPolynomial (Fin n ⊕ Fin n) ℝ, Integrable (fun x ↦ MvPolynomial.eval x r) ν_f) ∧
      (∀ α : (Fin n ⊕ Fin n) →₀ ℕ,
        (∫ x, MvPolynomial.eval x (monomial α 1 * qPoly n (ω f)) ∂ν_f) =
          ∫ x, MvPolynomial.eval x (monomial α 1) ∂μ) ∧
      (∫ x, MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) ∂ν_f) =
        ∫ x, MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
          MvPolynomial.eval x (qPoly n (ω f)) ∂μ := by
    obtain ⟨x₀, hx₀, hx₀_min⟩ :=
      hK.exists_isMinOn hKne (MvPolynomial.continuous_eval (qPoly n (ω f))).continuousOn
    set m : ℝ := MvPolynomial.eval x₀ (qPoly n (ω f))
    have hm : 0 < m := hq x₀ hx₀ f
    let g : (Fin n ⊕ Fin n → ℝ) → ℝ := fun x ↦ (max (MvPolynomial.eval x (qPoly n (ω f))) m)⁻¹
    have hg_cont : Continuous g :=
      Continuous.inv₀ ((MvPolynomial.continuous_eval (qPoly n (ω f))).max continuous_const)
        fun x ↦ (lt_of_lt_of_le hm (le_max_right _ _)).ne'
    have hg_nn (x : Fin n ⊕ Fin n → ℝ) : 0 ≤ g x := by dsimp [g]; positivity
    let w : (Fin n ⊕ Fin n → ℝ) → NNReal := fun x ↦ ⟨g x, hg_nn x⟩
    have hw_cont : Continuous w := Continuous.subtype_mk hg_cont hg_nn
    have hw_meas : Measurable w := hw_cont.measurable
    have hw_le (x : Fin n ⊕ Fin n → ℝ) : (w x : ℝ) ≤ m⁻¹ :=
      inv_anti₀ hm (le_max_right _ _)
    have hw_eq {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K) :
        (w x : ℝ) = (MvPolynomial.eval x (qPoly n (ω f)))⁻¹ := by
      change g x = _
      dsimp only [g]
      rw [max_eq_left (show m ≤ _ from hx₀_min hx)]
    let ν_f : Measure (Fin n ⊕ Fin n → ℝ) := μ.withDensity (fun x ↦ (w x : ENNReal))
    have hw_int : Integrable (fun x ↦ (w x : ℝ)) μ :=
      (integrable_const m⁻¹).mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact hw_le x)
    have hfin_ν : IsFiniteMeasure ν_f := by
      have h_eq : (fun x ↦ ENNReal.ofReal (w x : ℝ)) = fun x ↦ (w x : ENNReal) := by
        ext x; exact ENNReal.ofReal_coe_nnreal
      have hf := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
      rwa [h_eq] at hf
    have hKc_meas : MeasurableSet Kᶜ := hK.isClosed.isOpen_compl.measurableSet
    have hνKc : ν_f Kᶜ = 0 := by
      simp only [ν_f, withDensity_apply _ hKc_meas, Measure.restrict_eq_zero.mpr hμKc,
        lintegral_zero_measure]
    have hInt_ν (r : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
        Integrable (fun x ↦ MvPolynomial.eval x r) ν_f := by
      rw [integrable_withDensity_iff_integrable_smul hw_meas]
      refine ((hIntμ r).norm.const_mul m⁻¹).mono'
        (hg_cont.mul (MvPolynomial.continuous_eval r)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [NNReal.smul_def, smul_eq_mul, norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg _)
    have haeμ : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hμKc
    have hmom (α : (Fin n ⊕ Fin n) →₀ ℕ) :
        (∫ x, MvPolynomial.eval x (monomial α 1 * qPoly n (ω f)) ∂ν_f) =
          ∫ x, MvPolynomial.eval x (monomial α 1) ∂μ := by
      rw [integral_withDensity_eq_integral_smul hw_meas]
      refine integral_congr_ae (haeμ.mono fun x hx ↦ ?_)
      simp only [NNReal.smul_def, smul_eq_mul, map_mul, hw_eq hx]
      have hqne := (hq x hx f).ne'
      field_simp
    have hobj : (∫ x, MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) ∂ν_f) =
        ∫ x, MvPolynomial.eval x (pPoly n (ω f) (G f) (W f)) /
          MvPolynomial.eval x (qPoly n (ω f)) ∂μ := by
      rw [integral_withDensity_eq_integral_smul hw_meas]
      refine integral_congr_ae (haeμ.mono fun x hx ↦ ?_)
      simp only [NNReal.smul_def, smul_eq_mul, hw_eq hx, div_eq_mul_inv, mul_comm]
    exact ⟨ν_f, ⟨hfin_ν, hνKc, hInt_ν⟩, hmom, hobj⟩
  choose ν hν hmom hobj using hbuild
  refine ⟨ν, isSumOfRatiosMeasFeasible_iff.mpr ⟨hfin, hμKc, hμ1, hIntμ, hν, fun α f ↦ hmom f α⟩, ?_⟩
  rw [sumOfRatiosMeasObj_apply, sysidSingleMeasObj_apply]
  exact Finset.sum_congr rfl fun f _ ↦ hobj f

/-- Forward bridge on `KsSet Gset δ`: every feasible pair `(μ, ν)` of the multi-measure LP
gives single-measure feasibility for `μ` with the same objective value. -/
theorem isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_Ks {n N_f : ℕ} {ω : Fin N_f → ℝ}
    {G W : Fin N_f → ℂ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    {μ : Measure (Fin n ⊕ Fin n → ℝ)} {ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible (KsSet Gset δ) (fun f ↦ qPoly n (ω f)) μ ν) :
    IsSingleMeasFeasible ω G W (KsSet Gset δ) μ ∧
      sysidSingleMeasObj (n := n) ω G W μ =
        sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν :=
  isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_of_isCompact
    (isCompact_KsSet hArch δ) (lem_qPoly_pos_Ks ω Gset hδ) hfeas

/-- Reverse bridge on `KsSet Gset δ`: every feasible probability measure `μ` of the
single-measure LP admits Radon–Nikodym measures `ν_f = (1 / q_f) μ` that are multi-measure LP
feasible with the same objective value. -/
theorem exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_Ks {n N_f : ℕ}
    {ω : Fin N_f → ℝ} {G W : Fin N_f → ℂ} {Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)}
    {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    {μ : Measure (Fin n ⊕ Fin n → ℝ)}
    (hfeas : IsSingleMeasFeasible ω G W (KsSet Gset δ) μ) :
    ∃ ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ),
      IsSumOfRatiosMeasFeasible (KsSet Gset δ) (fun f ↦ qPoly n (ω f)) μ ν ∧
      sumOfRatiosMeasObj (fun f ↦ pPoly n (ω f) (G f) (W f)) ν =
        sysidSingleMeasObj (n := n) ω G W μ :=
  exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_of_isCompact
    (isCompact_KsSet hArch δ) (lem_qPoly_pos_Ks ω Gset hδ) hfeas

/-- Extended-real equivalence between the single-measure LP and the multi-measure LP on
`KsSet Gset δ`. -/
theorem sysidSingleMeasLPEReal_eq_sysidMeasLPEReal_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule) :
    sysidSingleMeasLPEReal ω G W (KsSet Gset δ) = sysidMeasLPEReal ω G W (KsSet Gset δ) := by
  rw [sysidSingleMeasLPEReal_def, sysidMeasLPEReal_def, sumOfRatiosMeasLPEReal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ ↦ le_iInf₂ fun ν hf ↦ ?_
    obtain ⟨hs, hobj⟩ := isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_Ks hδ hArch hf
    exact hobj ▸ iInf₂_le μ hs
  · refine le_iInf₂ fun μ hs ↦ ?_
    obtain ⟨ν, hf, hobj⟩ := exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_Ks hδ hArch hs
    exact hobj ▸ iInf_le_of_le μ (iInf₂_le ν hf)

/-- Extended-real equivalence between the single-measure LP and the original identification
problem on `KsSet Gset δ`. -/
theorem sysidSingleMeasLPEReal_eq_sysidOptEReal_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule) :
    sysidSingleMeasLPEReal ω G W (KsSet Gset δ) = sysidOptEReal ω G W (KsSet Gset δ) :=
  (sysidSingleMeasLPEReal_eq_sysidMeasLPEReal_Ks ω G W Gset hδ hArch).trans
    (sysidMeasLPEReal_Ks_eq_optEReal ω G W Gset hδ hArch)

/-- Real-valued equivalence between the single-measure LP and the multi-measure LP on
`KsSet Gset δ`. -/
theorem sysidSingleMeasLP_eq_sysidMeasLP_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule) :
    sysidSingleMeasLP ω G W (KsSet Gset δ) = sysidMeasLP ω G W (KsSet Gset δ) := by
  rw [sysidSingleMeasLP_def, sysidMeasLP_def, sumOfRatiosMeasLP_def]
  congr 1
  ext v
  constructor
  · rintro ⟨μ, hs, hv⟩
    obtain ⟨ν, hf, hobj⟩ := exists_isSumOfRatiosMeasFeasible_of_isSingleMeasFeasible_Ks hδ hArch hs
    exact ⟨μ, ν, hf, hv.trans hobj.symm⟩
  · rintro ⟨μ, ν, hf, hv⟩
    obtain ⟨hs, hobj⟩ := isSingleMeasFeasible_of_isSumOfRatiosMeasFeasible_Ks hδ hArch hf
    exact ⟨μ, hs, hv.trans hobj.symm⟩

/-- Real-valued equivalence between the single-measure LP and the original identification problem
on `KsSet Gset δ`. -/
theorem sysidSingleMeasLP_eq_sysidOpt_Ks {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (G W : Fin N_f → ℂ) (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hArch : (AddSubmonoid.quadraticModuleClosure Gset).IsArchimedeanQuadraticModule)
    (hKne : (KsSet Gset δ).Nonempty) :
    sysidSingleMeasLP ω G W (KsSet Gset δ) = sysidOpt ω G W (KsSet Gset δ) :=
  (sysidSingleMeasLP_eq_sysidMeasLP_Ks ω G W Gset hδ hArch).trans
    (sysidMeasLP_Ks_eq_opt ω G W Gset hδ hArch hKne)

end Papers.arxiv_2312_15722
