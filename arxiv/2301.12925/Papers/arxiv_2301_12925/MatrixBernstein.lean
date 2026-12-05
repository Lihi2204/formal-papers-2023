module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2301_12925.Defs
public import Papers.arxiv_2301_12925.Lieb

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Tropp's Matrix Bernstein Inequality and Prefactor Note (`arXiv:2301.12925`)

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Tropp's Master MGF inequality** (`tropp_master_mgf_bound`), proved by induction on
   independent Hermitian summands via Lieb's concavity theorem (`lieb_concavity_integral`).
2. **Tropp's Matrix Bernstein inequality** (repairing the prefactor in `main.tex:726-739`):
   - One-sided maximum-eigenvalue tail bound with prefactor `d`
     (`matrix_bernstein_eigenvalue_tail`).
   - Two-sided operator-norm tail bound with sharp prefactor `2 d`
     (`matrix_bernstein_opNorm_tail`), plus its large-deviation (`t ≥ σ² / R`) and
     small-deviation (`t ≤ σ² / R`) specializations (`matrix_bernstein_opNorm_tail_large`,
     `matrix_bernstein_opNorm_tail_small`).
3. **Counterexample to the literal prefactor-`d` two-sided quote** (`main.tex:726-739`,
   `tropp_literal_two_sided_counterexample`): for `d = 1, n = 1, A_0 = ±1` symmetric Rademacher
   (`R = 1, σ² = 1, t = 1`), `P(‖A_0‖_∞ ≥ 1) = 1 > 1 · exp (-3 / 8)`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory ProbabilityTheory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators ENNReal

section MatrixBernstein

/-- A finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq

private theorem isHermitian_real_smul {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private theorem two_mul_three_pow_le_factorial_add_two (k : ℕ) :
    2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 3 ≤ k + 3 := by omega
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul h1 ih
      _ = (k + 3).factorial := rfl

private theorem real_exp_le_bernstein {x R θ : ℝ} (hθ : 0 ≤ θ) (hR : 0 ≤ R)
    (hθR : θ * R < 3) (hx : |x| ≤ R) :
    Real.exp (θ * x) ≤ 1 + θ * x + θ ^ 2 / (2 * (1 - θ * R / 3)) * x ^ 2 := by
  have hdenom : 0 < 1 - θ * R / 3 := by linarith
  have hseries : HasSum (fun k : ℕ ↦ (θ * x) ^ k / (k.factorial : ℝ)) (Real.exp (θ * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (θ * x))
  have hsplit : HasSum (fun k : ℕ ↦ (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp (θ * x) - (1 + θ * x)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hseries
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] using h2
  have hgeom : HasSum (fun k : ℕ ↦ (θ * x) ^ 2 / 2 * (θ * R / 3) ^ k)
      ((θ * x) ^ 2 / 2 * (1 - θ * R / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hle_term : ∀ k : ℕ,
      (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ (θ * x) ^ 2 / 2 * (θ * R / 3) ^ k := by
    intro k
    have hfac : (2 * 3 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial_add_two k
    have hfac_pos : (0 : ℝ) < (k + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow : |(θ * x) ^ (k + 2)| ≤ (θ * x) ^ 2 * (θ * R) ^ k := by
      rw [pow_add, mul_comm ((θ * x) ^ k), abs_mul, abs_pow, abs_pow, sq_abs]
      refine mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg (θ * x)) ?_ k) (sq_nonneg _)
      rw [abs_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left hx hθ
    calc (θ * x) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ |(θ * x) ^ (k + 2)| / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) hfac_pos.le
      _ ≤ ((θ * x) ^ 2 * (θ * R) ^ k) / (2 * 3 ^ k : ℝ) :=
          div_le_div₀ (by positivity) hpow (by positivity) hfac
      _ = (θ * x) ^ 2 / 2 * (θ * R / 3) ^ k := by rw [div_pow]; ring
  have hsum_le : Real.exp (θ * x) - (1 + θ * x) ≤ (θ * x) ^ 2 / 2 * (1 - θ * R / 3)⁻¹ :=
    hasSum_le hle_term hsplit hgeom
  have hrhs : (θ * x) ^ 2 / 2 * (1 - θ * R / 3)⁻¹ =
      θ ^ 2 / (2 * (1 - θ * R / 3)) * x ^ 2 := by
    field_simp [hdenom.ne']
  linarith

private theorem matrix_le_opNorm_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : ‖A‖ ≤ M) :
    (-(M : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ A ∧
      A ≤ (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hlo : (-(M : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) = cfc (fun _ ↦ -M) A := by
    rw [cfc_const_eq_smul_one hA, Complex.ofReal_neg]
  have hhi : (M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = cfc (fun _ ↦ M) A := by
    rw [cfc_const_eq_smul_one hA]
  constructor
  · rw [hlo]
    conv_rhs => rw [← cfc_id_eq_self hA]
    refine cfc_le_cfc_of_eigenvalues_le hA fun i ↦ ?_
    exact (abs_le.mp ((isHermitian_abs_eigenvalues_le_opNorm hA i).trans hM)).1
  · rw [hhi]
    conv_lhs => rw [← cfc_id_eq_self hA]
    refine cfc_le_cfc_of_eigenvalues_le hA fun i ↦ ?_
    exact (abs_le.mp ((isHermitian_abs_eigenvalues_le_opNorm hA i).trans hM)).2

private theorem matrix_exp_bounds_of_opNorm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {R θ : ℝ} (hθ : 0 ≤ θ) (hbound : ‖A‖ ≤ R) :
    exp (θ • A) ∈ posInterval (Fin d) (Real.exp (-(θ * R))) (Real.exp (θ * R)) := by
  have hθA : (θ • A).IsHermitian := isHermitian_real_smul hA θ
  have hnorm_θA : ‖θ • A‖ ≤ θ * R := by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left hbound hθ
  have heig : ∀ i, -(θ * R) ≤ hθA.eigenvalues i ∧ hθA.eigenvalues i ≤ θ * R := fun i ↦
    abs_le.mp ((isHermitian_abs_eigenvalues_le_opNorm hθA i).trans hnorm_θA)
  rw [mem_posInterval_iff, matrix_exp_eq_cfc_exp hθA]
  constructor
  · rw [← cfc_const_eq_smul_one hθA]
    exact cfc_le_cfc_of_eigenvalues_le hθA fun i ↦ Real.exp_le_exp.mpr (heig i).1
  · rw [← cfc_const_eq_smul_one hθA]
    exact cfc_le_cfc_of_eigenvalues_le hθA fun i ↦ Real.exp_le_exp.mpr (heig i).2

private theorem matrix_exp_le_bernstein {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {R θ : ℝ} (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hθR : θ * R < 3)
    (hbound : ‖A‖ ≤ R) :
    exp (θ • A) ≤
      (1 : Matrix (Fin d) (Fin d) ℂ) + θ • A +
        (θ ^ 2 / (2 * (1 - θ * R / 3))) • (A * A) := by
  let c : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
  have hθA : (θ • A).IsHermitian := isHermitian_real_smul hA θ
  have h1 : exp (θ • A) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) A := by
    have hsmul : θ • A = cfc (fun x : ℝ ↦ θ * x) A := by
      conv_lhs => rw [← cfc_id_eq_self hA]
      exact cfc_smul_eq_cfc hA θ id
    rw [matrix_exp_eq_cfc_exp hθA, hsmul, cfc_comp_eq_cfc hA]
  have h2 : (1 : Matrix (Fin d) (Fin d) ℂ) + θ • A + c • (A * A) =
      cfc (fun x : ℝ ↦ 1 + θ * x + c * x ^ 2) A := by
    have hone : (1 : Matrix (Fin d) (Fin d) ℂ) = cfc (fun _ ↦ (1 : ℝ)) A := by
      rw [cfc_const_eq_smul_one hA, Complex.ofReal_one, one_smul]
    have hlin : θ • A = cfc (fun x : ℝ ↦ θ * x) A := by
      conv_lhs => rw [← cfc_id_eq_self hA]
      exact cfc_smul_eq_cfc hA θ id
    have hsq : c • (A * A) = cfc (fun x : ℝ ↦ c * x ^ 2) A := by
      have haa : A * A = cfc (fun x : ℝ ↦ x ^ 2) A := by
        conv_lhs => rw [← cfc_id_eq_self hA]
        rw [cfc_mul_eq_cfc hA]
        congr 1; ext x; simp [sq]
      rw [haa, cfc_smul_eq_cfc hA]
    rw [hone, hlin, hsq, cfc_add_eq_cfc hA, cfc_add_eq_cfc hA]
  rw [h1, h2]
  exact cfc_le_cfc_of_eigenvalues_le hA fun i ↦
    real_exp_le_bernstein hθ hR hθR ((isHermitian_abs_eigenvalues_le_opNorm hA i).trans hbound)

private theorem opNorm_exp_smul_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {R θ : ℝ} (hθ : 0 ≤ θ) (hbound : ‖A‖ ≤ R) :
    ‖exp (θ • A)‖ ≤ Real.exp (θ * R) := by
  have hθA : (θ • A).IsHermitian := isHermitian_real_smul hA θ
  have hexp_h : (exp (θ • A)).IsHermitian := hθA.posDef_exp.isHermitian
  refine isHermitian_opNorm_le_of_abs_eigenvalues_le hexp_h (Real.exp_pos _).le fun j ↦ ?_
  rw [abs_of_pos (hθA.posDef_exp.eigenvalues_pos j)]
  let e : ℝ := hexp_h.eigenvalues j
  have hspec : e ∈ spectrum ℝ (exp (θ • A)) := hexp_h.eigenvalues_mem_spectrum_real j
  rw [matrix_exp_eq_cfc_exp hθA, hθA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.spectrum_star_right_conjugate] at hspec
  have hspecC : (e : ℂ) ∈ spectrum ℂ
      (diagonal ((RCLike.ofReal (K := ℂ)) ∘ Real.exp ∘ hθA.eigenvalues)) :=
    spectrum.of_algebraMap_mem ℂ hspec
  rw [spectrum_diagonal] at hspecC
  obtain ⟨m, hm⟩ := hspecC
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] at hm
  change e ≤ Real.exp (θ * R)
  rw [Complex.ofReal_injective hm.symm]
  refine Real.exp_le_exp.mpr ?_
  have hnorm_θA : ‖θ • A‖ ≤ θ * R := by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left hbound hθ
  exact (abs_le.mp ((isHermitian_abs_eigenvalues_le_opNorm hθA m).trans hnorm_θA)).2

/-- **Tropp's Master MGF inequality** for independent bounded Hermitian random matrices. -/
theorem tropp_master_mgf_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hHerm : ∀ i ω, (X i ω).IsHermitian) {R θ : ℝ} (hθ : 0 ≤ θ)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ R) :
    ∀ (s : Finset (Fin n)) (H : Matrix (Fin d) (Fin d) ℂ), H.IsHermitian →
      (∫ ω, (exp (H + ∑ i ∈ s, θ • X i ω)).trace.re ∂μ) ≤
        (exp (H + ∑ i ∈ s, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ))).trace.re := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := TauCeti.normedAlgebraRatOfReal
  have hcont_exp : Continuous (exp : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :=
    NormedSpace.exp_continuous (𝔸 := Matrix (Fin d) (Fin d) ℂ)
  have hcont_tr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.trace.re) := by
    refine Complex.continuous_re.comp ?_
    change Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ ∑ i, M i i)
    fun_prop
  let c₁ : ℝ := Real.exp (-(θ * R))
  let c₂ : ℝ := Real.exp (θ * R)
  have hc₁ : 0 < c₁ := Real.exp_pos _
  have hE_mem : ∀ i ω, exp (θ • X i ω) ∈ posInterval (Fin d) c₁ c₂ := fun i ω ↦
    matrix_exp_bounds_of_opNorm_le (hHerm i ω) hθ (hBound i ω)
  have hE_int : ∀ i, Integrable (fun ω ↦ exp (θ • X i ω)) μ := fun i ↦
    Integrable.of_bound
      (hcont_exp.measurable.comp ((hMeas i).const_smul θ)).aestronglyMeasurable
      c₂ (ae_of_all _ fun ω ↦ opNorm_exp_smul_le (hHerm i ω) hθ (hBound i ω))
  intro s
  induction s using Finset.induction with
  | empty =>
    intro H _
    simp [integral_const]
  | insert k s hks ih =>
    intro H hH
    let S : Ω → Matrix (Fin d) (Fin d) ℂ := fun ω ↦ ∑ i ∈ s, θ • X i ω
    have hS_meas : Measurable S :=
      Finset.measurable_sum s fun i _ ↦ (hMeas i).const_smul θ
    have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω ↦
      isHermitian_sum s (fun i ↦ θ • X i ω) fun i _ ↦ isHermitian_real_smul (hHerm i ω) θ
    have hIndep_SX : IndepFun S (X k) μ := by
      have hdisj : Disjoint s ({k} : Finset (Fin n)) := Finset.disjoint_singleton_right.mpr hks
      have h1 := hIndep.indepFun_finset s {k} hdisj hMeas
      let g₁ : (s → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ :=
        fun f ↦ ∑ i : s, θ • f i
      let kmem : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
      let g₂ : (({k} : Finset (Fin n)) → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ :=
        fun f ↦ f kmem
      have hg₁ : Measurable g₁ :=
        Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).const_smul θ
      have hg₂ : Measurable g₂ := measurable_pi_apply kmem
      have hcomp := h1.comp hg₁ hg₂
      have heq1 : (g₁ ∘ fun ω (i : s) ↦ X i.1 ω) = S := by
        funext ω
        simp only [Function.comp_apply, g₁, S, Finset.univ_eq_attach]
        exact Finset.sum_attach s fun i ↦ θ • X i ω
      have heq2 : (g₂ ∘ fun ω (i : ({k} : Finset (Fin n))) ↦ X i.1 ω) = X k := by
        funext ω; rfl
      rwa [heq1, heq2] at hcomp
    have hmap : μ.map (fun ω ↦ (S ω, X k ω)) = (μ.map S).prod (μ.map (X k)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable
        (hMeas k).aemeasurable).mp hIndep_SX
    have hprobS : IsProbabilityMeasure (μ.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr ‹_›
    have hprobX : IsProbabilityMeasure (μ.map (X k)) :=
      (Measure.isProbabilityMeasure_map_iff (hMeas k).aemeasurable).mpr ‹_›
    let F : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ → ℝ :=
      fun p ↦ (exp (H + p.1 + θ • p.2)).trace.re
    have hF_cont : Continuous F := by
      have hadd : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
          H + p.1 + θ • p.2) :=
        (continuous_const.add continuous_fst).add (continuous_snd.const_smul θ)
      exact hcont_tr.comp (hcont_exp.comp hadd)
    have hF_int : Integrable F ((μ.map S).prod (μ.map (X k))) := by
      rw [← hmap]
      rw [integrable_map_measure hF_cont.measurable.aestronglyMeasurable
        (hS_meas.prodMk (hMeas k)).aemeasurable]
      refine Integrable.of_bound
        (hF_cont.measurable.comp (hS_meas.prodMk (hMeas k))).aestronglyMeasurable
        ((d : ℝ) * Real.exp (‖H‖ + ((s.card : ℝ) + 1) * (θ * R)))
        (ae_of_all _ fun ω ↦ ?_)
      have htot : (H + S ω + θ • X k ω).IsHermitian :=
        (hH.add (hS_herm ω)).add (isHermitian_real_smul (hHerm k ω) θ)
      have hnorm : ‖H + S ω + θ • X k ω‖ ≤ ‖H‖ + ((s.card : ℝ) + 1) * (θ * R) := by
        have hS_norm : ‖S ω‖ ≤ (s.card : ℝ) * (θ * R) := by
          calc ‖∑ i ∈ s, θ • X i ω‖
              ≤ ∑ i ∈ s, ‖θ • X i ω‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ s, (θ * R) := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg hθ]
                exact mul_le_mul_of_nonneg_left (hBound i ω) hθ
            _ = (s.card : ℝ) * (θ * R) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hXk_norm : ‖θ • X k ω‖ ≤ θ * R := by
          rw [norm_smul, Real.norm_of_nonneg hθ]
          exact mul_le_mul_of_nonneg_left (hBound k ω) hθ
        calc ‖H + S ω + θ • X k ω‖
            ≤ ‖H + S ω‖ + ‖θ • X k ω‖ := norm_add_le _ _
          _ ≤ (‖H‖ + ‖S ω‖) + ‖θ • X k ω‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖H‖ + ((s.card : ℝ) + 1) * (θ * R) := by linarith
      have hF_nn : 0 ≤ F (S ω, X k ω) := by
        simp only [F, re_trace_exp_eq_sum_eigenvalues htot]
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      change ‖F (S ω, X k ω)‖ ≤ _
      rw [Real.norm_of_nonneg hF_nn]
      simp only [F, re_trace_exp_eq_sum_eigenvalues htot]
      calc ∑ i : Fin d, Real.exp (htot.eigenvalues i)
          ≤ ∑ _i : Fin d, Real.exp (‖H‖ + ((s.card : ℝ) + 1) * (θ * R)) :=
            Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
              ((le_abs_self _).trans ((isHermitian_abs_eigenvalues_le_opNorm htot i).trans hnorm))
        _ = (d : ℝ) * Real.exp (‖H‖ + ((s.card : ℝ) + 1) * (θ * R)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hstep_eq : (∫ ω, (exp (H + ∑ i ∈ insert k s, θ • X i ω)).trace.re ∂μ) =
        ∫ a, (∫ b, F (a, b) ∂(μ.map (X k))) ∂(μ.map S) := by
      have hsum_ins : ∀ ω, H + ∑ i ∈ insert k s, θ • X i ω = H + S ω + θ • X k ω := fun ω ↦ by
        rw [Finset.sum_insert hks]; abel
      simp_rw [hsum_ins]
      have h1 : (∫ ω, F (S ω, X k ω) ∂μ) = ∫ p, F p ∂(μ.map (fun ω ↦ (S ω, X k ω))) :=
        (integral_map (hS_meas.prodMk (hMeas k)).aemeasurable
          hF_cont.measurable.aestronglyMeasurable).symm
      rw [show (∫ ω, (exp (H + S ω + θ • X k ω)).trace.re ∂μ) = ∫ ω, F (S ω, X k ω) ∂μ from rfl,
        h1, hmap, integral_prod F hF_int]
    let Lk : Matrix (Fin d) (Fin d) ℂ := cfc Real.log (∫ ω, exp (θ • X k ω) ∂μ)
    have hEk_pd : (∫ ω, exp (θ • X k ω) ∂μ).PosDef := by
      have hlo := integral_matrix_le_integral (integrable_const _) (hE_int k)
        (ae_of_all _ fun ω ↦ (mem_posInterval_iff.mp (hE_mem k ω)).1)
      have hhi := integral_matrix_le_integral (hE_int k) (integrable_const _)
        (ae_of_all _ fun ω ↦ (mem_posInterval_iff.mp (hE_mem k ω)).2)
      simp only [integral_const, probReal_univ, one_smul] at hlo hhi
      exact posDef_of_mem_posInterval hc₁ (mem_posInterval_iff.mpr ⟨hlo, hhi⟩)
    have hLk_herm : Lk.IsHermitian := isHermitian_cfc hEk_pd.isHermitian Real.log
    have hinner : ∀ᵐ a ∂(μ.map S),
        (∫ b, F (a, b) ∂(μ.map (X k))) ≤ (exp ((H + Lk) + a)).trace.re := by
      have ha_herm : ∀ᵐ a ∂(μ.map S), a.IsHermitian := by
        rw [ae_map_iff hS_meas.aemeasurable]
        · exact ae_of_all _ hS_herm
        · have hcont_conj : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Mᴴ) :=
            continuous_pi fun i ↦ continuous_pi fun j ↦
              Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
          exact (isClosed_eq hcont_conj continuous_id).measurableSet
      filter_upwards [ha_herm] with a ha
      have hrew : (∫ b, F (a, b) ∂(μ.map (X k))) =
          ∫ ω, (exp ((H + a) + cfc Real.log (exp (θ • X k ω)))).trace.re ∂μ := by
        have hcont_b : Continuous (fun b : Matrix (Fin d) (Fin d) ℂ ↦ F (a, b)) :=
          hF_cont.comp (continuous_const.prodMk continuous_id)
        rw [integral_map (hMeas k).aemeasurable hcont_b.measurable.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hθX : (θ • X k ω).IsHermitian := isHermitian_real_smul (hHerm k ω) θ
        simp only [F, hθX.cfc_log_exp]
      rw [hrew]
      have hlieb := lieb_concavity_integral (hH.add ha) hc₁ (hE_int k) (ae_of_all _ (hE_mem k))
      have hcomm : (H + a) + Lk = (H + Lk) + a := by abel
      simpa only [Lk, hcomm] using hlieb
    have hint_lhs : Integrable (fun a ↦ ∫ b, F (a, b) ∂(μ.map (X k))) (μ.map S) :=
      hF_int.integral_prod_left
    have hint_rhs : Integrable (fun a ↦ (exp ((H + Lk) + a)).trace.re) (μ.map S) := by
      have hcont_rhs : Continuous (fun a : Matrix (Fin d) (Fin d) ℂ ↦
          (exp ((H + Lk) + a)).trace.re) :=
        hcont_tr.comp (hcont_exp.comp (continuous_const.add continuous_id))
      rw [integrable_map_measure hcont_rhs.measurable.aestronglyMeasurable hS_meas.aemeasurable]
      refine Integrable.of_bound (hcont_rhs.measurable.comp hS_meas).aestronglyMeasurable
        ((d : ℝ) * Real.exp (‖H + Lk‖ + (s.card : ℝ) * (θ * R))) (ae_of_all _ fun ω ↦ ?_)
      have htot : ((H + Lk) + S ω).IsHermitian := (hH.add hLk_herm).add (hS_herm ω)
      have hS_norm : ‖S ω‖ ≤ (s.card : ℝ) * (θ * R) := by
        calc ‖∑ i ∈ s, θ • X i ω‖
            ≤ ∑ i ∈ s, ‖θ • X i ω‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ s, (θ * R) := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg hθ]
              exact mul_le_mul_of_nonneg_left (hBound i ω) hθ
          _ = (s.card : ℝ) * (θ * R) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (exp ((H + Lk) + S ω)).trace.re := by
        rw [re_trace_exp_eq_sum_eigenvalues htot]
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      change ‖(exp ((H + Lk) + S ω)).trace.re‖ ≤ _
      rw [Real.norm_of_nonneg hnn, re_trace_exp_eq_sum_eigenvalues htot]
      calc ∑ i : Fin d, Real.exp (htot.eigenvalues i)
          ≤ ∑ _i : Fin d, Real.exp (‖H + Lk‖ + (s.card : ℝ) * (θ * R)) :=
            Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr <|
              (le_abs_self _).trans <|
                (isHermitian_abs_eigenvalues_le_opNorm htot i).trans <|
                  (norm_add_le _ _).trans (by linarith)
        _ = (d : ℝ) * Real.exp (‖H + Lk‖ + (s.card : ℝ) * (θ * R)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have houter := integral_mono_ae hint_lhs hint_rhs hinner
    have hmap_back : (∫ a, (exp ((H + Lk) + a)).trace.re ∂(μ.map S)) =
        ∫ ω, (exp ((H + Lk) + ∑ i ∈ s, θ • X i ω)).trace.re ∂μ := by
      have hcont_rhs : Continuous (fun a : Matrix (Fin d) (Fin d) ℂ ↦
          (exp ((H + Lk) + a)).trace.re) :=
        hcont_tr.comp (hcont_exp.comp (continuous_const.add continuous_id))
      exact integral_map hS_meas.aemeasurable hcont_rhs.measurable.aestronglyMeasurable
    have hIH := ih (H + Lk) (hH.add hLk_herm)
    calc (∫ ω, (exp (H + ∑ i ∈ insert k s, θ • X i ω)).trace.re ∂μ)
        = ∫ a, (∫ b, F (a, b) ∂(μ.map (X k))) ∂(μ.map S) := hstep_eq
      _ ≤ ∫ a, (exp ((H + Lk) + a)).trace.re ∂(μ.map S) := houter
      _ = ∫ ω, (exp ((H + Lk) + ∑ i ∈ s, θ • X i ω)).trace.re ∂μ := hmap_back
      _ ≤ (exp ((H + Lk) + ∑ i ∈ s, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ))).trace.re := hIH
      _ = (exp (H + ∑ i ∈ insert k s, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ))).trace.re := by
          rw [Finset.sum_insert hks]; congr 3; abel

/-- **Tropp's Matrix Bernstein inequality (one-sided maximum eigenvalue tail)**:
for independent zero-mean Hermitian matrices `X i` with `‖X i ω‖ ≤ R` and
`‖∑ i, E[X i * X i]‖ ≤ σSq`, the probability that some eigenvalue of `∑ i, X i` is at least `t`
is at most `d · exp (-(t² / 2) / (σSq + R * t / 3))`. -/
theorem matrix_bernstein_eigenvalue_tail {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hHerm : ∀ i ω, (X i ω).IsHermitian)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {R σSq t : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σSq) (ht : 0 ≤ t) (hden : 0 < σSq + R * t / 3)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ R)
    (hVar : ‖∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ‖ ≤ σSq) :
    μ.real {ω | ∃ j : Fin d,
        t ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} ≤
      (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + R * t / 3)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    by_cases hd : d = 0
    · subst hd
      have hempty : {ω : Ω | ∃ j : Fin 0,
          (0 : ℝ) ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} =
          ∅ := by ext ω; simp
      rw [hempty, measureReal_empty]; simp
    · have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h1
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hXsq_int : ∀ i, Integrable (fun ω ↦ X i ω * X i ω) μ := fun i ↦
    Integrable.of_bound ((hMeas i).mul (hMeas i)).aestronglyMeasurable (R ^ 2)
      (ae_of_all _ fun ω ↦ by
        calc ‖X i ω * X i ω‖ ≤ ‖X i ω‖ * ‖X i ω‖ := norm_mul_le _ _
          _ ≤ R * R := mul_le_mul (hBound i ω) (hBound i ω) (norm_nonneg _) hR
          _ = R ^ 2 := (sq R).symm)
  by_cases hσ0 : σSq = 0
  · subst hσ0
    have hV0 : ∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ = 0 :=
      norm_le_zero_iff.mp hVar
    have hae_zero : ∀ i : Fin n, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ by
      let trCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M.trace.re
            map_add' := fun A B ↦ by simp [Matrix.trace_add]
            map_smul' := fun r A ↦ by simp [Matrix.trace_smul, Complex.real_smul] }
      have htr_nn : ∀ k : Fin n, 0 ≤ (∫ ω, X k ω * X k ω ∂μ).trace.re := fun k ↦ by
        change 0 ≤ trCLM (∫ ω, X k ω * X k ω ∂μ)
        rw [← trCLM.integral_comp_comm (hXsq_int k)]
        refine integral_nonneg fun ω ↦ ?_
        change 0 ≤ (X k ω * X k ω).trace.re
        have hf : (X k ω * X k ω).trace.re = frobNorm (X k ω) ^ 2 := by
          rw [frobNorm_sq, (hHerm k ω).eq]
        rw [hf]; positivity
      have htr_sum : ∑ k : Fin n, (∫ ω, X k ω * X k ω ∂μ).trace.re = 0 := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, hV0, Matrix.trace_zero, Complex.zero_re]
      have htr_i : (∫ ω, X i ω * X i ω ∂μ).trace.re = 0 :=
        le_antisymm (by
          calc (∫ ω, X i ω * X i ω ∂μ).trace.re
              ≤ ∑ k : Fin n, (∫ ω, X k ω * X k ω ∂μ).trace.re :=
                Finset.single_le_sum (fun k _ ↦ htr_nn k) (Finset.mem_univ i)
            _ = 0 := htr_sum) (htr_nn i)
      have hint_frob : Integrable (fun ω ↦ frobNorm (X i ω) ^ 2) μ := by
        have hcomp := trCLM.integrable_comp (hXsq_int i)
        refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
        change (X i ω * X i ω).trace.re = frobNorm (X i ω) ^ 2
        rw [frobNorm_sq, (hHerm i ω).eq]
      have hzero_int : ∫ ω, frobNorm (X i ω) ^ 2 ∂μ = 0 := by
        have heq : (∫ ω, frobNorm (X i ω) ^ 2 ∂μ) = trCLM (∫ ω, X i ω * X i ω ∂μ) := by
          rw [← trCLM.integral_comp_comm (hXsq_int i)]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          change frobNorm (X i ω) ^ 2 = (X i ω * X i ω).trace.re
          rw [frobNorm_sq, (hHerm i ω).eq]
        rw [heq]; exact htr_i
      have hae_frob : ∀ᵐ ω ∂μ, frobNorm (X i ω) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint_frob).mp hzero_int
      filter_upwards [hae_frob] with ω hω
      have hf0 : frobNorm (X i ω) = 0 := sq_eq_zero_iff.mp hω
      have hnorm0 : ‖X i ω‖ = 0 :=
        le_antisymm ((opNorm_le_frobNorm (X i ω)).trans hf0.le) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm0
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = 0 := ae_all_iff.mpr hae_zero
    have hnull : μ {ω | ∃ j : Fin d,
        t ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_all)
      intro hall
      obtain ⟨j, hj⟩ := hω
      have hsum0 : ∑ i : Fin n, X i ω = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      let hS := isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)
      have heig0 : hS.eigenvalues j = 0 := by
        have hle := isHermitian_abs_eigenvalues_le_opNorm hS j
        have hnorm0 : ‖∑ i : Fin n, X i ω‖ = 0 := by rw [hsum0, norm_zero]
        have habs : |hS.eigenvalues j| ≤ 0 := hle.trans hnorm0.le
        exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
      change t ≤ hS.eigenvalues j at hj
      linarith
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hσ_pos : 0 < σSq := lt_of_le_of_ne hσ (Ne.symm hσ0)
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := TauCeti.normedAlgebraRatOfReal
  have hcont_exp : Continuous (exp : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :=
    NormedSpace.exp_continuous (𝔸 := Matrix (Fin d) (Fin d) ℂ)
  have hcont_tr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.trace.re) := by
    refine Complex.continuous_re.comp ?_
    change Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ ∑ i, M i i)
    fun_prop
  let θ : ℝ := t / (σSq + R * t / 3)
  have hθ_pos : 0 < θ := div_pos ht_pos hden
  have hθR : θ * R < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  let c : ℝ := θ ^ 2 / (2 * (1 - θ * R / 3))
  have h1θR : 0 < 1 - θ * R / 3 := by linarith
  have hc_pos : 0 < c := by positivity
  have hXi_int : ∀ i, Integrable (X i) μ := fun i ↦
    Integrable.of_bound (hMeas i).aestronglyMeasurable R (ae_of_all _ (hBound i))
  have hE_int : ∀ i, Integrable (fun ω ↦ exp (θ • X i ω)) μ := fun i ↦
    Integrable.of_bound
      (hcont_exp.measurable.comp ((hMeas i).const_smul θ)).aestronglyMeasurable
      (Real.exp (θ * R)) (ae_of_all _ fun ω ↦ opNorm_exp_smul_le (hHerm i ω) hθ_pos.le (hBound i ω))
  have hlog_le : ∀ i, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ) ≤
      c • ∫ ω, X i ω * X i ω ∂μ := fun i ↦ by
    have hle1 : (∫ ω, exp (θ • X i ω) ∂μ) ≤ 1 + c • ∫ ω, X i ω * X i ω ∂μ := by
      have hintθ : Integrable (fun ω ↦ θ • X i ω) μ := (hXi_int i).smul θ
      have hintc : Integrable (fun ω ↦ c • (X i ω * X i ω)) μ := (hXsq_int i).smul c
      have hint1 : Integrable (fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℂ) + θ • X i ω) μ :=
        (integrable_const _).add hintθ
      have hint_rhs : Integrable (fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℂ) + θ • X i ω +
          c • (X i ω * X i ω)) μ := hint1.add hintc
      have h1 := integral_matrix_le_integral (hE_int i) hint_rhs
        (ae_of_all _ fun ω ↦ matrix_exp_le_bernstein (hHerm i ω) hθ_pos.le hR hθR (hBound i ω))
      have hrhs_eq : (∫ ω, ((1 : Matrix (Fin d) (Fin d) ℂ) + θ • X i ω +
            c • (X i ω * X i ω)) ∂μ) = 1 + c • ∫ ω, X i ω * X i ω ∂μ := by
        rw [integral_add hint1 hintc, integral_add (integrable_const _) hintθ, integral_const,
          integral_smul, integral_smul, hMean i]
        simp
      exact h1.trans_eq hrhs_eq
    have hE_pd : (∫ ω, exp (θ • X i ω) ∂μ).PosDef := by
      have hlo := integral_matrix_le_integral (integrable_const _) (hE_int i)
        (ae_of_all _ fun ω ↦
          (mem_posInterval_iff.mp (matrix_exp_bounds_of_opNorm_le (hHerm i ω) hθ_pos.le
            (hBound i ω))).1)
      have hhi := integral_matrix_le_integral (hE_int i) (integrable_const _)
        (ae_of_all _ fun ω ↦
          (mem_posInterval_iff.mp (matrix_exp_bounds_of_opNorm_le (hHerm i ω) hθ_pos.le
            (hBound i ω))).2)
      simp only [integral_const, probReal_univ, one_smul] at hlo hhi
      exact posDef_of_mem_posInterval (Real.exp_pos _) (mem_posInterval_iff.mpr ⟨hlo, hhi⟩)
    have hXsq_psd : (c • ∫ ω, X i ω * X i ω ∂μ).PosSemidef := by
      have hpsd : (∫ ω, X i ω * X i ω ∂μ).PosSemidef :=
        integral_posSemidef (hXsq_int i) (ae_of_all _ fun ω ↦ by
          have h := posSemidef_conjTranspose_mul_self (X i ω)
          rwa [(hHerm i ω).eq] at h)
      exact hpsd.smul hc_pos.le
    have h1X_pd : (1 + c • ∫ ω, X i ω * X i ω ∂μ).PosDef := PosDef.one.add_posSemidef hXsq_psd
    exact (cfc_log_le_cfc_log hE_pd h1X_pd hle1).trans (cfc_log_one_add_le hXsq_psd)
  have hsum_le : (∑ i : Fin n, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ)) ≤
      ((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h1 : (∑ i : Fin n, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ)) ≤
        c • ∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ := by
      rw [Finset.smul_sum, Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact posSemidef_sum univ fun i _ ↦ Matrix.le_iff.mp (hlog_le i)
    have hV_psd : (∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ).PosSemidef :=
      posSemidef_sum univ fun i _ ↦ integral_posSemidef (hXsq_int i) (ae_of_all _ fun ω ↦ by
        have h := posSemidef_conjTranspose_mul_self (X i ω)
        rwa [(hHerm i ω).eq] at h)
    have hle_σ : (∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ) ≤ (σSq : ℂ) • 1 :=
      (matrix_le_opNorm_smul_one hV_psd.isHermitian hVar).2
    have h2 : c • (∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ) ≤
        ((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.le_iff]
      have hdiff : ((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          c • (∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ) =
          c • ((σSq : ℂ) • 1 - ∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ) := by
        rw [smul_sub]; congr 1
        ext j k; by_cases hjk : j = k <;> simp [hjk, Complex.real_smul]
      rw [hdiff]
      exact (Matrix.le_iff.mp hle_σ).smul hc_pos.le
    exact h1.trans h2
  have hmgf : (∫ ω, (exp (∑ i : Fin n, θ • X i ω)).trace.re ∂μ) ≤
      (d : ℝ) * Real.exp (c * σSq) := by
    have hmaster := tropp_master_mgf_bound X hIndep hMeas hHerm hθ_pos.le hBound univ 0
      Matrix.isHermitian_zero
    simp only [zero_add] at hmaster
    have hsum_herm : (∑ i : Fin n, cfc Real.log (∫ ω, exp (θ • X i ω) ∂μ)).IsHermitian :=
      isHermitian_sum univ _ fun i _ ↦ by
        have hE_pd : (∫ ω, exp (θ • X i ω) ∂μ).PosDef := by
          have hlo := integral_matrix_le_integral (integrable_const _) (hE_int i)
            (ae_of_all _ fun ω ↦
              (mem_posInterval_iff.mp (matrix_exp_bounds_of_opNorm_le (hHerm i ω) hθ_pos.le
                (hBound i ω))).1)
          have hhi := integral_matrix_le_integral (hE_int i) (integrable_const _)
            (ae_of_all _ fun ω ↦
              (mem_posInterval_iff.mp (matrix_exp_bounds_of_opNorm_le (hHerm i ω) hθ_pos.le
                (hBound i ω))).2)
          simp only [integral_const, probReal_univ, one_smul] at hlo hhi
          exact posDef_of_mem_posInterval (Real.exp_pos _) (mem_posInterval_iff.mpr ⟨hlo, hhi⟩)
        exact isHermitian_cfc hE_pd.isHermitian Real.log
    have hsc_herm : (((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have htr_sc : (exp (((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re =
        (d : ℝ) * Real.exp (c * σSq) := by
      have hsc_cfc : ((c * σSq : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          cfc (fun _ ↦ c * σSq) (1 : Matrix (Fin d) (Fin d) ℂ) :=
        (cfc_const_eq_smul_one Matrix.isHermitian_one (c * σSq)).symm
      rw [matrix_exp_eq_cfc_exp hsc_herm, hsc_cfc, cfc_comp_eq_cfc Matrix.isHermitian_one,
        cfc_const_eq_smul_one Matrix.isHermitian_one (Real.exp (c * σSq)),
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    exact hmaster.trans ((re_trace_exp_mono hsum_herm hsc_herm hsum_le).trans_eq htr_sc)
  let S : Ω → Matrix (Fin d) (Fin d) ℂ := fun ω ↦ ∑ i : Fin n, X i ω
  have hS_meas : Measurable S := Finset.measurable_sum univ fun i _ ↦ hMeas i
  have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω ↦
    isHermitian_sum univ (fun i ↦ X i ω) fun i _ ↦ hHerm i ω
  let E : Set Ω := {ω | ∃ j : Fin d, t ≤ (hS_herm ω).eigenvalues j}
  have hS_tr_ge : ∀ ω, (0 : ℝ) ≤ (exp (θ • S ω)).trace.re := fun ω ↦ by
    rw [re_trace_exp_eq_sum_eigenvalues (isHermitian_real_smul (hS_herm ω) θ)]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hE_le : ∀ ω ∈ E, Real.exp (θ * t) ≤ (exp (θ • S ω)).trace.re := by
    intro ω ⟨j, hj⟩
    have hθS : (θ • S ω).IsHermitian := isHermitian_real_smul (hS_herm ω) θ
    have h1 : exp (θ • S ω) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) (S ω) := by
      have hsmul : θ • S ω = cfc (fun x : ℝ ↦ θ * x) (S ω) := by
        conv_lhs => rw [← cfc_id_eq_self (hS_herm ω)]
        exact cfc_smul_eq_cfc (hS_herm ω) θ id
      rw [matrix_exp_eq_cfc_exp hθS, hsmul, cfc_comp_eq_cfc (hS_herm ω)]
    rw [h1, (hS_herm ω).cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem (hS_herm ω).eigenvectorUnitary.2,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    have hterm : ∀ k : Fin d,
        (((RCLike.ofReal (K := ℂ)) ∘ (fun x : ℝ ↦ Real.exp (θ * x)) ∘
          (hS_herm ω).eigenvalues) k).re = Real.exp (θ * (hS_herm ω).eigenvalues k) := fun k ↦ by
      simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    simp_rw [hterm]
    calc Real.exp (θ * t)
        ≤ Real.exp (θ * (hS_herm ω).eigenvalues j) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hθ_pos.le)
      _ ≤ ∑ k : Fin d, Real.exp (θ * (hS_herm ω).eigenvalues k) :=
          Finset.single_le_sum (f := fun k ↦ Real.exp (θ * (hS_herm ω).eigenvalues k))
            (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
  have htr_int : Integrable (fun ω ↦ (exp (θ • S ω)).trace.re) μ := by
    refine Integrable.of_bound
      (hcont_tr.measurable.comp (hcont_exp.measurable.comp
        (hS_meas.const_smul θ))).aestronglyMeasurable
      ((d : ℝ) * Real.exp ((n : ℝ) * (θ * R))) (ae_of_all _ fun ω ↦ ?_)
    have hθS : (θ • S ω).IsHermitian := isHermitian_real_smul (hS_herm ω) θ
    have hnorm : ‖θ • S ω‖ ≤ (n : ℝ) * (θ * R) := by
      calc ‖θ • ∑ i : Fin n, X i ω‖
          = θ * ‖∑ i : Fin n, X i ω‖ := by rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
        _ ≤ θ * ∑ i : Fin n, ‖X i ω‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hθ_pos.le
        _ ≤ θ * ∑ _i : Fin n, R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hBound i ω) hθ_pos.le
        _ = (n : ℝ) * (θ * R) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [Real.norm_of_nonneg (hS_tr_ge ω), re_trace_exp_eq_sum_eigenvalues hθS]
    calc ∑ i : Fin d, Real.exp (hθS.eigenvalues i)
        ≤ ∑ _i : Fin d, Real.exp ((n : ℝ) * (θ * R)) :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
            ((le_abs_self _).trans ((isHermitian_abs_eigenvalues_le_opNorm hθS i).trans hnorm))
      _ = (d : ℝ) * Real.exp ((n : ℝ) * (θ * R)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmarkov : Real.exp (θ * t) * μ.real E ≤ ∫ ω, (exp (θ • S ω)).trace.re ∂μ := by
    have hsub : E ⊆ {ω | Real.exp (θ * t) ≤ (exp (θ • S ω)).trace.re} := hE_le
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS_tr_ge) htr_int
      (Real.exp (θ * t))
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmul
  have hS_eq : ∀ ω, θ • S ω = ∑ i : Fin n, θ • X i ω := fun ω ↦ by
    simp [S, Finset.smul_sum]
  simp_rw [hS_eq] at hmarkov
  have hprob_le : μ.real E ≤ (d : ℝ) * Real.exp (c * σSq - θ * t) := by
    have h1 : Real.exp (θ * t) * μ.real E ≤ (d : ℝ) * Real.exp (c * σSq) := hmarkov.trans hmgf
    calc μ.real E
        = Real.exp (-(θ * t)) * (Real.exp (θ * t) * μ.real E) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(θ * t)) * ((d : ℝ) * Real.exp (c * σSq)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (d : ℝ) * Real.exp (c * σSq - θ * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hexp_eq : c * σSq - θ * t = -(t ^ 2 / 2) / (σSq + R * t / 3) := by
    have h1 : 1 - θ * R / 3 = σSq / (σSq + R * t / 3) := by
      have hden3 : 3 * (σSq + R * t / 3) ≠ 0 := by linarith
      simp only [θ]
      field_simp [hden.ne']
      ring
    have hc_eq : c * σSq = t ^ 2 / (2 * (σSq + R * t / 3)) := by
      simp only [c, h1, θ]
      field_simp [hden.ne', hσ_pos.ne']
    rw [hc_eq]
    simp only [θ]
    field_simp [hden.ne']
    ring
  rwa [hexp_eq] at hprob_le

/-- **Tropp's Matrix Bernstein inequality (two-sided operator-norm tail, sharp prefactor `2 d`)**:
for `d ≥ 1` and independent zero-mean Hermitian matrices `X i` with `‖X i ω‖ ≤ R` and
`‖∑ i, E[X i * X i]‖ ≤ σSq`,
`P(‖∑ i, X i‖_∞ ≥ t) ≤ 2 d · exp (-(t² / 2) / (σSq + R * t / 3))`. -/
theorem matrix_bernstein_opNorm_tail {d n : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hHerm : ∀ i ω, (X i ω).IsHermitian)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {R σSq t : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σSq) (ht : 0 ≤ t) (hden : 0 < σSq + R * t / 3)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ R)
    (hVar : ‖∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ‖ ≤ σSq) :
    μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤
      2 * (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + R * t / 3)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h1
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let Y : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ := fun i ω ↦ -(X i ω)
  have hIndepY : iIndepFun Y μ :=
    hIndep.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)
  have hMeasY : ∀ i, Measurable (Y i) := fun i ↦ (hMeas i).neg
  have hHermY : ∀ i ω, (Y i ω).IsHermitian := fun i ω ↦ (hHerm i ω).neg
  have hMeanY : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    simp only [Y, integral_neg, hMean i, neg_zero]
  have hBoundY : ∀ i ω, ‖Y i ω‖ ≤ R := fun i ω ↦ by simp only [Y, norm_neg]; exact hBound i ω
  have hVarY : ‖∑ i : Fin n, ∫ ω, Y i ω * Y i ω ∂μ‖ ≤ σSq := by
    simpa only [Y, neg_mul_neg] using hVar
  have hpos := matrix_bernstein_eigenvalue_tail X hIndep hMeas hHerm hMean hR hσ ht hden hBound hVar
  have hneg := matrix_bernstein_eigenvalue_tail Y hIndepY hMeasY hHermY hMeanY hR hσ ht hden
    hBoundY hVarY
  have hsub : {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ⊆
      {ω | ∃ j : Fin d,
        t ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} ∪
      {ω | ∃ j : Fin d,
        t ≤ (isHermitian_sum univ (fun i ↦ Y i ω) (fun i _ ↦ hHermY i ω)).eigenvalues j} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hS : (∑ i : Fin n, X i ω).IsHermitian :=
      isHermitian_sum univ (fun i ↦ X i ω) fun i _ ↦ hHerm i ω
    have hnegS : (∑ i : Fin n, Y i ω).IsHermitian :=
      isHermitian_sum univ (fun i ↦ Y i ω) fun i _ ↦ hHermY i ω
    have hneg_eq : ∑ i : Fin n, Y i ω = -(∑ i : Fin n, X i ω) := by
      simp [Y, Finset.sum_neg_distrib]
    have hneg_lt : ∀ j : Fin d, -t < hS.eigenvalues j := fun j ↦ by
      let v : Fin d → ℂ := (hS.eigenvectorBasis j).ofLp
      have hne : (univ : Finset (Fin d)).Nonempty := ⟨j, Finset.mem_univ j⟩
      let m := univ.sup' hne fun k ↦ hnegS.eigenvalues k
      have hm_lt : m < t := (Finset.sup'_lt_iff hne).mpr fun k _ ↦ h2 k
      let ε := t - m
      have hε : 0 < ε := by linarith
      have hle : ∑ i : Fin n, Y i ω ≤ ((t - ε : ℝ) : ℂ) • 1 := by
        have htm : t - ε = m := by simp [ε]
        rw [htm]
        conv_lhs => rw [← cfc_id_eq_self hnegS]
        rw [← cfc_const_eq_smul_one hnegS]
        exact cfc_le_cfc_of_eigenvalues_le hnegS fun k ↦ Finset.le_sup' _ (Finset.mem_univ k)
      have hnn := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
      simp only [RCLike.re_to_complex, hneg_eq] at hnn
      have hv1 : star v ⬝ᵥ v = 1 := by
        have horth := hS.eigenvectorBasis.orthonormal.1 j
        have hre : (star v ⬝ᵥ v).re = 1 := by
          have : (star v ⬝ᵥ v).re = ‖hS.eigenvectorBasis j‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [v, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
              Complex.conj_mul']
            refine Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [this, horth, one_pow]
        have him : (star v ⬝ᵥ v).im = 0 := by
          simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
          exact Finset.sum_eq_zero fun k _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_im]
        exact Complex.ext (by rw [hre, Complex.one_re]) (by rw [him, Complex.one_im])
      have hv_val : (star v ⬝ᵥ ((((t - ε : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          -(∑ i : Fin n, X i ω)) *ᵥ v)).re = (t - ε) + hS.eigenvalues j := by
        rw [sub_neg_eq_add, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, hS.mulVec_eigenvectorBasis j, dotProduct_smul,
          hv1, smul_eq_mul, mul_one, Complex.real_smul, mul_one, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_re]
      rw [hv_val] at hnn
      linarith
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let M := univ.sup' hne fun j ↦ |hS.eigenvalues j|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |hS.eigenvalues j|) (Finset.mem_univ ⟨0, hd⟩))
    have hM_lt : M < t := (Finset.sup'_lt_iff hne).mpr fun j _ ↦
      abs_lt.mpr ⟨hneg_lt j, h1 j⟩
    have hleM := isHermitian_opNorm_le_of_abs_eigenvalues_le hS hM_nn fun j ↦
      Finset.le_sup' (fun k ↦ |hS.eigenvalues k|) (Finset.mem_univ j)
    exact not_lt.mpr hω (lt_of_le_of_lt hleM hM_lt)
  calc μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖}
      ≤ μ.real ({ω | ∃ j : Fin d,
          t ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} ∪
        {ω | ∃ j : Fin d,
          t ≤ (isHermitian_sum univ (fun i ↦ Y i ω) (fun i _ ↦ hHermY i ω)).eigenvalues j}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ j : Fin d,
          t ≤ (isHermitian_sum univ (fun i ↦ X i ω) (fun i _ ↦ hHerm i ω)).eigenvalues j} +
        μ.real {ω | ∃ j : Fin d,
          t ≤ (isHermitian_sum univ (fun i ↦ Y i ω) (fun i _ ↦ hHermY i ω)).eigenvalues j} :=
        measureReal_union_le _ _
    _ ≤ (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + R * t / 3)) +
        (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + R * t / 3)) := add_le_add hpos hneg
    _ = 2 * (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (σSq + R * t / 3)) := by ring

/-- **Matrix Bernstein large-deviation regime (`t ≥ σSq / R`)**, repairing the prefactor
from `d` to `2 d` in `main.tex:726-739`:
`P(‖∑ i, X i‖_∞ ≥ t) ≤ 2 d · exp (-3 t / (8 R))`. -/
theorem matrix_bernstein_opNorm_tail_large {d n : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hHerm : ∀ i ω, (X i ω).IsHermitian)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {R σSq t : ℝ} (hR : 0 < R) (hσ : 0 ≤ σSq) (ht : 0 < t) (hlarge : σSq / R ≤ t)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ R)
    (hVar : ‖∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ‖ ≤ σSq) :
    μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤
      2 * (d : ℝ) * Real.exp (-(3 * t / (8 * R))) := by
  have hden : 0 < σSq + R * t / 3 := by positivity
  have htail := matrix_bernstein_opNorm_tail hd X hIndep hMeas hHerm hMean hR.le hσ ht.le hden
    hBound hVar
  have hσ_le : σSq ≤ R * t := (div_le_iff₀ hR).mp hlarge |>.trans_eq (mul_comm t R)
  have hexp_le : -(t ^ 2 / 2) / (σSq + R * t / 3) ≤ -(3 * t / (8 * R)) := by
    rw [neg_div, neg_le_neg_iff]
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith
  exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

/-- **Matrix Bernstein small-deviation regime (`t ≤ σSq / R`)**, repairing the prefactor
from `d` to `2 d` in `main.tex:726-739`:
`P(‖∑ i, X i‖_∞ ≥ t) ≤ 2 d · exp (-3 t² / (8 σSq))`. -/
theorem matrix_bernstein_opNorm_tail_small {d n : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hHerm : ∀ i ω, (X i ω).IsHermitian)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {R σSq t : ℝ} (hR : 0 < R) (hσ : 0 < σSq) (ht : 0 ≤ t) (hsmall : t ≤ σSq / R)
    (hBound : ∀ i ω, ‖X i ω‖ ≤ R)
    (hVar : ‖∑ i : Fin n, ∫ ω, X i ω * X i ω ∂μ‖ ≤ σSq) :
    μ.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤
      2 * (d : ℝ) * Real.exp (-(3 * t ^ 2 / (8 * σSq))) := by
  have hden : 0 < σSq + R * t / 3 := by positivity
  have htail := matrix_bernstein_opNorm_tail hd X hIndep hMeas hHerm hMean hR.le hσ.le ht hden
    hBound hVar
  have hRt_le : R * t ≤ σSq := by
    have := (le_div_iff₀ hR).mp hsmall; linarith
  have hexp_le : -(t ^ 2 / 2) / (σSq + R * t / 3) ≤ -(3 * t ^ 2 / (8 * σSq)) := by
    rw [neg_div, neg_le_neg_iff]
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith
  exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

/-- **Counterexample to the literal prefactor-`d` two-sided Matrix Bernstein statement**
quoted in `main.tex:726-739`:
for `d = 1, n = 1` and a symmetric Rademacher `1 × 1` Hermitian matrix `A_0 = ±1`
(`R = 1, σ² = 1, t = 1`, which satisfies both `t ≥ σ² / R` and `t ≤ σ² / R`),
the exact event probability is `1`, strictly exceeding `d · exp (-3 / 8) = exp (-3 / 8) < 1`.
The sharp two-sided bound (`matrix_bernstein_opNorm_tail`) requires prefactor `2 d`. -/
theorem tropp_literal_two_sided_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (X : Fin 1 → Bool → Matrix (Fin 1) (Fin 1) ℂ),
      iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, (X i ω).IsHermitian) ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i ω, ‖X i ω‖ ≤ 1) ∧
      ‖∑ i : Fin 1, ∫ ω, X i ω * X i ω ∂μ‖ ≤ 1 ∧
      (1 : ℝ) * Real.exp (-(3 * (1 : ℝ) / (8 * 1))) <
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let X : Fin 1 → Bool → Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ b ↦ if b then (1 : Matrix (Fin 1) (Fin 1) ℂ) else -(1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hnorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    have hle : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 := by
      have hf := opNorm_le_frobNorm (1 : Matrix (Fin 1) (Fin 1) ℂ)
      have h1 : frobNorm (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
        rw [frobNorm_one, Fintype.card_fin, Nat.cast_one, Real.sqrt_one]
      exact hf.trans h1.le
    have hge : (1 : ℝ) ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ := by
      have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤
          ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ * ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ :=
        norm_mul_le _ _
      rw [Matrix.mul_one] at h1
      have hne : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        have := congrFun (congrFun h0 0) 0
        simp at this
      have hpos : 0 < ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact le_antisymm hle hge
  refine ⟨μ, hprob, X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ ?_
    by_cases hs : s = ∅
    · subst hs
      have hu : (⋂ i ∈ (∅ : Finset (Fin 1)), X i ⁻¹' sets i) = Set.univ := by ext b; simp
      rw [hu, hprob.measure_univ, Finset.prod_empty]
    · have hsing : s = {0} := by
        ext i; simp only [Finset.mem_singleton, Fin.eq_zero i, iff_true]
        by_contra hni
        apply hs
        ext j; simp only [Finset.notMem_empty, iff_false]
        rwa [Fin.eq_zero j]
      subst hsing; simp
  · intro _; exact measurable_of_finite _
  · intro _ b; cases b <;> simp [X, Matrix.isHermitian_one, Matrix.IsHermitian.neg]
  · intro _
    have hfin1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hint : ∫ b, X 0 b ∂μ =
        ((2⁻¹ : ℝ≥0∞).toReal) • X 0 true + ((2⁻¹ : ℝ≥0∞).toReal) • X 0 false := by
      simp only [μ]
      rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    rw [hint]
    simp [X]
  · intro _ b
    cases b <;> simp [X, hnorm_one]
  · have hsq : ∀ b : Bool, X 0 b * X 0 b = 1 := fun b ↦ by cases b <;> simp [X]
    simp_rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsq, integral_const,
      probReal_univ, one_smul, hnorm_one, le_refl]
  · have huniv : {ω : Bool | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      cases b <;> simp [X, hnorm_one]
    rw [huniv, probReal_univ, one_mul]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

end MatrixBernstein

end Papers.arxiv_2301_12925
