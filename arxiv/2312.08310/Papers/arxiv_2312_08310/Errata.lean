module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08310.CircuitComplexity
public import Papers.arxiv_2312_08310.TrotterCircuit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Verified Counterexamples for Source Discrepancies (`arXiv:2312.08310v1`)

Concrete counterexamples on genuine multi-qubit Pauli carriers (`QubitMat M`, `SpinVec M ℝ`,
`InteractionTensor M`) satisfying every standing and local assumption of `arXiv:2312.08310v1`,
verifying five mathematical discrepancies documented in `README.md#formalization-notes`:

1. Lower product index $n = 1$ vs. $n = 0$ in Theorem 5 (`4_trotterized_circuit.tex`):
`erratum1_thm5_lower_index_refutation`.
2. Norm scaling exponent $k$ vs. $k + 1$ in `eq:splitting error` (`3_approx_matrix_exp.tex`) and
   $\rho^4$ vs. $\rho^5$ in Theorem 5: `erratum2_splitting_error_trotter_refutation`,
   `erratum2_splitting_error_strang_refutation`, `erratum2_splitting_error_yoshida_refutation`,
   `erratum2_thm5_rho4_scaling_refutation`.
3. Missing second-derivative control $\gamma_2$ in universal fourth-order Magnus and Theorem 5
   bounds (`2_theory.tex`, `4_trotterized_circuit.tex`):
   `erratum3_magnus4_universal_const_refutation`, `erratum3_thm5_universal_const_refutation`.
4. Printed $R_{yy}(\theta)$ gate decomposition in Figure 2 (`4_trotterized_circuit.tex`):
`erratum4_fig2_ryy_two_qubit_counterexample`.
5. Entry-count upper bound $|\mathcal{C}| \le \frac{9}{2} M(M-1)$ (`2_theory.tex`):
`erratum5_nnzCoupling_exceeds_half_bound`,
   `erratum5_single_zz_pair_norm_exceeds_half_unordered`.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instErrataL2OpAlgReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 0. Shared Zero-Interaction Tensor and Single-Qubit Helpers -/

/-- The zero pairwise interaction tensor on $M$ qubits. -/
def zeroTensor (M : ℕ) : InteractionTensor M := fun _ _ ↦ 0

lemma zeroTensor_isIsotropic (M : ℕ) : IsIsotropicCoupling (zeroTensor M) 0 :=
  ⟨Matrix.transpose_zero, fun _ ↦ rfl, fun _ _ ↦ by simp [zeroTensor]⟩

lemma zeroTensor_isStrictlyPairwise (M : ℕ) : IsStrictlyPairwise (zeroTensor M) :=
  (zeroTensor_isIsotropic M).isStrictlyPairwise

lemma zeroTensor_hasNoMixedCouplings (M : ℕ) : HasNoMixedCouplings (zeroTensor M) :=
  (zeroTensor_isIsotropic M).hasNoMixedCouplings

lemma zeroTensor_isSymmetric (M : ℕ) : IsSymmetricCoupling (zeroTensor M) :=
  (zeroTensor_isIsotropic M).isSymmetricCoupling

private lemma singleSpinTerm_zero (M : ℕ) : singleSpinTerm (0 : SpinVec M ℝ) = 0 := by
  change ∑ α : PauliAxis, ∑ k : Fin M, ((0 : ℝ) : ℂ) • pauliSite M α k = 0; simp

private lemma spinCross_zero_left {M : ℕ} (b : SpinVec M ℝ) (α : PauliAxis) (k : Fin M) :
    spinCross (0 : SpinVec M ℝ) b α k = 0 := by
  cases α <;> change (0 : ℝ) * _ - (0 : ℝ) * _ = 0 <;> ring

private lemma axisInteractionOp_zeroTensor (M : ℕ) (α : PauliAxis) :
    axisInteractionOp α (zeroTensor M) = 0 := by
  change ∑ j : Fin M, ∑ k : Fin M, ((0 : ℝ) : ℂ) • (pauliSite M α j * pauliSite M α k) = 0; simp

private lemma interactionOp_zeroTensor (M : ℕ) : interactionOp (zeroTensor M) = 0 := by
  rw [interactionOp_eq_sum_axisInteractionOp (zeroTensor_hasNoMixedCouplings M)]
  simp [axisInteractionOp_zeroTensor]

private lemma fullHam_zeroTensor {M : ℕ} (e : ℝ → SpinVec M ℝ) (t : ℝ) :
    fullHam e (zeroTensor M) t = singleSpinTerm (e t) := by
  change singleSpinTerm (e t) + ((1 / 2 : ℝ) : ℂ) • interactionOp (zeroTensor M) = _
  rw [interactionOp_zeroTensor, smul_zero, add_zero]

private lemma axisComponent_zeroTensor {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ) (h : ℝ) :
    axisComponent α a (zeroTensor M) h = (-Complex.I) • axisSingleSpinTerm α (a α) := by
  change (-Complex.I) • axisSingleSpinTerm α (a α) +
    (-Complex.I * ((h / 2 : ℝ) : ℂ)) • axisInteractionOp α (zeroTensor M) = _
  rw [axisInteractionOp_zeroTensor, smul_zero, add_zero]

private lemma commonStructure_zeroTensor {M : ℕ} (a : SpinVec M ℝ) (h : ℝ) :
    commonStructure a (zeroTensor M) h = (-Complex.I) • singleSpinTerm a := by
  change (-Complex.I) • singleSpinTerm a +
    (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp (zeroTensor M) = _
  rw [interactionOp_zeroTensor, smul_zero, add_zero]

private lemma exp_neg_I_smul_pauliSite (α : PauliAxis) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliSite 1 α 0) =
      (Real.cos θ : ℂ) • (1 : QubitMat 1) -
        (Complex.I * (Real.sin θ : ℂ)) • pauliSite 1 α 0 := by
  rw [← siteOp_pauliMat 1 α 0, ← siteOp_smul, exp_siteOp, exp_neg_I_smul_pauliMat,
    siteOp_sub, siteOp_smul, siteOp_smul, siteOp_one]

private lemma exp_real_smul_mul {M : ℕ} (A : QubitMat M) (a b : ℝ) :
    NormedSpace.exp (a • A) * NormedSpace.exp (b • A) = NormedSpace.exp ((a + b) • A) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left a).smul_right b), ← add_smul]

private lemma leftOrderedProd_exp_const {M : ℕ} (A : QubitMat M) (c : ℂ) (k : ℕ) :
    TauCeti.leftOrderedProd k (fun _ ↦ NormedSpace.exp (c • A)) =
      NormedSpace.exp (((k : ℂ) * c) • A) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  induction k with
  | zero => simp [TauCeti.leftOrderedProd_zero]
  | succ n ih =>
    rw [TauCeti.leftOrderedProd_succ, ih,
      ← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
    congr 2; push_cast; ring

private lemma yoshidaThreeStep_scale {M : ℕ} (A B C : QubitMat M) (s t : ℝ) :
    NumericalAnalysis.yoshidaThreeStep (s • A) (s • B) (s • C) t =
      NumericalAnalysis.yoshidaThreeStep A B C (s * t) := by
  simp only [NumericalAnalysis.yoshidaThreeStep_def, NumericalAnalysis.strangThreeStep_def,
    smul_smul]
  have h1 : ∀ a : ℝ, a * t / 2 * s = a * (s * t) / 2 := fun a ↦ by ring
  have h2 : ∀ a : ℝ, a * t * s = a * (s * t) := fun a ↦ by ring
  simp only [h1, h2]

private lemma yoshidaThreeStep_single_left {M : ℕ} (A : QubitMat M) (h : ℝ) :
    NumericalAnalysis.yoshidaThreeStep A 0 0 h = NormedSpace.exp (h • A) := by
  rw [NumericalAnalysis.yoshidaThreeStep_def, NumericalAnalysis.strangThreeStep_def,
    NumericalAnalysis.strangThreeStep_def]
  simp only [smul_zero, NormedSpace.exp_zero, mul_one, exp_real_smul_mul]
  congr 2; have := congrArg (· * h) NumericalAnalysis.two_mul_yoshidaX_add_yoshidaY; linarith

private lemma yoshidaThreeStep_single_mid {M : ℕ} (B : QubitMat M) (h : ℝ) :
    NumericalAnalysis.yoshidaThreeStep 0 B 0 h = NormedSpace.exp (h • B) := by
  rw [NumericalAnalysis.yoshidaThreeStep_def, NumericalAnalysis.strangThreeStep_def,
    NumericalAnalysis.strangThreeStep_def]
  simp only [smul_zero, NormedSpace.exp_zero, mul_one, one_mul, exp_real_smul_mul]
  congr 2; have := congrArg (· * h) NumericalAnalysis.two_mul_yoshidaX_add_yoshidaY; linarith

private lemma integral_sub_half (h : ℝ) : (∫ ζ in (0 : ℝ)..h, (ζ - h / 2)) = 0 := by
  have hid : Continuous (fun ζ : ℝ ↦ ζ) := continuous_id
  rw [intervalIntegral.integral_sub (hid.intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h), integral_id, intervalIntegral.integral_const]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_eq_mul]; ring

private lemma uVec_const {M : ℕ} (a : SpinVec M ℝ) (tₙ h : ℝ) :
    uVec (fun _ ↦ a) tₙ h = 0 := by
  ext α k
  rw [uVec_def, Pi.zero_apply, Pi.zero_apply, intervalIntegral.integral_mul_const,
    integral_sub_half, zero_mul, mul_zero]

private lemma rTildeVec_const {M : ℕ} (a : SpinVec M ℝ) (tₙ h : ℝ) :
    rTildeVec (fun _ ↦ a) tₙ h = fun α k ↦ h * a α k := by
  have hr : rVec (fun _ ↦ a) tₙ h = fun α k ↦ h * a α k := by
    ext α k
    rw [rVec_def, muVec_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hw : ∀ ξ ζ : ℝ, wedgeProd (fun _ ↦ a) (fun _ ↦ a) (tₙ + ξ) (tₙ + ζ) α k = 0 :=
      fun _ _ ↦ by cases α <;> change _ - _ = 0 <;> ring
    simp [hw]
  ext α k; rw [rTildeVec_def, uVec_const, hr, spinCross_zero_left, mul_zero, add_zero]

private lemma modifiedYoshidaStep_const_zeroTensor {M : ℕ} (a : SpinVec M ℝ) (tₙ h : ℝ) :
    modifiedYoshidaStep (fun _ ↦ a) (zeroTensor M) tₙ h =
      NumericalAnalysis.yoshidaThreeStep
        ((-Complex.I) • axisSingleSpinTerm .X (a .X))
        ((-Complex.I) • axisSingleSpinTerm .Z (a .Z))
        ((-Complex.I) • axisSingleSpinTerm .Y (a .Y)) h := by
  have helim : eliminatorOp (fun _ ↦ a) tₙ h = 0 := by
    rw [eliminatorOp_def, uVec_const, singleSpinTerm_zero, smul_zero]
  change NormedSpace.exp (-eliminatorOp (fun _ ↦ a) tₙ h) *
      yoshidaOmegaStep (rTildeVec (fun _ ↦ a) tₙ h) (zeroTensor M) h *
      NormedSpace.exp (eliminatorOp (fun _ ↦ a) tₙ h) = _
  rw [helim, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, rTildeVec_const,
    yoshidaOmegaStep_eq_yoshidaThreeStep]
  have hax : ∀ α : PauliAxis,
      axisComponent α (fun α k ↦ h * a α k) (zeroTensor M) h =
        h • ((-Complex.I) • axisSingleSpinTerm α (a α)) := fun α ↦ by
    rw [axisComponent_zeroTensor, axisSingleSpinTerm_smul]
    ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
  rw [hax .X, hax .Z, hax .Y, yoshidaThreeStep_scale, mul_one]

/-! ### 1. Erratum 1: Lower Product Index $n = 1$ vs. $n = 0$ in Theorem 5 -/

/-- Constant single-spin unit $X$-field control on $M = 1$ qubit. -/
def err1Control : ℝ → SpinVec 1 ℝ :=
  fun _ α _ ↦ match α with | .X => 1 | .Y => 0 | .Z => 0

lemma err1Control_contDiff (α : PauliAxis) (k : Fin 1) :
    ContDiff ℝ 2 (fun t ↦ err1Control t α k) := contDiff_const

lemma fullHam_err1Control (t : ℝ) :
    fullHam err1Control (zeroTensor 1) t = pauliSite 1 .X 0 := by
  rw [fullHam_zeroTensor]
  change ∑ α : PauliAxis, ∑ k : Fin 1, (err1Control t α k : ℂ) • pauliSite 1 α k = _
  rw [sum_pauliAxis]; simp [err1Control]

lemma norm_fullHam_err1Control (t : ℝ) : ‖fullHam err1Control (zeroTensor 1) t‖ = 1 := by
  rw [fullHam_err1Control, norm_pauliSite]

lemma linearPropagator_err1Control :
    TauCeti.linearPropagator (schrodingerGen err1Control (zeroTensor 1)) 1 0 =
      NormedSpace.exp ((-Complex.I) • pauliSite 1 .X 0) := by
  have hgen : schrodingerGen err1Control (zeroTensor 1) =
      fun _ ↦ (-Complex.I) • pauliSite 1 .X 0 := by
    ext t i j; change ((-Complex.I) • fullHam err1Control (zeroTensor 1) t) i j = _
    rw [fullHam_err1Control]
  rw [hgen, TauCeti.linearPropagator_const, sub_zero, one_smul]

lemma modifiedYoshidaStep_err1Control (tₙ h : ℝ) :
    modifiedYoshidaStep err1Control (zeroTensor 1) tₙ h =
      NormedSpace.exp ((-Complex.I * (h : ℂ)) • pauliSite 1 .X 0) := by
  change modifiedYoshidaStep (fun _ ↦ err1Control 0) (zeroTensor 1) tₙ h = _
  rw [modifiedYoshidaStep_const_zeroTensor]
  have hX : axisSingleSpinTerm .X (err1Control 0 .X) = pauliSite 1 .X 0 := by
    change ∑ k : Fin 1, ((1 : ℝ) : ℂ) • pauliSite 1 .X k = _; simp
  have hY : axisSingleSpinTerm .Y (err1Control 0 .Y) = 0 := by
    change ∑ k : Fin 1, ((0 : ℝ) : ℂ) • pauliSite 1 .Y k = 0; simp
  have hZ : axisSingleSpinTerm .Z (err1Control 0 .Z) = 0 := by
    change ∑ k : Fin 1, ((0 : ℝ) : ℂ) • pauliSite 1 .Z k = 0; simp
  rw [hX, hY, hZ, smul_zero, yoshidaThreeStep_single_left]
  congr 1; ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring

lemma leftOrderedProd_err1Control_printed (N : ℕ) :
    TauCeti.leftOrderedProd (N - 1)
        (fun k ↦ modifiedYoshidaStep err1Control (zeroTensor 1)
          (((k + 1 : ℕ) : ℝ) * (1 / (N : ℝ))) (1 / (N : ℝ))) =
      NormedSpace.exp ((-Complex.I * ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) •
        pauliSite 1 .X 0) := by
  simp_rw [modifiedYoshidaStep_err1Control]
  rw [leftOrderedProd_exp_const]; congr 2; push_cast; ring

/-- On the smooth $M = 1$ constant-field Hamiltonian $\mathcal{H} \equiv X_0$ ($\rho = 1$,
$\gamma = 0$, $\gamma_2 = 0$, $T = 1$), omitting the $n = 0$ factor from the $N$-step modified
Yoshida product incurs error $\ge \frac{1}{2 N}$, violating any $O(h^4)$ bound as $N \to \infty$. -/
theorem erratum1_thm5_lower_index_refutation (c : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < h₀ ∧
      c * 1 * (1 ^ 4 + (1 : ℝ) * 0 * 1 * ((1 : ℝ) * 0 + 1 ^ 2) + 0 * 1 ^ 3) *
          (1 / (N : ℝ)) ^ 4 <
        ‖TauCeti.linearPropagator (schrodingerGen err1Control (zeroTensor 1)) 1 0 -
          TauCeti.leftOrderedProd (N - 1)
            (fun k ↦ modifiedYoshidaStep err1Control (zeroTensor 1)
              (((k + 1 : ℕ) : ℝ) * (1 / (N : ℝ))) (1 / (N : ℝ)))‖ := by
  let _ : NormedAlgebra ℚ (QubitMat 1) := TauCeti.normedAlgebraRatOfReal
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max (1 / h₀) (2 * max c 0 + 1)))
  have hN2 : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by
    by_contra hlt; have : (N : ℝ) = 0 := by exact_mod_cast (by omega : N = 0)
    linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith
  have hh_lt : 1 / (N : ℝ) < h₀ := by
    have h1 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
    rw [div_lt_iff₀ hNposR]; have := (div_lt_iff₀ hh₀).mp h1; linarith
  have hc_lt : 2 * max c 0 + 1 < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  refine ⟨N, hN1, hh_lt, ?_⟩
  rw [linearPropagator_err1Control, leftOrderedProd_err1Control_printed N]
  set x : ℝ := 1 / (N : ℝ)
  have hx0 : 0 < x := div_pos one_pos hNposR
  have hx1 : x ≤ 1 := by rw [div_le_one hNposR]; linarith
  have hexp_split :
      NormedSpace.exp ((-Complex.I) • pauliSite 1 .X 0) =
        NormedSpace.exp ((-Complex.I * (x : ℂ)) • pauliSite 1 .X 0) *
          NormedSpace.exp ((-Complex.I * ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) •
            pauliSite 1 .X 0) := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
    congr 2
    have hreal : x + ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
      rw [Nat.cast_sub hN1]; dsimp only [x]; field_simp [hNposR.ne']; ring
    have hC : (x : ℂ) + ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, hreal, Complex.ofReal_one]
    linear_combination Complex.I * hC
  have hunit : NormedSpace.exp
      ((-Complex.I * ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) • pauliSite 1 .X 0) ∈
      unitary (QubitMat 1) :=
    NumericalAnalysis.exp_mem_unitary_of_skew (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauliSite_conjTranspose]
      simp [neg_smul])
  rw [hexp_split, show _ * _ - _ =
      (NormedSpace.exp ((-Complex.I * (x : ℂ)) • pauliSite 1 .X 0) - 1) * _ by
        rw [sub_mul, one_mul],
    CStarRing.norm_mul_mem_unitary _ hunit, exp_neg_I_smul_pauliSite .X x]
  have hge : x / 2 ≤ ‖(Real.cos x : ℂ) • (1 : QubitMat 1) -
      (Complex.I * (Real.sin x : ℂ)) • pauliSite 1 .X 0 - 1‖ := by
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      simpa using congrFun h 0
    have hentry := Matrix.norm_apply_le_l2_opNorm
      ((Real.cos x : ℂ) • (1 : QubitMat 1) - (Complex.I * (Real.sin x : ℂ)) • pauliSite 1 .X 0 - 1)
      (fun _ ↦ false) (fun _ ↦ true)
    have hval : ((Real.cos x : ℂ) • (1 : QubitMat 1) -
        (Complex.I * (Real.sin x : ℂ)) • pauliSite 1 .X 0 - 1) (fun _ ↦ false) (fun _ ↦ true) =
        -(Complex.I * (Real.sin x : ℂ)) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne,
        mul_zero, zero_sub, sub_zero, ← siteOp_pauliMat 1 .X 0, siteOp_apply_eq_ite]
      simp [finTwoEquiv]
    rw [hval, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hentry
    have hsin : x / 2 ≤ Real.sin x := by nlinarith [Real.sin_gt_sub_cube hx0, sq_nonneg x]
    rw [abs_of_nonneg (by linarith)] at hentry; exact hsin.trans hentry
  rw [show c * 1 * (1 ^ 4 + (1 : ℝ) * 0 * 1 * ((1 : ℝ) * 0 + 1 ^ 2) + 0 * 1 ^ 3) * x ^ 4 =
      c * x ^ 4 by ring]
  have hlt : c * x ^ 4 < x / 2 := by
    have hN2sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    have hcx := mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity : 0 ≤ x ^ 3)
    have hmax : max c 0 * x ^ 3 < 1 / 2 := by
      rw [show x ^ 3 = 1 / (N : ℝ) ^ 3 by dsimp only [x]; rw [div_pow, one_pow], mul_one_div,
        div_lt_div_iff₀ (pow_pos hNposR 3) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hcx hmax) hx0
    linarith [show c * x ^ 4 = (c * x ^ 3) * x by ring]
  exact lt_of_lt_of_le hlt hge

/-! ### 2. Erratum 2: Norm Scaling Exponent $k$ vs. $k + 1$ and $\rho^4$ vs. $\rho^5$ -/

/-- Skew-Hermitian single-qubit Pauli-$X$ generator $A_0 = -i X_0$. -/
noncomputable def err2A : QubitMat 1 := (-Complex.I) • pauliSite 1 .X 0

/-- Zero single-qubit generator $B_0 = 0$. -/
def err2B : QubitMat 1 := 0

/-- Skew-Hermitian single-qubit Pauli-$Y$ generator $C_0 = -i Y_0$. -/
noncomputable def err2C : QubitMat 1 := (-Complex.I) • pauliSite 1 .Y 0

private lemma real_smul_neg_I {M : ℕ} (t : ℝ) (A : QubitMat M) :
    t • ((-Complex.I) • A) = (-Complex.I * (t : ℂ)) • A := by
  ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring

private lemma err2_skew_norms :
    star err2A = -err2A ∧ star err2B = -err2B ∧ star err2C = -err2C ∧
      ‖err2A‖ = 1 ∧ ‖err2B‖ = 0 ∧ ‖err2C‖ = 1 := by
  have hsk : ∀ α : PauliAxis,
      star ((-Complex.I) • pauliSite 1 α 0) = -((-Complex.I) • pauliSite 1 α 0) := fun α ↦ by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauliSite_conjTranspose]
    simp [neg_smul]
  have hnm : ∀ α : PauliAxis, ‖(-Complex.I) • pauliSite 1 α 0‖ = 1 := fun α ↦ by
    rw [norm_smul, norm_neg, Complex.norm_I, norm_pauliSite, one_mul]
  exact ⟨hsk .X, by simp [err2B], hsk .Y, hnm .X, by simp [err2B], hnm .Y⟩

private lemma strangThreeStep_err2 (t : ℝ) :
    NumericalAnalysis.strangThreeStep err2A err2B err2C t =
      ((Real.cos t ^ 2 : ℝ) : ℂ) • (1 : QubitMat 1) -
        (Complex.I * ((Real.cos t * Real.sin t : ℝ) : ℂ)) • pauliSite 1 .X 0 -
        (Complex.I * (Real.sin t : ℂ)) • pauliSite 1 .Y 0 := by
  rw [NumericalAnalysis.strangThreeStep_def, err2A, err2B, err2C, smul_zero, NormedSpace.exp_zero,
    mul_one, real_smul_neg_I, real_smul_neg_I, exp_neg_I_smul_pauliSite .X (t / 2),
    exp_neg_I_smul_pauliSite .Y t, ← siteOp_pauliMat 1 .X 0, ← siteOp_pauliMat 1 .Y 0,
    ← siteOp_one (M := 1) 0]
  simp only [← siteOp_smul, ← siteOp_sub, siteOp_mul_same]; congr 1
  have hpyth := Complex.cos_sq_add_sin_sq ((t : ℂ) / 2)
  have hcosC : Complex.cos (t : ℂ) =
      Complex.cos ((t : ℂ) / 2) ^ 2 - Complex.sin ((t : ℂ) / 2) ^ 2 := by
    have h2 := Complex.cos_two_mul ((t : ℂ) / 2)
    rw [show 2 * ((t : ℂ) / 2) = (t : ℂ) by ring] at h2; linear_combination h2 + hpyth
  have hsinC : Complex.sin (t : ℂ) =
      2 * Complex.sin ((t : ℂ) / 2) * Complex.cos ((t : ℂ) / 2) := by
    have h2 := Complex.sin_two_mul ((t : ℂ) / 2)
    rwa [show 2 * ((t : ℂ) / 2) = (t : ℂ) by ring] at h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -Complex.cos (t : ℂ) * hcosC +
      Complex.cos (t : ℂ) * Complex.sin ((t : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination Complex.I * Complex.cos (t : ℂ) * hsinC +
      Complex.I ^ 2 * Complex.sin (t : ℂ) * hpyth -
      Complex.I ^ 2 * Complex.sin (t : ℂ) * Complex.sin ((t : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination Complex.I * Complex.cos (t : ℂ) * hsinC -
      Complex.I ^ 2 * Complex.sin (t : ℂ) * hpyth +
      Complex.I ^ 2 * Complex.sin (t : ℂ) * Complex.sin ((t : ℂ) / 2) ^ 2 * Complex.I_sq
  · linear_combination -Complex.cos (t : ℂ) * hcosC +
      Complex.cos (t : ℂ) * Complex.sin ((t : ℂ) / 2) ^ 2 * Complex.I_sq

private lemma exp_err2_eq (t : ℝ) :
    NormedSpace.exp (t • (err2A + err2B + err2C)) =
      (Real.cos (Real.sqrt (t ^ 2 + t ^ 2 + 0 ^ 2)) : ℂ) • (1 : QubitMat 1) -
        (Complex.I *
          ((if Real.sqrt (t ^ 2 + t ^ 2 + 0 ^ 2) = 0 then 1
            else Real.sin (Real.sqrt (t ^ 2 + t ^ 2 + 0 ^ 2)) /
              Real.sqrt (t ^ 2 + t ^ 2 + 0 ^ 2) : ℝ) : ℂ)) •
          ((t : ℂ) • pauliSite 1 .X 0 + (t : ℂ) • pauliSite 1 .Y 0) := by
  have harg : t • (err2A + err2B + err2C) =
      siteOp (0 : Fin 1) ((-Complex.I) •
        ((t : ℂ) • pauliMat .X + (t : ℂ) • pauliMat .Y + ((0 : ℝ) : ℂ) • pauliMat .Z)) := by
    rw [err2A, err2B, err2C, add_zero, ← siteOp_pauliMat 1 .X 0, ← siteOp_pauliMat 1 .Y 0]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, siteOp_smul, siteOp_add]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]; ring
  rw [harg, exp_siteOp, exp_neg_I_smul_pauliLinComb]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, siteOp_sub, siteOp_smul, siteOp_add,
    siteOp_one, siteOp_pauliMat]

private lemma exp_err2_apply_offdiag_re_eq_im (t : ℝ) :
    (NormedSpace.exp (t • (err2A + err2B + err2C)) (fun _ ↦ false) (fun _ ↦ true)).re =
      (NormedSpace.exp (t • (err2A + err2B + err2C)) (fun _ ↦ false) (fun _ ↦ true)).im := by
  rw [exp_err2_eq]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.one_apply_ne hne, mul_zero, zero_sub, ← siteOp_pauliMat 1 _ 0, siteOp_apply_eq_ite]
  simp [finTwoEquiv]

private lemma err2_trotter_defect_ne :
    NormedSpace.exp ((Real.pi / 2) • (err2A + err2B + err2C)) ≠
      NumericalAnalysis.trotterThreeStep err2A err2B err2C (Real.pi / 2) := by
  intro heq
  have him := congrArg (fun M : QubitMat 1 ↦ (M (fun _ ↦ false) (fun _ ↦ false)).im) heq
  have hdiag : (NormedSpace.exp ((Real.pi / 2) • (err2A + err2B + err2C))
      (fun _ ↦ false) (fun _ ↦ false)).im = 0 := by
    rw [exp_err2_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, ← siteOp_pauliMat 1 _ 0, siteOp_apply_eq_ite]
    simp [finTwoEquiv]
  rw [hdiag, NumericalAnalysis.trotterThreeStep_def, err2A, err2B, err2C, smul_zero,
    NormedSpace.exp_zero, mul_one, real_smul_neg_I, real_smul_neg_I,
    exp_neg_I_smul_pauliSite .X (Real.pi / 2), exp_neg_I_smul_pauliSite .Y (Real.pi / 2),
    Real.cos_pi_div_two, Real.sin_pi_div_two] at him
  simp only [Complex.ofReal_zero, zero_smul, zero_sub, Complex.ofReal_one, mul_one,
    ← siteOp_pauliMat 1 _ 0, ← siteOp_neg, ← siteOp_smul, siteOp_mul_same,
    siteOp_apply_eq_ite] at him
  simp [Matrix.mul_apply, Fin.sum_univ_two, finTwoEquiv] at him

private lemma err2_strang_defect_ne :
    NormedSpace.exp ((Real.pi / 2) • (err2A + err2B + err2C)) ≠
      NumericalAnalysis.strangThreeStep err2A err2B err2C (Real.pi / 2) := by
  intro heq
  have hre := exp_err2_apply_offdiag_re_eq_im (Real.pi / 2)
  rw [heq, strangThreeStep_err2, Real.cos_pi_div_two, Real.sin_pi_div_two,
    show (((0 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : QubitMat 1) -
        (Complex.I * ((0 * 1 : ℝ) : ℂ)) • pauliSite 1 .X 0 -
        (Complex.I * ((1 : ℝ) : ℂ)) • pauliSite 1 .Y 0 = (-Complex.I) • pauliSite 1 .Y 0 by simp,
    ← siteOp_pauliMat 1 .Y 0] at hre
  simp [siteOp_apply_eq_ite, finTwoEquiv] at hre

private lemma err2_yoshida_defect_ne :
    NormedSpace.exp ((Real.pi / NumericalAnalysis.yoshidaX) • (err2A + err2B + err2C)) ≠
      NumericalAnalysis.yoshidaThreeStep err2A err2B err2C
        (Real.pi / NumericalAnalysis.yoshidaX) := by
  set h₀ : ℝ := Real.pi / NumericalAnalysis.yoshidaX
  have hxpos := NumericalAnalysis.yoshidaX_pos
  have hxh : NumericalAnalysis.yoshidaX * h₀ = Real.pi := mul_div_cancel₀ Real.pi hxpos.ne'
  have hydiv : NumericalAnalysis.yoshidaY / NumericalAnalysis.yoshidaX =
      -((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hx := NumericalAnalysis.yoshidaX_def
    have hden : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hx; linarith
    rw [NumericalAnalysis.yoshidaY_def, hx]; field_simp [hden]; ring
  have hyh : NumericalAnalysis.yoshidaY * h₀ = -((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) := by
    dsimp only [h₀]; rw [mul_div_assoc', mul_div_right_comm, hydiv]; ring
  have hstrang_pi : NumericalAnalysis.strangThreeStep err2A err2B err2C Real.pi = 1 := by
    rw [strangThreeStep_err2, Real.cos_pi, Real.sin_pi]; simp
  intro heq
  have hre := exp_err2_apply_offdiag_re_eq_im h₀
  rw [heq, NumericalAnalysis.yoshidaThreeStep_def, hxh, hstrang_pi, one_mul, mul_one,
    strangThreeStep_err2] at hre
  set θ : ℝ := NumericalAnalysis.yoshidaY * h₀
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  have hval :
      (((Real.cos θ ^ 2 : ℝ) : ℂ) • (1 : QubitMat 1) -
          (Complex.I * ((Real.cos θ * Real.sin θ : ℝ) : ℂ)) • pauliSite 1 .X 0 -
          (Complex.I * (Real.sin θ : ℂ)) • pauliSite 1 .Y 0)
        (fun _ ↦ false) (fun _ ↦ true) =
        ((-Real.sin θ : ℝ) : ℂ) + ((-(Real.cos θ * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    have hX : pauliSite 1 .X 0 (fun _ ↦ false) (fun _ ↦ true) = 1 := by
      rw [← siteOp_pauliMat 1 .X 0, siteOp_apply_eq_ite]; simp [finTwoEquiv]
    have hY : pauliSite 1 .Y 0 (fun _ ↦ false) (fun _ ↦ true) = -Complex.I := by
      rw [← siteOp_pauliMat 1 .Y 0, siteOp_apply_eq_ite]; simp [finTwoEquiv]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne,
      mul_zero, zero_sub, hX, hY, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  rw [hval] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add] at hre
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα_gt1 : 1 < α := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hα_lt2 : α < 2 := by
    rw [show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin (α * Real.pi - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := by
    rw [show θ = -(α * Real.pi) from hyh, Real.sin_neg]
    have := Real.sin_add_pi (α * Real.pi - Real.pi); rw [sub_add_cancel] at this; linarith
  have hcos_eq1 : Real.cos θ = 1 :=
    (mul_eq_zero.mp (by linarith : Real.sin θ * (1 - Real.cos θ) = 0)).elim
      (fun hs ↦ absurd hs hsin_ne) (fun hc ↦ by linarith)
  have hpyth := Real.sin_sq_add_cos_sq θ; rw [hcos_eq1] at hpyth
  exact hsin_ne (sq_eq_zero_iff.mp (by linarith))

private lemma err2_scaling_step_aux {S : QubitMat 1 → QubitMat 1 → QubitMat 1 → ℝ → QubitMat 1}
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hscale : ∀ lam : ℝ, 0 < lam →
      S (lam • err2A) (lam • err2B) (lam • err2C) (h₀ / lam) = S err2A err2B err2C h₀)
    (hne : NormedSpace.exp (h₀ • (err2A + err2B + err2C)) ≠ S err2A err2B err2C h₀)
    (k : ℕ) (c_tilde : ℝ) {h_max : ℝ} (hh_max : 0 < h_max) :
    ∃ A B C : QubitMat 1, ∃ h : ℝ,
      star A = -A ∧ star B = -B ∧ star C = -C ∧ 0 < h ∧ h < h_max ∧
      c_tilde * (max ‖A‖ (max ‖B‖ ‖C‖)) ^ k * h ^ (k + 1) <
        ‖NormedSpace.exp (h • (A + B + C)) - S A B C h‖ := by
  obtain ⟨hAs, hBs, hCs, hAn, hBn, hCn⟩ := err2_skew_norms
  set δ : ℝ := ‖NormedSpace.exp (h₀ • (err2A + err2B + err2C)) - S err2A err2B err2C h₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set lam : ℝ := max 1 (max (h₀ / h_max + 1) (max c_tilde 0 * h₀ ^ (k + 1) / δ + 1))
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlam_h : h₀ / h_max < lam :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have hlam_c : max c_tilde 0 * h₀ ^ (k + 1) / δ < lam :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨lam • err2A, lam • err2B, lam • err2C, h₀ / lam,
    by rw [star_smul, star_trivial, hAs, smul_neg],
    by rw [star_smul, star_trivial, hBs, smul_neg],
    by rw [star_smul, star_trivial, hCs, smul_neg], div_pos hh₀ hlam_pos, ?_, ?_⟩
  · rw [div_lt_iff₀ hlam_pos]; have := (div_lt_iff₀ hh_max).mp hlam_h; linarith
  · rw [show max ‖lam • err2A‖ (max ‖lam • err2B‖ ‖lam • err2C‖) = lam by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, hAn, hBn, hCn,
          mul_one, mul_zero, max_eq_right hlam_pos.le, max_self],
      show NormedSpace.exp ((h₀ / lam) • (lam • err2A + lam • err2B + lam • err2C)) =
          NormedSpace.exp (h₀ • (err2A + err2B + err2C)) by
        congr 1; rw [← smul_add, ← smul_add, smul_smul, div_mul_cancel₀ h₀ hlam_pos.ne'],
      hscale lam hlam_pos, mul_assoc,
      show lam ^ k * (h₀ / lam) ^ (k + 1) = h₀ ^ (k + 1) / lam by
        rw [div_pow, pow_succ]; field_simp [hlam_pos.ne']; ring]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left c_tilde 0)
      (by positivity : 0 ≤ h₀ ^ (k + 1) / lam)
    have h2 : max c_tilde 0 * (h₀ ^ (k + 1) / lam) < δ := by
      rw [← mul_div_assoc, div_lt_iff₀ hlam_pos]; have := (div_lt_iff₀ hδ).mp hlam_c; linarith
    exact lt_of_le_of_lt h1 h2

/-- For three-operator Trotter splitting ($k = 1$), no universal constant $\tilde{c}$ and
step-size threshold $h_{\max} > 0$ support a bound
$\tilde{c} \max\{\|A\|, \|B\|, \|C\|\}^1 h^2$ on skew-Hermitian single-qubit generators. -/
theorem erratum2_splitting_error_trotter_refutation (c_tilde : ℝ) {h_max : ℝ} (hh_max : 0 < h_max) :
    ∃ A B C : QubitMat 1, ∃ h : ℝ,
      star A = -A ∧ star B = -B ∧ star C = -C ∧ 0 < h ∧ h < h_max ∧
      c_tilde * (max ‖A‖ (max ‖B‖ ‖C‖)) ^ 1 * h ^ 2 <
        ‖NormedSpace.exp (h • (A + B + C)) - NumericalAnalysis.trotterThreeStep A B C h‖ :=
  err2_scaling_step_aux (S := NumericalAnalysis.trotterThreeStep) (by positivity)
    (fun lam hlam ↦ by
      simp only [NumericalAnalysis.trotterThreeStep_def, smul_smul, div_mul_cancel₀ _ hlam.ne'])
    err2_trotter_defect_ne 1 c_tilde hh_max

/-- For three-operator Strang splitting ($k = 2$), no universal constant $\tilde{c}$ and
step-size threshold $h_{\max} > 0$ support a bound
$\tilde{c} \max\{\|A\|, \|B\|, \|C\|\}^2 h^3$ on skew-Hermitian single-qubit generators. -/
theorem erratum2_splitting_error_strang_refutation (c_tilde : ℝ) {h_max : ℝ} (hh_max : 0 < h_max) :
    ∃ A B C : QubitMat 1, ∃ h : ℝ,
      star A = -A ∧ star B = -B ∧ star C = -C ∧ 0 < h ∧ h < h_max ∧
      c_tilde * (max ‖A‖ (max ‖B‖ ‖C‖)) ^ 2 * h ^ 3 <
        ‖NormedSpace.exp (h • (A + B + C)) - NumericalAnalysis.strangThreeStep A B C h‖ :=
  err2_scaling_step_aux (S := NumericalAnalysis.strangThreeStep) (by positivity)
    (fun lam hlam ↦ by
      simp only [NumericalAnalysis.strangThreeStep_def, smul_smul]
      rw [show Real.pi / 2 / lam / 2 * lam = Real.pi / 2 / 2 by field_simp [hlam.ne'],
        div_mul_cancel₀ _ hlam.ne'])
    err2_strang_defect_ne 2 c_tilde hh_max

/-- For three-operator fourth-order Yoshida splitting ($k = 4$), no universal constant $\tilde{c}$
and step-size threshold $h_{\max} > 0$ support a bound
$\tilde{c} \max\{\|A\|, \|B\|, \|C\|\}^4 h^5$ on skew-Hermitian single-qubit generators. -/
theorem erratum2_splitting_error_yoshida_refutation (c_tilde : ℝ) {h_max : ℝ} (hh_max : 0 < h_max) :
    ∃ A B C : QubitMat 1, ∃ h : ℝ,
      star A = -A ∧ star B = -B ∧ star C = -C ∧ 0 < h ∧ h < h_max ∧
      c_tilde * (max ‖A‖ (max ‖B‖ ‖C‖)) ^ 4 * h ^ 5 <
        ‖NormedSpace.exp (h • (A + B + C)) - NumericalAnalysis.yoshidaThreeStep A B C h‖ :=
  err2_scaling_step_aux (S := NumericalAnalysis.yoshidaThreeStep)
    (div_pos Real.pi_pos NumericalAnalysis.yoshidaX_pos)
    (fun lam hlam ↦ by rw [yoshidaThreeStep_scale, mul_div_cancel₀ _ hlam.ne'])
    err2_yoshida_defect_ne 4 c_tilde hh_max

/-- Constant single-spin $X + Y$ control scaled by $\lambda$ on $M = 1$ qubit. -/
def err2Control (lam : ℝ) : ℝ → SpinVec 1 ℝ :=
  fun _ α _ ↦ match α with | .X => lam | .Y => lam | .Z => 0

lemma norm_fullHam_err2Control {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    ‖fullHam (err2Control lam) (zeroTensor 1) t‖ = Real.sqrt 2 * lam := by
  rw [fullHam_zeroTensor, norm_singleSpinTerm_eq_sum_siteNorm, Fin.sum_univ_one]
  change Real.sqrt (lam ^ 2 + lam ^ 2 + 0 ^ 2) = Real.sqrt 2 * lam
  rw [show lam ^ 2 + lam ^ 2 + 0 ^ 2 = 2 * lam ^ 2 by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hlam]

/-- On the smooth constant-field family $\mathcal{H}_\lambda \equiv \lambda (X_0 + Y_0)$
($\rho = \sqrt{2} \lambda$, $\gamma = 0$, $\gamma_2 = 0$), even starting at $n = 0$ ($N = 1$), no
universal constant $c$ supports a $c T \rho^4 h^4$ bound across arbitrarily small
$T = h < h_{\max}$. -/
theorem erratum2_thm5_rho4_scaling_refutation (c : ℝ) {h_max : ℝ} (hh_max : 0 < h_max) :
    ∃ lam T ρ : ℝ, 0 < lam ∧ 0 < T ∧ T < h_max ∧ 0 ≤ ρ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖fullHam (err2Control lam) (zeroTensor 1) t‖ ≤ ρ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α k, |deriv (fun s ↦ err2Control lam s α k) t| ≤ 0) ∧
      c * T * (ρ ^ 4 + (1 : ℝ) * 0 * ρ * ((1 : ℝ) * 0 + ρ ^ 2) + 0 * ρ ^ 3) * T ^ 4 <
        ‖TauCeti.linearPropagator (schrodingerGen (err2Control lam) (zeroTensor 1)) T 0 -
          TauCeti.leftOrderedProd 1
            (fun n ↦ modifiedYoshidaStep (err2Control lam) (zeroTensor 1) ((n : ℝ) * T) T)‖ := by
  set h₀ : ℝ := Real.pi / NumericalAnalysis.yoshidaX
  have hh₀ : 0 < h₀ := div_pos Real.pi_pos NumericalAnalysis.yoshidaX_pos
  set δ : ℝ := ‖NormedSpace.exp (h₀ • (err2A + err2B + err2C)) -
      NumericalAnalysis.yoshidaThreeStep err2A err2B err2C h₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr err2_yoshida_defect_ne)
  set lam : ℝ := max 1 (max (h₀ / h_max + 1) (4 * max c 0 * h₀ ^ 5 / δ + 1))
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlam_h : h₀ / h_max < lam :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have hlam_c : 4 * max c 0 * h₀ ^ 5 / δ < lam :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  set T : ℝ := h₀ / lam
  set ρ : ℝ := Real.sqrt 2 * lam
  refine ⟨lam, T, ρ, hlam_pos, div_pos hh₀ hlam_pos, ?_, by positivity,
    fun t _ ↦ le_of_eq (norm_fullHam_err2Control hlam_pos.le t),
    fun t _ α k ↦ by change |deriv (fun _ : ℝ ↦ err2Control lam 0 α k) t| ≤ 0; simp, ?_⟩
  · rw [div_lt_iff₀ hlam_pos]; have := (div_lt_iff₀ hh_max).mp hlam_h; linarith
  · have hgen : schrodingerGen (err2Control lam) (zeroTensor 1) =
        fun _ ↦ lam • (err2A + err2B + err2C) := by
      ext t i j; change ((-Complex.I) • fullHam (err2Control lam) (zeroTensor 1) t) i j = _
      rw [fullHam_zeroTensor]
      change ((-Complex.I) • ∑ α : PauliAxis, ∑ k : Fin 1,
          (err2Control lam t α k : ℂ) • pauliSite 1 α k) i j = _
      rw [sum_pauliAxis]
      simp only [err2Control, Fin.sum_univ_one, Complex.ofReal_zero, zero_smul, add_zero,
        err2A, err2B, err2C, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
      ring
    have hprop : TauCeti.linearPropagator (schrodingerGen (err2Control lam) (zeroTensor 1)) T 0 =
        NormedSpace.exp (h₀ • (err2A + err2B + err2C)) := by
      rw [hgen, TauCeti.linearPropagator_const, sub_zero, smul_smul,
        div_mul_cancel₀ h₀ hlam_pos.ne']
    have hprod : TauCeti.leftOrderedProd 1
          (fun n ↦ modifiedYoshidaStep (err2Control lam) (zeroTensor 1) ((n : ℝ) * T) T) =
        NumericalAnalysis.yoshidaThreeStep err2A err2B err2C h₀ := by
      rw [TauCeti.leftOrderedProd_succ, TauCeti.leftOrderedProd_zero, mul_one]
      change modifiedYoshidaStep (fun _ ↦ err2Control lam 0) (zeroTensor 1) _ T = _
      rw [modifiedYoshidaStep_const_zeroTensor]
      have hX : (-Complex.I) • axisSingleSpinTerm .X (err2Control lam 0 .X) = lam • err2A := by
        change (-Complex.I) • ∑ k : Fin 1, (lam : ℂ) • pauliSite 1 .X k = _
        rw [Fin.sum_univ_one, err2A, real_smul_neg_I, smul_smul]
      have hZ : (-Complex.I) • axisSingleSpinTerm .Z (err2Control lam 0 .Z) = lam • err2B := by
        change (-Complex.I) • ∑ k : Fin 1, ((0 : ℝ) : ℂ) • pauliSite 1 .Z k = _; simp [err2B]
      have hY : (-Complex.I) • axisSingleSpinTerm .Y (err2Control lam 0 .Y) = lam • err2C := by
        change (-Complex.I) • ∑ k : Fin 1, (lam : ℂ) • pauliSite 1 .Y k = _
        rw [Fin.sum_univ_one, err2C, real_smul_neg_I, smul_smul]
      rw [hX, hZ, hY, yoshidaThreeStep_scale]; dsimp only [T]; rw [mul_div_cancel₀ _ hlam_pos.ne']
    rw [hprop, hprod]
    have hρ4 : ρ ^ 4 = 4 * lam ^ 4 := by
      dsimp only [ρ]; rw [mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [show c * T * (ρ ^ 4 + (1 : ℝ) * 0 * ρ * ((1 : ℝ) * 0 + ρ ^ 2) + 0 * ρ ^ 3) * T ^ 4 =
        c * (4 * h₀ ^ 5 / lam) by rw [hρ4]; dsimp only [T]; field_simp [hlam_pos.ne']; ring]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity : 0 ≤ 4 * h₀ ^ 5 / lam)
    have h2 : max c 0 * (4 * h₀ ^ 5 / lam) < δ := by
      rw [show max c 0 * (4 * h₀ ^ 5 / lam) = (4 * max c 0 * h₀ ^ 5) / lam by ring,
        div_lt_iff₀ hlam_pos]; have := (div_lt_iff₀ hδ).mp hlam_c; linarith
    exact lt_of_le_of_lt h1 h2

/-! ### 3. Erratum 3: Missing Second-Derivative Dependence $\gamma_2$ -/

/-- Smooth oscillatory single-qubit control family
$\mathbf{e}_\omega(t) = (\omega^{-1} \cos(\omega t), 0, 1)$. -/
noncomputable def err3Control (ω : ℝ) : ℝ → SpinVec 1 ℝ :=
  fun t α _ ↦ match α with
    | .X => Real.cos (ω * t) / ω
    | .Y => 0
    | .Z => 1

lemma err3Control_contDiff (ω : ℝ) (α : PauliAxis) (k : Fin 1) :
    ContDiff ℝ 2 (fun t ↦ err3Control ω t α k) := by
  cases α with
  | X => exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const ω
  | Y => exact contDiff_const
  | Z => exact contDiff_const

lemma fullHam_err3Control (ω t : ℝ) :
    fullHam (err3Control ω) (zeroTensor 1) t =
      ((Real.cos (ω * t) / ω : ℝ) : ℂ) • pauliSite 1 .X 0 + pauliSite 1 .Z 0 := by
  rw [fullHam_zeroTensor]
  change ∑ α : PauliAxis, ∑ k : Fin 1, (err3Control ω t α k : ℂ) • pauliSite 1 α k = _
  rw [sum_pauliAxis]; simp [err3Control]

lemma norm_fullHam_err3Control_le {ω : ℝ} (hω : 1 ≤ ω) (t : ℝ) :
    ‖fullHam (err3Control ω) (zeroTensor 1) t‖ ≤ 2 := by
  rw [fullHam_err3Control]
  have h1 : ‖((Real.cos (ω * t) / ω : ℝ) : ℂ) • pauliSite 1 .X 0‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_pauliSite, mul_one,
      abs_div, abs_of_pos (by linarith : 0 < ω), div_le_one (by linarith)]
    exact (Real.abs_cos_le_one (ω * t)).trans hω
  exact (norm_add_le _ _).trans (by rw [norm_pauliSite]; linarith)

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
  have h := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  simpa [Function.comp_def, mul_comm, mul_assoc] using h

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  have h := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  simpa [Function.comp_def, mul_comm, mul_assoc] using h

lemma abs_deriv_err3Control_le {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (α : PauliAxis) (k : Fin 1) :
    |deriv (fun s ↦ err3Control ω s α k) t| ≤ 1 := by
  cases α with
  | X =>
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s) / ω) (-Real.sin (ω * t)) t := by
      simpa [neg_mul, neg_div, mul_div_cancel_left₀ _ hω] using
        (hasDerivAt_cos_mul ω t).div_const ω
    change |deriv (fun s : ℝ ↦ Real.cos (ω * s) / ω) t| ≤ 1
    rw [hd.deriv, abs_neg]; exact Real.abs_sin_le_one (ω * t)
  | Y => change |deriv (fun _ : ℝ ↦ (0 : ℝ)) t| ≤ 1; simp
  | Z => change |deriv (fun _ : ℝ ↦ (1 : ℝ)) t| ≤ 1; simp

private lemma integral_cos_mul_zero_eq {ω b : ℝ} (hω : ω ≠ 0) :
    (∫ x in (0 : ℝ)..b, Real.cos (ω * x)) = Real.sin (ω * b) / ω := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * x)) x := fun x _ ↦ by
    simpa [mul_div_cancel_left₀ _ hω] using (hasDerivAt_sin_mul ω x).div_const ω
  have hc : Continuous (fun x : ℝ ↦ Real.cos (ω * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 b)]; simp

private lemma integral_sin_mul_period {ω h : ℝ} (hω : ω ≠ 0) (hper : ω * h = 2 * Real.pi) :
    (∫ x in (0 : ℝ)..h, Real.sin (ω * x)) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * x)) x := fun x _ ↦ by
    simpa [neg_mul, neg_neg, mul_div_cancel_left₀ _ hω] using
      ((hasDerivAt_cos_mul ω x).neg).div_const ω
  have hc : Continuous (fun x : ℝ ↦ Real.sin (ω * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 h), hper,
    Real.cos_two_pi]; simp

private lemma integral_linear_mul_cos_period {ω h a : ℝ} (hω : ω ≠ 0)
    (hper : ω * h = 2 * Real.pi) :
    (∫ x in (0 : ℝ)..h, (x - a) * Real.cos (ω * x)) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s : ℝ ↦ (s - a) * Real.sin (ω * s) / ω + Real.cos (ω * s) / ω ^ 2)
        ((x - a) * Real.cos (ω * x)) x := fun x _ ↦ by
    have hsum := (((hasDerivAt_id x).sub_const a).mul (hasDerivAt_sin_mul ω x)).div_const ω
      |>.add ((hasDerivAt_cos_mul ω x).div_const (ω ^ 2))
    convert hsum using 1
    · funext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · dsimp only [id_eq]; field_simp [hω]; ring
  have hc : Continuous (fun x : ℝ ↦ (x - a) * Real.cos (ω * x)) :=
    (continuous_id.sub continuous_const).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 h), hper,
    Real.sin_two_pi, Real.cos_two_pi]; simp

private lemma err3_step_integrals {N : ℕ} (hN : 0 < N) (n : ℕ) :
    let h := 1 / (N : ℝ)
    let ω := 2 * Real.pi * (N : ℝ)
    let tₙ := (n : ℝ) * h
    let v : SpinVec 1 ℝ := fun α _ ↦ match α with | .X => 0 | .Y => 0 | .Z => h
    muVec (err3Control ω) tₙ h = v ∧ uVec (err3Control ω) tₙ h = 0 ∧
      rVec (err3Control ω) tₙ h = v := by
  intro h ω tₙ v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hω : ω ≠ 0 := by dsimp only [ω]; positivity
  have hper : ω * h = 2 * Real.pi := by dsimp only [ω, h]; field_simp [hNpos.ne']
  have hshift : ∀ ζ : ℝ, Real.cos (ω * (tₙ + ζ)) = Real.cos (ω * ζ) := fun ζ ↦ by
    rw [show ω * (tₙ + ζ) = ω * ζ + (n : ℕ) * (2 * Real.pi) by
      dsimp only [ω, tₙ, h]; field_simp [hNpos.ne']; ring]
    exact Real.cos_periodic.nat_mul n (ω * ζ)
  have hmu : muVec (err3Control ω) tₙ h = v := by
    ext α k; rw [muVec_def]
    cases α with
    | X =>
      change (∫ ζ in (0 : ℝ)..h, Real.cos (ω * (tₙ + ζ)) / ω) = 0
      simp_rw [hshift, intervalIntegral.integral_div, integral_cos_mul_zero_eq hω, hper,
        Real.sin_two_pi, zero_div]
    | Y => change (∫ _ in (0 : ℝ)..h, (0 : ℝ)) = 0; simp
    | Z => change (∫ _ in (0 : ℝ)..h, (1 : ℝ)) = h; simp
  have hu : uVec (err3Control ω) tₙ h = 0 := by
    ext α k; rw [uVec_def, Pi.zero_apply, Pi.zero_apply]
    cases α with
    | X =>
      change -(1 / 2 : ℝ) * (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * (Real.cos (ω * (tₙ + ζ)) / ω)) = 0
      have hrew : (fun ζ : ℝ ↦ (ζ - h / 2) * (Real.cos (ω * (tₙ + ζ)) / ω)) =
          fun ζ ↦ ((ζ - h / 2) * Real.cos (ω * ζ)) / ω := by ext ζ; rw [hshift]; ring
      rw [hrew, intervalIntegral.integral_div, integral_linear_mul_cos_period hω hper,
        zero_div, mul_zero]
    | Y => change -(1 / 2 : ℝ) * (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * 0) = 0; simp
    | Z =>
      change -(1 / 2 : ℝ) * (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * 1) = 0
      simp only [mul_one, integral_sub_half, mul_zero]
  have hr : rVec (err3Control ω) tₙ h = v := by
    ext α k; rw [rVec_def, hmu]
    suffices h0 : (∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ,
        wedgeProd (err3Control ω) (err3Control ω) (tₙ + ξ) (tₙ + ζ) α k) = 0 by rw [h0, sub_zero]
    cases α with
    | X =>
      simp [show ∀ ξ ζ : ℝ, wedgeProd (err3Control ω) (err3Control ω) (tₙ + ξ) (tₙ + ζ) .X k = 0
        from fun _ _ ↦ by change (0 : ℝ) * 1 - 1 * 0 = 0; ring]
    | Z =>
      simp [show ∀ ξ ζ : ℝ, wedgeProd (err3Control ω) (err3Control ω) (tₙ + ξ) (tₙ + ζ) .Z k = 0
        from fun _ _ ↦ by change _ * (0 : ℝ) - (0 : ℝ) * _ = 0; ring]
    | Y =>
      have hinner : ∀ ζ : ℝ,
          (∫ ξ in (0 : ℝ)..ζ, wedgeProd (err3Control ω) (err3Control ω) (tₙ + ξ) (tₙ + ζ) .Y k) =
          (ζ * Real.cos (ω * ζ) - Real.sin (ω * ζ) / ω) / ω := fun ζ ↦ by
        have hrew : (fun ξ : ℝ ↦
              wedgeProd (err3Control ω) (err3Control ω) (tₙ + ξ) (tₙ + ζ) .Y k) =
            fun ξ ↦ (Real.cos (ω * ζ) - Real.cos (ω * ξ)) / ω := by
          ext ξ
          change 1 * (Real.cos (ω * (tₙ + ζ)) / ω) - (Real.cos (ω * (tₙ + ξ)) / ω) * 1 = _
          rw [hshift, hshift]; ring
        have hc : Continuous (fun ξ : ℝ ↦ Real.cos (ω * ξ)) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        rw [hrew, intervalIntegral.integral_div,
          intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 ζ)
            (hc.intervalIntegrable 0 ζ),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos_mul_zero_eq hω]
      simp_rw [hinner]
      have hc1 : Continuous (fun ζ : ℝ ↦ ζ * Real.cos (ω * ζ)) :=
        continuous_id.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hc2 : Continuous (fun ζ : ℝ ↦ Real.sin (ω * ζ) / ω) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ω
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h) (hc2.intervalIntegrable 0 h),
        intervalIntegral.integral_div, integral_sin_mul_period hω hper, zero_div, sub_zero]
      have hz := integral_linear_mul_cos_period (a := 0) hω hper
      simp only [sub_zero] at hz; rw [hz, zero_div]
  exact ⟨hmu, hu, hr⟩

private lemma err3_leftOrderedProds_eq {N : ℕ} (hN : 0 < N) :
    let h := 1 / (N : ℝ)
    let ω := 2 * Real.pi * (N : ℝ)
    TauCeti.leftOrderedProd N
        (fun n ↦ NormedSpace.exp (theta2 (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h)) =
      NormedSpace.exp ((-Complex.I) • pauliSite 1 .Z 0) ∧
    TauCeti.leftOrderedProd N
        (fun n ↦ modifiedYoshidaStep (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h) =
      NormedSpace.exp ((-Complex.I) • pauliSite 1 .Z 0) := by
  intro h ω
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcont : ∀ α k, Continuous (fun t ↦ err3Control ω t α k) :=
    fun α k ↦ (err3Control_contDiff ω α k).continuous
  have htheta : ∀ n : ℕ, theta2 (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h =
      (-Complex.I * (h : ℂ)) • pauliSite 1 .Z 0 := fun n ↦ by
    obtain ⟨_, _, hr⟩ := err3_step_integrals hN n
    rw [theta2_eq hcont, interactionOp_zeroTensor, mul_zero, zero_mul, sub_zero, add_zero,
      commonStructure_zeroTensor, hr]
    change (-Complex.I) • ∑ α : PauliAxis, ∑ k : Fin 1, _ = _
    rw [sum_pauliAxis]
    simp only [Fin.sum_univ_one, Complex.ofReal_zero, zero_smul, zero_add, smul_smul]; rfl
  have hmod : ∀ n : ℕ, modifiedYoshidaStep (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h =
      NormedSpace.exp ((-Complex.I * (h : ℂ)) • pauliSite 1 .Z 0) := fun n ↦ by
    obtain ⟨_, hu, hr⟩ := err3_step_integrals hN n
    have helim : eliminatorOp (err3Control ω) ((n : ℝ) * h) h = 0 := by
      rw [eliminatorOp_def, hu, singleSpinTerm_zero, smul_zero]
    have hrt : rTildeVec (err3Control ω) ((n : ℝ) * h) h =
        rVec (err3Control ω) ((n : ℝ) * h) h := by
      ext α k; rw [rTildeVec_def, hu, spinCross_zero_left, mul_zero, add_zero]
    change NormedSpace.exp (-eliminatorOp _ _ _) *
      yoshidaOmegaStep (rTildeVec _ _ _) (zeroTensor 1) h *
      NormedSpace.exp (eliminatorOp _ _ _) = _
    rw [helim, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, hrt, hr,
      yoshidaOmegaStep_eq_yoshidaThreeStep]
    have hX : axisComponent .X (fun α (_ : Fin 1) ↦ match α with | .X => 0 | .Y => 0 | .Z => h)
        (zeroTensor 1) h = 0 := by
      rw [axisComponent_zeroTensor]; change (-Complex.I) • ∑ k : Fin 1, ((0 : ℝ) : ℂ) • _ = 0; simp
    have hY : axisComponent .Y (fun α (_ : Fin 1) ↦ match α with | .X => 0 | .Y => 0 | .Z => h)
        (zeroTensor 1) h = 0 := by
      rw [axisComponent_zeroTensor]; change (-Complex.I) • ∑ k : Fin 1, ((0 : ℝ) : ℂ) • _ = 0; simp
    have hZ : axisComponent .Z (fun α (_ : Fin 1) ↦ match α with | .X => 0 | .Y => 0 | .Z => h)
        (zeroTensor 1) h = (-Complex.I * (h : ℂ)) • pauliSite 1 .Z 0 := by
      rw [axisComponent_zeroTensor]; change (-Complex.I) • ∑ k : Fin 1, (h : ℂ) • _ = _
      rw [Fin.sum_univ_one, smul_smul]
    rw [hX, hY, hZ, yoshidaThreeStep_single_mid, one_smul]
  have hprod : TauCeti.leftOrderedProd N
        (fun _ ↦ NormedSpace.exp ((-Complex.I * (h : ℂ)) • pauliSite 1 .Z 0)) =
      NormedSpace.exp ((-Complex.I) • pauliSite 1 .Z 0) := by
    rw [leftOrderedProd_exp_const]; congr 2; dsimp only [h]; push_cast; field_simp [hNne]
  exact ⟨by simp_rw [htheta]; exact hprod, by simp_rw [hmod]; exact hprod⟩

private lemma hasDerivAt_complex_smul {f : ℝ → QubitMat 1} {f' : QubitMat 1} {t : ℝ}
    (c : ℂ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ c • f s) (c • f') t := by
  have h1 : (fun s ↦ c • f s) = fun s ↦ (c • (1 : QubitMat 1)) * f s := by ext s i j; simp
  rw [h1]; simpa using hf.const_mul (c • (1 : QubitMat 1))

private noncomputable def err3M (t : ℝ) : QubitMat 1 :=
  (Real.cos (2 * t) : ℝ) • pauliSite 1 .X 0 - (Real.sin (2 * t) : ℝ) • pauliSite 1 .Y 0

private noncomputable def err3M' (t : ℝ) : QubitMat 1 :=
  (-2 * Real.sin (2 * t) : ℝ) • pauliSite 1 .X 0 - (2 * Real.cos (2 * t) : ℝ) • pauliSite 1 .Y 0

private lemma err3M_mul_self (t : ℝ) : err3M t * err3M t = 1 := by
  have h1 : err3M t = siteOp (0 : Fin 1)
      ((Real.cos (2 * t) : ℂ) • pauliMat .X - (Real.sin (2 * t) : ℂ) • pauliMat .Y) := by
    rw [err3M, siteOp_sub, siteOp_smul, siteOp_smul, siteOp_pauliMat, siteOp_pauliMat]
    ext i j; simp [Complex.real_smul]
  rw [h1, siteOp_mul_same, ← siteOp_one (M := 1) 0]; congr 1
  have hpyth := Complex.cos_sq_add_sin_sq (2 * (t : ℂ))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hpyth - Complex.sin (2 * (t : ℂ)) ^ 2 * Complex.I_sq
  · linear_combination hpyth - Complex.sin (2 * (t : ℂ)) ^ 2 * Complex.I_sq

private lemma norm_err3M_le_one (t : ℝ) : ‖err3M t‖ ≤ 1 := by
  refine NumericalAnalysis.norm_mem_unitary_le_one ?_
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hH : (err3M t)ᴴ = err3M t := by
    rw [err3M, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      pauliSite_conjTranspose, pauliSite_conjTranspose]; simp
  rw [hH, err3M_mul_self]

private lemma norm_err3M'_le_four (t : ℝ) : ‖err3M' t‖ ≤ 4 := by
  rw [err3M']; refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_pauliSite, norm_pauliSite,
    mul_one, mul_one, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
    show |(2 : ℝ)| = 2 by norm_num]
  linarith [Real.abs_sin_le_one (2 * t), Real.abs_cos_le_one (2 * t)]

private lemma hasDerivAt_err3M (t : ℝ) : HasDerivAt err3M (err3M' t) t :=
  ((hasDerivAt_cos_mul 2 t).smul_const (pauliSite 1 .X 0)).sub
    ((hasDerivAt_sin_mul 2 t).smul_const (pauliSite 1 .Y 0))

private lemma hasDerivAt_err3M' (t : ℝ) : HasDerivAt err3M' ((-4 : ℝ) • err3M t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ -2 * Real.sin (2 * s)) (-4 * Real.cos (2 * t)) t := by
    convert (hasDerivAt_sin_mul 2 t).const_mul (-2) using 1; ring
  have hc : HasDerivAt (fun s : ℝ ↦ 2 * Real.cos (2 * s)) (-4 * Real.sin (2 * t)) t := by
    convert (hasDerivAt_cos_mul 2 t).const_mul 2 using 1; ring
  convert (hs.smul_const (pauliSite 1 .X 0)).sub (hc.smul_const (pauliSite 1 .Y 0)) using 1
  · funext s; rfl
  · dsimp only [err3M]; rw [smul_sub, smul_smul, smul_smul]

private lemma exp_I_Z_eq (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) =
      (Real.cos t : ℝ) • (1 : QubitMat 1) +
        (Real.sin t : ℝ) • (Complex.I • pauliSite 1 .Z 0) := by
  have h := exp_neg_I_smul_pauliSite .Z (-t)
  rw [show -Complex.I * ((-t : ℝ) : ℂ) = Complex.I * (t : ℂ) by push_cast; ring,
    Real.cos_neg, Real.sin_neg] at h
  rw [h]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_neg]; ring

private lemma exp_I_Z_conj_X (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) * pauliSite 1 .X 0 *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) = err3M t := by
  have hpos : NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) =
      siteOp (0 : Fin 1) ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • pauliMat .Z) := by
    rw [exp_I_Z_eq, siteOp_add, siteOp_smul, siteOp_smul, siteOp_one, siteOp_pauliMat]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
  have hr : err3M t = siteOp (0 : Fin 1)
      ((Real.cos (2 * t) : ℂ) • pauliMat .X - (Real.sin (2 * t) : ℂ) • pauliMat .Y) := by
    rw [err3M, siteOp_sub, siteOp_smul, siteOp_smul, siteOp_pauliMat, siteOp_pauliMat]
    ext i j; simp [Complex.real_smul]
  rw [hpos, exp_neg_I_smul_pauliSite .Z t, hr, ← siteOp_pauliMat 1 .Z 0, ← siteOp_pauliMat 1 .X 0,
    ← siteOp_one (M := 1) 0]
  simp only [← siteOp_smul, ← siteOp_sub, siteOp_mul_same]; congr 1
  have hcosC : Complex.cos (2 * (t : ℂ)) = Complex.cos (t : ℂ) ^ 2 - Complex.sin (t : ℂ) ^ 2 := by
    linear_combination Complex.cos_two_mul (t : ℂ) + Complex.cos_sq_add_sin_sq (t : ℂ)
  have hsinC : Complex.sin (2 * (t : ℂ)) = 2 * Complex.sin (t : ℂ) * Complex.cos (t : ℂ) :=
    Complex.sin_two_mul (t : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -hcosC - Complex.I * hsinC + Complex.sin (t : ℂ) ^ 2 * Complex.I_sq
  · linear_combination -hcosC + Complex.I * hsinC + Complex.sin (t : ℂ) ^ 2 * Complex.I_sq

private lemma hasDerivAt_exp_I_Z (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • pauliSite 1 .Z 0))
      ((Complex.I • pauliSite 1 .Z 0) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliSite 1 .Z 0)) t := by
  rw [show (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • pauliSite 1 .Z 0)) =
      fun s ↦ (Real.cos s : ℝ) • (1 : QubitMat 1) +
        (Real.sin s : ℝ) • (Complex.I • pauliSite 1 .Z 0) from funext exp_I_Z_eq]
  have hd := ((Real.hasDerivAt_cos t).smul_const (1 : QubitMat 1)).add
    ((Real.hasDerivAt_sin t).smul_const (Complex.I • pauliSite 1 .Z 0))
  convert hd using 1
  have hZ2 : (Complex.I • pauliSite 1 .Z 0) * (Complex.I • pauliSite 1 .Z 0) =
      -(1 : QubitMat 1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliSite_mul_self, Complex.I_mul_I,
      neg_one_smul]
  rw [exp_I_Z_eq, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hZ2, smul_neg,
    ← neg_smul, add_comm]

private lemma err3_interaction_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    let ω := 2 * Real.pi * (N : ℝ)
    2 / ω ^ 3 <
      ‖TauCeti.linearPropagator (schrodingerGen (err3Control ω) (zeroTensor 1)) 1 0 -
        NormedSpace.exp ((-Complex.I) • pauliSite 1 .Z 0)‖ := by
  let _ : NormedAlgebra ℚ (QubitMat 1) := TauCeti.normedAlgebraRatOfReal
  intro ω
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hω12 : 12 < ω := by dsimp only [ω]; nlinarith [Real.pi_gt_three]
  have hωpos : 0 < ω := by linarith
  have hden_pos : 0 < ω ^ 2 - 4 := by nlinarith
  have hsin_ω : Real.sin ω = 0 := by
    have h := Real.sin_periodic.nat_mul N 0
    rwa [zero_add, Real.sin_zero, show (N : ℕ) * (2 * Real.pi) = ω by dsimp only [ω]; ring] at h
  have hcos_ω : Real.cos ω = 1 := by
    have h := Real.cos_periodic.nat_mul N 0
    rwa [zero_add, Real.cos_zero, show (N : ℕ) * (2 * Real.pi) = ω by dsimp only [ω]; ring] at h
  have hcont_A : Continuous (schrodingerGen (err3Control ω) (zeroTensor 1)) :=
    (contDiff_schrodingerGen (err3Control_contDiff ω) (zeroTensor 1)).continuous
  let U : ℝ → QubitMat 1 := fun t ↦
    TauCeti.linearPropagator (schrodingerGen (err3Control ω) (zeroTensor 1)) t 0
  let E : ℝ → QubitMat 1 := fun t ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • pauliSite 1 .Z 0)
  let W : ℝ → QubitMat 1 := fun t ↦ E t * U t
  let B : ℝ → QubitMat 1 := fun t ↦ (Real.cos (ω * t) / ω : ℝ) • ((-Complex.I) • err3M t)
  let G0 : ℝ → QubitMat 1 := fun t ↦
    (Real.sin (ω * t) / (ω ^ 2 - 4) : ℝ) • ((-Complex.I) • err3M t)
  let G1 : ℝ → QubitMat 1 := fun t ↦
    (1 / (ω * (ω ^ 2 - 4)) : ℝ) • ((-Complex.I) • ((Real.cos (ω * t) : ℝ) • err3M' t - err3M' 0))
  let G : ℝ → QubitMat 1 := fun t ↦ G0 t + G1 t
  have hE_unit : ∀ t, E t ∈ unitary (QubitMat 1) := fun t ↦
    NumericalAnalysis.exp_mem_unitary_of_skew (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauliSite_conjTranspose]
      simp [neg_smul])
  have hW_norm : ∀ t, ‖W t‖ ≤ 1 := fun t ↦
    NumericalAnalysis.norm_mem_unitary_le_one (Submonoid.mul_mem _ (hE_unit t)
      (TauCeti.linearPropagator_mem_unitary hcont_A
        (fun r ↦ schrodingerGen_conjTranspose _ (zeroTensor_isStrictlyPairwise 1) r) t 0))
  have hW_zero : W 0 = 1 := by
    simp only [W, E, U, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
      TauCeti.linearPropagator_self hcont_A, mul_one]
  have hW_deriv : ∀ t, HasDerivAt W (B t * W t) t := fun t ↦ by
    have hd := (hasDerivAt_exp_I_Z t).mul (TauCeti.hasDerivAt_linearPropagator_left hcont_A t 0)
    convert hd using 1
    have hgen : schrodingerGen (err3Control ω) (zeroTensor 1) t =
        ((-Complex.I) * ((Real.cos (ω * t) / ω : ℝ) : ℂ)) • pauliSite 1 .X 0 +
          (-Complex.I) • pauliSite 1 .Z 0 := by
      change (-Complex.I) • fullHam (err3Control ω) (zeroTensor 1) t = _
      rw [fullHam_err3Control, smul_add, smul_smul]
    have hEZ : E t * ((-Complex.I) • pauliSite 1 .Z 0) = -(Complex.I • pauliSite 1 .Z 0 * E t) := by
      have hc : Commute (E t) (pauliSite 1 .Z 0) :=
        ((Commute.refl (pauliSite 1 .Z 0)).smul_left (Complex.I * (t : ℂ))).exp_left
      rw [Matrix.mul_smul, hc.eq, Matrix.smul_mul, neg_smul, ← Matrix.smul_mul]
    have hEinv : NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) * E t = 1 := by
      dsimp only [E]
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
        ← add_smul]; simp
    have hB : B t * W t = E t *
        (((-Complex.I) * ((Real.cos (ω * t) / ω : ℝ) : ℂ)) • pauliSite 1 .X 0) * U t := by
      dsimp only [B, W]; rw [← exp_I_Z_conj_X t]
      have hsm : (Real.cos (ω * t) / ω : ℝ) • ((-Complex.I) • (E t * pauliSite 1 .X 0 *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliSite 1 .Z 0))) =
          E t * (((-Complex.I) * ((Real.cos (ω * t) / ω : ℝ) : ℂ)) • pauliSite 1 .X 0) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliSite 1 .Z 0) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
      rw [hsm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliSite 1 .Z 0)) (E t) (U t),
        hEinv, Matrix.one_mul, ← Matrix.mul_assoc]
    have hcancel : (Complex.I • pauliSite 1 .Z 0 * E t) * U t +
        E t * (((-Complex.I) • pauliSite 1 .Z 0) * U t) = 0 := by
      rw [← Matrix.mul_assoc (E t), hEZ, neg_mul, add_neg_cancel]
    rw [hgen, Matrix.add_mul, Matrix.mul_add, hB, ← zero_add (E t * _ * U t), ← hcancel]
    simp only [Matrix.mul_assoc]; abel
  have hG0_deriv : ∀ t, HasDerivAt G0
      ((Real.sin (ω * t) / (ω ^ 2 - 4) : ℝ) • ((-Complex.I) • err3M' t) +
        (ω * Real.cos (ω * t) / (ω ^ 2 - 4) : ℝ) • ((-Complex.I) • err3M t)) t := fun t ↦
    ((hasDerivAt_sin_mul ω t).div_const (ω ^ 2 - 4)).smul
      (hasDerivAt_complex_smul (-Complex.I) (hasDerivAt_err3M t))
  have hG1_deriv : ∀ t, HasDerivAt G1
      ((1 / (ω * (ω ^ 2 - 4)) : ℝ) • ((-Complex.I) •
        ((Real.cos (ω * t) : ℝ) • ((-4 : ℝ) • err3M t) +
          (-ω * Real.sin (ω * t) : ℝ) • err3M' t))) t := fun t ↦
    (hasDerivAt_complex_smul (-Complex.I)
      (((hasDerivAt_cos_mul ω t).smul (hasDerivAt_err3M' t)).sub_const (err3M' 0))).const_smul
        (1 / (ω * (ω ^ 2 - 4)))
  have hG_deriv : ∀ t, HasDerivAt G (B t) t := fun t ↦ by
    convert (hG0_deriv t).add (hG1_deriv t) using 1
    dsimp only [B]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have h1 : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωpos.ne'
    have h2 : ((ω ^ 2 - 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    push_cast at h2 ⊢; field_simp [h1, h2]; ring
  have hG_zero : G 0 = 0 := by simp [G, G0, G1]
  have hG0_one : G0 1 = 0 := by simp [G0, hsin_ω]
  have hnsmul : ∀ (r : ℝ) (A : QubitMat 1), ‖r • ((-Complex.I) • A)‖ = |r| * ‖A‖ := fun r A ↦ by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul]
  have hB_norm : ∀ s, ‖B s‖ ≤ 1 / ω := fun s ↦ by
    rw [show B s = _ from rfl, hnsmul, abs_div, abs_of_pos hωpos]
    simpa only [mul_one] using mul_le_mul
      (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hωpos.le)
      (norm_err3M_le_one s) (norm_nonneg _) (by positivity)
  have hG0_norm : ∀ s, ‖G0 s‖ ≤ 1 / (ω ^ 2 - 4) := fun s ↦ by
    rw [show G0 s = _ from rfl, hnsmul, abs_div, abs_of_pos hden_pos]
    simpa only [mul_one] using mul_le_mul
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le)
      (norm_err3M_le_one s) (norm_nonneg _) (by positivity)
  have hG1_norm : ∀ s, ‖G1 s‖ ≤ 8 / (ω * (ω ^ 2 - 4)) := fun s ↦ by
    rw [show G1 s = _ from rfl, hnsmul, abs_of_pos (by positivity : 0 < 1 / (ω * (ω ^ 2 - 4)))]
    have hdiff : ‖(Real.cos (ω * s) : ℝ) • err3M' s - err3M' 0‖ ≤ 8 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul (Real.abs_cos_le_one (ω * s)) (norm_err3M'_le_four s)
        (norm_nonneg _) zero_le_one
      linarith [norm_err3M'_le_four 0]
    have := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 / (ω * (ω ^ 2 - 4)))
    linarith [show 1 / (ω * (ω ^ 2 - 4)) * 8 = 8 / (ω * (ω ^ 2 - 4)) by ring]
  have hG_norm : ∀ s, ‖G s‖ ≤ 2 / (ω ^ 2 - 4) := fun s ↦ by
    have hle := (norm_add_le (G0 s) (G1 s)).trans (add_le_add (hG0_norm s) (hG1_norm s))
    have h8 : 8 / (ω * (ω ^ 2 - 4)) ≤ 1 / (ω ^ 2 - 4) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
    linarith [show 1 / (ω ^ 2 - 4) + 1 / (ω ^ 2 - 4) = 2 / (ω ^ 2 - 4) by ring]
  have hcont_W : Continuous W := continuous_iff_continuousAt.mpr fun t ↦ (hW_deriv t).continuousAt
  have hcont_G0 : Continuous G0 :=
    continuous_iff_continuousAt.mpr fun t ↦ (hG0_deriv t).continuousAt
  have hcont_G1 : Continuous G1 :=
    continuous_iff_continuousAt.mpr fun t ↦ (hG1_deriv t).continuousAt
  have hcont_B : Continuous B :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const ω).smul
      ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_err3M t).continuousAt).const_smul
        (-Complex.I))
  have hibp : ∀ t : ℝ, W t - 1 = G t * W t - ∫ s in (0 : ℝ)..t, G s * B s * W s := fun t ↦ by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ W r - G r * W r) (-(G s * B s * W s)) s := fun s _ ↦ by
      convert (hW_deriv s).sub ((hG_deriv s).mul (hW_deriv s)) using 1; noncomm_ring
    have hc : Continuous (fun s ↦ -(G s * B s * W s)) :=
      (((hcont_G0.add hcont_G1).mul hcont_B).mul hcont_W).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg, hW_zero, hG_zero, zero_mul, sub_zero] at hftc
    calc W t - 1 = G t * W t + ((W t - G t * W t) - 1) := by abel
      _ = G t * W t - ∫ s in (0 : ℝ)..t, G s * B s * W s := by rw [← hftc]; abel
  have hW_sub_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖W t - 1‖ ≤ 3 / (ω ^ 2 - 4) := fun t ht ↦ by
    rw [hibp t]
    have h1 : ‖G t * W t‖ ≤ 2 / (ω ^ 2 - 4) := by
      simpa only [mul_one] using (norm_mul_le _ _).trans
        (mul_le_mul (hG_norm t) (hW_norm t) (norm_nonneg _) (by positivity))
    have h2 : ‖∫ s in (0 : ℝ)..t, G s * B s * W s‖ ≤ 1 / (ω ^ 2 - 4) := by
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖G s * B s * W s‖ ≤ 2 / (ω * (ω ^ 2 - 4)) := fun s _ ↦
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul (hG_norm s) (hB_norm s) (norm_nonneg _)
          (by positivity)) (hW_norm s) (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hωpos.ne', hden_pos.ne']))
      have hsub : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      have hsmall : 2 / (ω * (ω ^ 2 - 4)) ≤ 1 / (ω ^ 2 - 4) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
      exact ((intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
        (mul_le_mul_of_nonneg_left hsub (by positivity))).trans (by linarith)
    refine (norm_sub_le _ _).trans ?_
    linarith [show 2 / (ω ^ 2 - 4) + 1 / (ω ^ 2 - 4) = 3 / (ω ^ 2 - 4) by ring]
  have hG0B_int : (∫ s in (0 : ℝ)..(1 : ℝ), G0 s * B s) = 0 := by
    have hprod : ∀ s : ℝ, G0 s * B s =
        (-(Real.sin (ω * s) * Real.cos (ω * s)) / (ω * (ω ^ 2 - 4)) : ℝ) •
          (1 : QubitMat 1) := fun s ↦ by
      dsimp only [G0, B]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, err3M_mul_self,
        smul_smul, smul_smul, neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_one_smul,
        smul_neg, ← neg_smul]
      congr 1; rw [neg_div, div_mul_div_comm, mul_comm (ω ^ 2 - 4)]
    simp_rw [hprod]; rw [intervalIntegral.integral_smul_const]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ Real.cos (ω * r) ^ 2 / (2 * ω ^ 2 * (ω ^ 2 - 4)))
          (-(Real.sin (ω * s) * Real.cos (ω * s)) / (ω * (ω ^ 2 - 4))) s := fun s _ ↦ by
      convert ((hasDerivAt_cos_mul ω s).pow 2).div_const (2 * ω ^ 2 * (ω ^ 2 - 4)) using 1
      field_simp [hωpos.ne', hden_pos.ne']; ring
    have hcont : Continuous (fun s : ℝ ↦
        -(Real.sin (ω * s) * Real.cos (ω * s)) / (ω * (ω ^ 2 - 4))) :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      mul_one, mul_zero, hcos_ω, Real.cos_zero, sub_self, zero_smul]
  have hrem_norm : ‖W 1 - 1 - G 1‖ < 1 / (ω * (ω ^ 2 - 4)) := by
    have hsplit : (∫ s in (0 : ℝ)..(1 : ℝ), G s * B s * W s) =
        (∫ s in (0 : ℝ)..(1 : ℝ), G0 s * B s * (W s - 1)) +
          (∫ s in (0 : ℝ)..(1 : ℝ), G1 s * B s * W s) := by
      have hfun : (fun s ↦ G s * B s * W s) =
          fun s ↦ (G0 s * B s + G0 s * B s * (W s - 1)) + G1 s * B s * W s := by
        ext s; dsimp only [G]; noncomm_ring
      have hc1 : Continuous (fun s ↦ G0 s * B s) := hcont_G0.mul hcont_B
      have hc2 : Continuous (fun s ↦ G0 s * B s * (W s - 1)) :=
        hc1.mul (hcont_W.sub continuous_const)
      have hc12 : Continuous (fun s ↦ G0 s * B s + G0 s * B s * (W s - 1)) := hc1.add hc2
      have hc3 : Continuous (fun s ↦ G1 s * B s * W s) := (hcont_G1.mul hcont_B).mul hcont_W
      rw [hfun, intervalIntegral.integral_add (hc12.intervalIntegrable 0 1)
          (hc3.intervalIntegrable 0 1),
        intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        hG0B_int, zero_add]
    have hrem_eq : W 1 - 1 - G 1 =
        G 1 * (W 1 - 1) - (∫ s in (0 : ℝ)..(1 : ℝ), G0 s * B s * (W s - 1)) -
          (∫ s in (0 : ℝ)..(1 : ℝ), G1 s * B s * W s) := by
      have h1 := hibp 1; rw [hsplit] at h1
      calc W 1 - 1 - G 1 = (G 1 * W 1 - ((∫ s in (0 : ℝ)..(1 : ℝ), G0 s * B s * (W s - 1)) +
            (∫ s in (0 : ℝ)..(1 : ℝ), G1 s * B s * W s))) - G 1 := by rw [h1]
        _ = _ := by noncomm_ring
    rw [hrem_eq]
    have ht1 : ‖G 1 * (W 1 - 1)‖ ≤ 24 / (ω * (ω ^ 2 - 4) ^ 2) := by
      have hG1' : ‖G 1‖ ≤ 8 / (ω * (ω ^ 2 - 4)) := by
        simpa only [G, hG0_one, zero_add] using hG1_norm 1
      exact ((norm_mul_le _ _).trans (mul_le_mul hG1' (hW_sub_one 1 ⟨zero_le_one, le_rfl⟩)
        (norm_nonneg _) (by positivity))).trans_eq (by field_simp [hωpos.ne', hden_pos.ne']; ring)
    have ht2 : ‖∫ s in (0 : ℝ)..(1 : ℝ), G0 s * B s * (W s - 1)‖ ≤ 3 / (ω * (ω ^ 2 - 4) ^ 2) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / (ω * (ω ^ 2 - 4) ^ 2))
        fun s hs ↦ ?_).trans_eq (by simp only [sub_zero, abs_one, mul_one])
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul (hG0_norm s) (hB_norm s) (norm_nonneg _)
        (by positivity)) (hW_sub_one s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp [hωpos.ne', hden_pos.ne']))
    have ht3 : ‖∫ s in (0 : ℝ)..(1 : ℝ), G1 s * B s * W s‖ ≤ 8 / (ω ^ 2 * (ω ^ 2 - 4)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 / (ω ^ 2 * (ω ^ 2 - 4)))
        fun s _ ↦ ?_).trans_eq (by simp only [sub_zero, abs_one, mul_one])
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul (hG1_norm s) (hB_norm s) (norm_nonneg _)
        (by positivity)) (hW_norm s) (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp [hωpos.ne', hden_pos.ne']))
    refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
    have hlt : 24 / (ω * (ω ^ 2 - 4) ^ 2) + 3 / (ω * (ω ^ 2 - 4) ^ 2) +
        8 / (ω ^ 2 * (ω ^ 2 - 4)) < 1 / (ω * (ω ^ 2 - 4)) := by
      rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < ω ^ 2 * (ω ^ 2 - 4) ^ 2),
        show (24 / (ω * (ω ^ 2 - 4) ^ 2) + 3 / (ω * (ω ^ 2 - 4) ^ 2) +
            8 / (ω ^ 2 * (ω ^ 2 - 4))) * (ω ^ 2 * (ω ^ 2 - 4) ^ 2) =
          27 * ω + 8 * (ω ^ 2 - 4) by field_simp [hωpos.ne', hden_pos.ne']; ring,
        show (1 / (ω * (ω ^ 2 - 4))) * (ω ^ 2 * (ω ^ 2 - 4) ^ 2) = ω * (ω ^ 2 - 4) by
          field_simp [hωpos.ne', hden_pos.ne']]
      nlinarith
    linarith
  have hG1_gt : 3 / (ω * (ω ^ 2 - 4)) < ‖G 1‖ := by
    rw [show G 1 = (1 / (ω * (ω ^ 2 - 4)) : ℝ) • ((-Complex.I) • (err3M' 1 - err3M' 0)) by
        simp [G, hG0_one, G1, hcos_ω],
      hnsmul, abs_of_pos (by positivity : 0 < 1 / (ω * (ω ^ 2 - 4)))]
    have hMdiff : err3M' 1 - err3M' 0 =
        singleSpinTerm (fun α _ ↦ match α with
          | .X => -2 * Real.sin 2 | .Y => 2 - 2 * Real.cos 2 | .Z => 0) := by
      change err3M' 1 - err3M' 0 = ∑ α : PauliAxis, ∑ k : Fin 1, _; rw [sum_pauliAxis]
      simp only [err3M', mul_one, mul_zero, Real.sin_zero, zero_smul, Real.cos_zero,
        zero_sub, sub_neg_eq_add, Fin.sum_univ_one, Complex.ofReal_zero, add_zero]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat]; ring
    have hnorm_M : 3 < ‖err3M' 1 - err3M' 0‖ := by
      rw [hMdiff, norm_singleSpinTerm_eq_sum_siteNorm, Fin.sum_univ_one]
      change 3 < Real.sqrt ((-2 * Real.sin 2) ^ 2 + (2 - 2 * Real.cos 2) ^ 2 + 0 ^ 2)
      have hcos2 : Real.cos 2 = 1 - 2 * Real.sin 1 ^ 2 := by
        have h := Real.cos_two_mul 1; rw [mul_one] at h; linarith [Real.sin_sq_add_cos_sq 1]
      have htrig : (-2 * Real.sin 2) ^ 2 + (2 - 2 * Real.cos 2) ^ 2 + 0 ^ 2 =
          (4 * Real.sin 1) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq 2, hcos2]
      have hsin1 : (3 / 4 : ℝ) < Real.sin 1 := by linarith [Real.sin_gt_sub_cube one_pos]
      rw [htrig, Real.sqrt_sq (by linarith)]; linarith
    have := mul_lt_mul_of_pos_left hnorm_M (by positivity : 0 < 1 / (ω * (ω ^ 2 - 4)))
    linarith [show 3 / (ω * (ω ^ 2 - 4)) = 1 / (ω * (ω ^ 2 - 4)) * 3 by ring]
  have hW1_gt : 2 / ω ^ 3 < ‖W 1 - 1‖ := by
    have htri := norm_add_le (G 1 - (W 1 - 1)) (W 1 - 1)
    rw [sub_add_cancel, norm_sub_rev] at htri
    have h1 : 2 / (ω * (ω ^ 2 - 4)) < ‖W 1 - 1‖ := by
      linarith [show 3 / (ω * (ω ^ 2 - 4)) - 1 / (ω * (ω ^ 2 - 4)) =
        2 / (ω * (ω ^ 2 - 4)) by ring]
    exact lt_trans (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith) h1
  have hE1 : E 1 * NormedSpace.exp ((-Complex.I) • pauliSite 1 .Z 0) = 1 := by
    dsimp only [E]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul]; simp
  rw [← CStarRing.norm_mem_unitary_mul _ (hE_unit 1), Matrix.mul_sub, hE1]; exact hW1_gt

private lemma err3_choose_N (c : ℝ) {h₀ K : ℝ} (hh₀ : 0 < h₀) (hK : 0 < K) :
    ∃ N : ℕ, 2 ≤ N ∧ 1 / (N : ℝ) < h₀ ∧
      ∀ K' : ℝ, 0 ≤ K' → K' ≤ K →
        c * 1 * K' * (1 / (N : ℝ)) ^ 4 < 2 / (2 * Real.pi * (N : ℝ)) ^ 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max (1 / h₀) (4 * Real.pi ^ 3 * K * max c 0 + 1)))
  have hN2R : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 ≤ N := by
    by_contra hlt; have : (N : ℝ) ≤ 1 := by exact_mod_cast (by omega : N ≤ 1)
    linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨N, hN2, ?_, fun K' hK'0 hK'le ↦ ?_⟩
  · have h1 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
    rw [div_lt_iff₀ hNposR]; have := (div_lt_iff₀ hh₀).mp h1; linarith
  · have hcN : 4 * Real.pi ^ 3 * K * max c 0 < (N : ℝ) := by
      have := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN; linarith
    have h1 : c * 1 * K' * (1 / (N : ℝ)) ^ 4 ≤ max c 0 * K * (1 / (N : ℝ)) ^ 4 := by
      have hle := (mul_le_mul_of_nonneg_right (le_max_left c 0) hK'0).trans
        (mul_le_mul_of_nonneg_left hK'le (le_max_right c 0))
      linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (1 / (N : ℝ)) ^ 4)]
    refine lt_of_le_of_lt h1 ?_
    rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < (N : ℝ) ^ 4 * (4 * Real.pi ^ 3)),
      show (max c 0 * K * (1 / (N : ℝ)) ^ 4) * ((N : ℝ) ^ 4 * (4 * Real.pi ^ 3)) =
          4 * Real.pi ^ 3 * K * max c 0 by field_simp [hNposR.ne'],
      show (2 / (2 * Real.pi * (N : ℝ)) ^ 3) * ((N : ℝ) ^ 4 * (4 * Real.pi ^ 3)) = (N : ℝ) by
          field_simp [hNposR.ne', Real.pi_ne_zero]; ring]
    exact hcN

/-- On the smooth oscillatory single-qubit family `err3Control ω` ($\rho = 2$, $\gamma = 1$,
$T = 1$, $\omega = 2\pi N$), the fourth-order Magnus product incurs error
$> \frac{2}{(2\pi N)^3} = \Theta(h^3)$, refuting any universal $c T \gamma \rho^3 h^4$ bound
without second-derivative control $\gamma_2$. -/
theorem erratum3_magnus4_universal_const_refutation (c : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ N : ℕ, 2 ≤ N ∧
      let h := 1 / (N : ℝ)
      let ω := 2 * Real.pi * (N : ℝ)
      h < h₀ ∧
        (∀ α k, ContDiff ℝ 2 (fun t ↦ err3Control ω t α k)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fullHam (err3Control ω) (zeroTensor 1) t‖ ≤ 2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α k, |deriv (fun s ↦ err3Control ω s α k) t| ≤ 1) ∧
        c * 1 * 1 * 2 ^ 3 * h ^ 4 <
          ‖TauCeti.linearPropagator (schrodingerGen (err3Control ω) (zeroTensor 1)) 1 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ NormedSpace.exp
                (theta2 (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h))‖ := by
  obtain ⟨N, hN2, hh_lt, hbound⟩ := err3_choose_N c hh₀ (by norm_num : (0 : ℝ) < 8)
  have hNpos : 0 < N := by omega
  have hω1 : 1 ≤ 2 * Real.pi * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; nlinarith [Real.pi_gt_three]
  refine ⟨N, hN2, hh_lt, err3Control_contDiff _,
    fun t _ ↦ norm_fullHam_err3Control_le hω1 t,
    fun t _ α k ↦ abs_deriv_err3Control_le (by linarith) t α k, ?_⟩
  rw [(err3_leftOrderedProds_eq hNpos).1]
  have hb := hbound (1 * 2 ^ 3) (by norm_num) (by norm_num)
  exact lt_trans (by linarith) (err3_interaction_lower_bound hN2)

/-- On the smooth oscillatory single-qubit family `err3Control ω` ($\rho = 2$, $\gamma = 1$,
$T = 1$, $\omega = 2\pi N$), even starting at $n = 0$ with $\rho^5$ scaling, the modified Yoshida
product incurs error $> \frac{2}{(2\pi N)^3} = \Theta(h^3)$, refuting any universal $O(h^4)$
propagator constant independent of the second-derivative bound $\gamma_2$. -/
theorem erratum3_thm5_universal_const_refutation (c : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ N : ℕ, 2 ≤ N ∧
      let h := 1 / (N : ℝ)
      let ω := 2 * Real.pi * (N : ℝ)
      h < h₀ ∧
        (∀ α k, ContDiff ℝ 2 (fun t ↦ err3Control ω t α k)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fullHam (err3Control ω) (zeroTensor 1) t‖ ≤ 2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α k, |deriv (fun s ↦ err3Control ω s α k) t| ≤ 1) ∧
        c * 1 * (2 ^ 5 + (1 : ℝ) * 1 * 2 * ((1 : ℝ) * 1 + 2 ^ 2) + 1 * 2 ^ 3) * h ^ 4 <
          ‖TauCeti.linearPropagator (schrodingerGen (err3Control ω) (zeroTensor 1)) 1 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ modifiedYoshidaStep (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h)‖ ∧
        c * 1 * (2 ^ 4 + (1 : ℝ) * 1 * 2 * ((1 : ℝ) * 1 + 2 ^ 2) + 1 * 2 ^ 3) * h ^ 4 <
          ‖TauCeti.linearPropagator (schrodingerGen (err3Control ω) (zeroTensor 1)) 1 0 -
            TauCeti.leftOrderedProd N
              (fun n ↦ modifiedYoshidaStep (err3Control ω) (zeroTensor 1) ((n : ℝ) * h) h)‖ := by
  obtain ⟨N, hN2, hh_lt, hbound⟩ := err3_choose_N c hh₀ (by norm_num : (0 : ℝ) < 50)
  have hNpos : 0 < N := by omega
  have hω1 : 1 ≤ 2 * Real.pi * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; nlinarith [Real.pi_gt_three]
  have hgt : 2 / (2 * Real.pi * (N : ℝ)) ^ 3 <
      ‖TauCeti.linearPropagator (schrodingerGen (err3Control (2 * Real.pi * (N : ℝ)))
          (zeroTensor 1)) 1 0 -
        TauCeti.leftOrderedProd N
          (fun n ↦ modifiedYoshidaStep (err3Control (2 * Real.pi * (N : ℝ))) (zeroTensor 1)
            ((n : ℝ) * (1 / (N : ℝ))) (1 / (N : ℝ)))‖ := by
    rw [(err3_leftOrderedProds_eq hNpos).2]; exact err3_interaction_lower_bound hN2
  exact ⟨N, hN2, hh_lt, err3Control_contDiff _,
    fun t _ ↦ norm_fullHam_err3Control_le hω1 t,
    fun t _ α k ↦ abs_deriv_err3Control_le (by linarith) t α k,
    lt_trans (hbound _ (by norm_num) (by norm_num)) hgt,
    lt_trans (hbound _ (by norm_num) (by norm_num)) hgt⟩

/-! ### 4. Erratum 4: Printed $R_{yy}(\theta)$ Circuit in Figure 2 -/

/-- On $M = 2$ qubits ($j = 0, k = 1$), the single-wire phase-conjugated circuit
`fig2PrintedRyyCircuit` evaluates at $\theta = 0$ to $Z_1 \neq I = R_{yy}(0)$. -/
theorem erratum4_fig2_ryy_two_qubit_counterexample :
    fig2PrintedRyyCircuit (M := 2) (j := (0 : Fin 2)) (k := (1 : Fin 2)) (by decide) 0 =
        pauliSite 2 .Z 1 ∧
      fig2PrintedRyyCircuit (M := 2) (j := (0 : Fin 2)) (k := (1 : Fin 2)) (by decide) 0 ≠
        isingGate .Y (0 : Fin 2) (1 : Fin 2) 0 :=
  ⟨fig2PrintedRyyCircuit_zero (by decide), fig2PrintedRyyCircuit_zero_ne_isingGate_zero (by decide)⟩

/-! ### 5. Erratum 5: Entry-Count Upper Bound $|\mathcal{C}| \le \frac{9}{2} M(M-1)$ -/

/-- Strictly pairwise symmetric interaction tensor on $M$ qubits with all off-diagonal entries equal
to $1$ across all nine Pauli blocks. -/
def allOnesPairwiseTensor (M : ℕ) : InteractionTensor M :=
  fun _ _ ↦ Matrix.of fun j k ↦ if j = k then 0 else 1

lemma allOnesPairwiseTensor_isStrictlyPairwise (M : ℕ) :
    IsStrictlyPairwise (allOnesPairwiseTensor M) :=
  fun _ _ j ↦ by simp [allOnesPairwiseTensor]

lemma allOnesPairwiseTensor_isSymmetric (M : ℕ) :
    IsSymmetricCoupling (allOnesPairwiseTensor M) := fun _ _ ↦ by
  ext j k; simp only [allOnesPairwiseTensor, Matrix.transpose_apply, Matrix.of_apply, eq_comm]

/-- Every off-diagonal entry of `allOnesPairwiseTensor M` is nonzero, so its ordered nonzero count
equals $9 M (M - 1)$. -/
theorem nnzCoupling_allOnesPairwiseTensor (M : ℕ) :
    nnzCoupling (allOnesPairwiseTensor M) = 9 * M * (M - 1) := by
  classical
  rw [nnzCoupling_eq_card_filter]
  let S : Finset (PauliAxis × PauliAxis × Fin M × Fin M) :=
    (Finset.univ : Finset PauliAxis) ×ˢ ((Finset.univ : Finset PauliAxis) ×ˢ
      (Finset.univ : Finset (Fin M)).offDiag)
  have hEq : (Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin M × Fin M ↦
      allOnesPairwiseTensor M p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0) = S := by
    ext ⟨α, β, j, k⟩
    simp only [Finset.mem_univ, true_and, S, Finset.mem_product, Finset.mem_offDiag,
      allOnesPairwiseTensor, Matrix.of_apply]
    by_cases hjk : j = k <;> simp [hjk]
  rw [hEq]
  simp only [S, Finset.card_product, Finset.card_univ, card_pauliAxis, Finset.offDiag_card,
    Fintype.card_fin, ← Nat.mul_sub_one]; ring

/-- At $M = 2$, the strictly pairwise symmetric tensor `allOnesPairwiseTensor 2` has $18$ nonzero
ordered entries, exceeding $\frac{9}{2} M (M - 1) = 9$. -/
theorem erratum5_nnzCoupling_exceeds_half_bound :
    9 * 2 * (2 - 1) / 2 < nnzCoupling (allOnesPairwiseTensor 2) := by
  rw [nnzCoupling_allOnesPairwiseTensor 2]; norm_num

/-- Two-qubit symmetric strictly pairwise $Z_0 Z_1$ interaction tensor with $C^{Z,Z}_{0,1} =
C^{Z,Z}_{1,0} = 1$ and all other entries $0$. -/
def singleZZPairTensor : InteractionTensor 2 :=
  fun α β ↦ if α = .Z ∧ β = .Z then Matrix.of fun j k ↦ if j = k then 0 else 1 else 0

lemma singleZZPairTensor_isStrictlyPairwise :
    IsStrictlyPairwise singleZZPairTensor := fun α β j ↦ by
  by_cases h : α = .Z ∧ β = .Z <;> simp [singleZZPairTensor, h]

lemma singleZZPairTensor_hasNoMixedCouplings : HasNoMixedCouplings singleZZPairTensor := by
  intro α β hne
  have h : ¬ (α = .Z ∧ β = .Z) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
  simp [singleZZPairTensor, h]

lemma singleZZPairTensor_isSymmetric : IsSymmetricCoupling singleZZPairTensor := fun α β ↦ by
  by_cases h : α = .Z ∧ β = .Z
  · ext j k; simp [singleZZPairTensor, h, eq_comm]
  · simp [singleZZPairTensor, h]

/-- On $M = 2$ qubits with zero control fields and a single symmetric pair
$C^{Z,Z}_{0,1} = C^{Z,Z}_{1,0} = 1$ (one unordered pair, $\|\mathcal{C}\|_{\max} = 1$), the
Hamiltonian is $\mathcal{H} = Z_0 Z_1$ with
$\|\mathcal{H}\| = 1 > \frac{1}{2} \cdot 1 \cdot \|\mathcal{C}\|_{\max}$, showing that the
$\frac{1}{2}|\mathcal{C}|\|\mathcal{C}\|_{\max}$ norm bound requires counting all ordered
nonzero entries (bounded by $9 M (M - 1)$ via `nnzCoupling_le`). -/
theorem erratum5_single_zz_pair_norm_exceeds_half_unordered :
    maxCouplingNorm singleZZPairTensor = 1 ∧
      nnzCoupling singleZZPairTensor = 2 ∧
      (1 / 2 : ℝ) * 1 * maxCouplingNorm singleZZPairTensor <
        ‖fullHam (fun _ _ _ ↦ 0) singleZZPairTensor 0‖ := by
  have hmax : maxCouplingNorm singleZZPairTensor = 1 := by
    refine le_antisymm ?_ ?_
    · change (((Finset.univ : Finset (PauliAxis × PauliAxis × Fin 2 × Fin 2)).sup
        fun p ↦ ‖singleZZPairTensor p.1 p.2.1 p.2.2.1 p.2.2.2‖₊ : NNReal) : ℝ) ≤ 1
      rw [show (1 : ℝ) = ((1 : NNReal) : ℝ) by rfl, NNReal.coe_le_coe]
      refine Finset.sup_le fun ⟨α, β, j, k⟩ _ ↦ ?_
      by_cases h : α = .Z ∧ β = .Z
      · by_cases hjk : j = k <;> simp [singleZZPairTensor, h, hjk]
      · simp [singleZZPairTensor, h]
    · simpa [singleZZPairTensor] using abs_le_maxCouplingNorm singleZZPairTensor .Z .Z 0 1
  have hnnz : nnzCoupling singleZZPairTensor = 2 := by
    classical
    rw [nnzCoupling_eq_card_filter]
    have hEq : (Finset.univ.filter fun p : PauliAxis × PauliAxis × Fin 2 × Fin 2 ↦
        singleZZPairTensor p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0) =
        {(.Z, .Z, (0 : Fin 2), (1 : Fin 2)), (.Z, .Z, (1 : Fin 2), (0 : Fin 2))} := by
      ext ⟨α, β, j, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      cases α <;> cases β <;> fin_cases j <;> fin_cases k <;> simp [singleZZPairTensor]
    rw [hEq]; decide
  have hham : fullHam (fun _ _ _ ↦ 0) singleZZPairTensor 0 =
      pauliSite 2 .Z 0 * pauliSite 2 .Z 1 := by
    change singleSpinTerm (0 : SpinVec 2 ℝ) +
      ((1 / 2 : ℝ) : ℂ) • interactionOp singleZZPairTensor = _
    rw [singleSpinTerm_zero, zero_add,
      interactionOp_eq_sum_axisInteractionOp singleZZPairTensor_hasNoMixedCouplings, sum_pauliAxis]
    have hXY : ∀ α : PauliAxis, α ≠ .Z → axisInteractionOp α singleZZPairTensor = 0 :=
      fun α hne ↦ by
        change ∑ j : Fin 2, ∑ k : Fin 2, (singleZZPairTensor α α j k : ℂ) • _ = 0
        simp [singleZZPairTensor, hne]
    have hZ : axisInteractionOp .Z singleZZPairTensor =
        (2 : ℂ) • (pauliSite 2 .Z 0 * pauliSite 2 .Z 1) := by
      change ∑ j : Fin 2, ∑ k : Fin 2,
        (singleZZPairTensor .Z .Z j k : ℂ) • (pauliSite 2 .Z j * pauliSite 2 .Z k) = _
      simp only [Fin.sum_univ_two, singleZZPairTensor, and_self, ↓reduceIte, Matrix.of_apply,
        Fin.isValue, zero_ne_one, one_ne_zero, Complex.ofReal_zero, zero_smul, Complex.ofReal_one,
        one_smul, zero_add, add_zero]
      rw [pauliSite_mul_comm_of_ne (by decide : (1 : Fin 2) ≠ 0), two_smul]
    rw [hXY .X (by decide), hXY .Y (by decide), hZ, zero_add, zero_add, smul_smul]; norm_num
  refine ⟨hmax, hnnz, ?_⟩
  rw [hmax, hham, CStarRing.norm_mem_unitary_mul _ (pauliSite_mem_unitaryGroup 2 .Z 0),
    norm_pauliSite]; norm_num

end Papers.arxiv_2312_08310
