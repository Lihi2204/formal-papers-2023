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

public import PaperLib.NumericalAnalysis.TimeIntegration.YoshidaSplitting
public import Papers.arxiv_2312_08310.MagnusFormula
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Commutator Elimination for the Fourth-Order Magnus Expansion (Theorem 2)

This module formalizes Section 3.3 (`sec: commutator elimination`) of Chen, Foroozandeh, Budd,
and Singh (`arXiv:2312.08310v1`), showing that the three-body commutator term
$[\mathbf{u}(t_n)^\top \mathbb{S}, \mathbb{S}^\top C_{\mathrm{in}} \mathbb{S}]$ in the
fourth-order Magnus expansion $\Theta_2(t_n)$ can be eliminated up to $\mathcal{O}(h^5)$ by the
unitary similarity composition $e^{-E(t_n)} e^{W(t_n)} e^{E(t_n)}$.

## Main declarations

- `eliminatorOp`, `rTildeVec`, `eliminatedOp`: the single-spin eliminator $E(t_n)$, the modified
  single-spin vector $\tilde{\mathbf{r}}(t_n)$, and the commutator-free operator $W(t_n)$.
- `eliminatorOp_conjTranspose`, `exp_eliminatorOp_mem_unitaryGroup`, `eliminatedOp_conjTranspose`,
  `exp_eliminatedOp_mem_unitaryGroup`: skew-Hermiticity and unitarity of $e^{\pm E(t_n)}$ and
  $e^{W(t_n)}$.
- `norm_eliminatorOp_le`, `norm_eliminatorOp_le_rho`, `norm_singleSpinTerm_rVec_le`,
  `norm_eliminatedOp_le`, `norm_eliminatedOp_le_of_mul_le_one`: quantitative operator-norm bounds
  on $E(t_n)$, $\mathbf{r}(t_n)^\top \mathbb{S}$, and $W(t_n)$.
- `eliminatedOp_sub_comm_eliminatorOp_sub_theta2`, `exp_neg_mul_mul_exp_sub_sub_comm`: exact
  algebraic cancellation of the interaction commutator and exact second-order integral Taylor
  remainder for the unitary conjugation $e^{-E} W e^E$.
- `commutator_elimination_error_bound`: **Theorem 2** (`thm:eliminating`), giving the
  unconditional all-step-size bound
  $\|e^{-E(t_n)} e^{W(t_n)} e^{E(t_n)} - e^{\Theta_2(t_n)}\| \le
  (M^2 \gamma_n^2 \rho_n + 2 M \gamma_n \rho_n^3) h^5$ for all $h > 0$.

## Source correspondence

- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  - `\label{eq: eli}`: `eliminatorOp`.
  - `\label{eq:r tilde}`: `rTildeVec`.
  - `\label{eq: Theta_2 hetero W}`: `eliminatedOp`.
  - `\label{thm:eliminating}`,
    `\label{eq: Theta_2 general with eliminator estimate}`: `commutator_elimination_error_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instCommutatorEliminationL2OpAlgReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Eliminator Operator $E(t_n)$ and Modified Generator $W(t_n)$ -/

/-- Single-spin commutator-eliminator operator
$E(t_n) = -i \frac{2}{h} \mathbf{u}(t_n)^\top \mathbb{S}$. -/
noncomputable def eliminatorOp {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : QubitMat M :=
  (-Complex.I * ((2 / h : ℝ) : ℂ)) • singleSpinTerm (uVec e tₙ h)

/-- Definitional formula for `eliminatorOp`. -/
lemma eliminatorOp_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) :
    eliminatorOp e tₙ h = (-Complex.I * ((2 / h : ℝ) : ℂ)) • singleSpinTerm (uVec e tₙ h) :=
  rfl

/-- Modified single-spin parameter vector
$\tilde{\mathbf{r}}(t_n) = \mathbf{r}(t_n) + \frac{4}{h} (\mathbf{u}(t_n) \times
\mathbf{r}(t_n))$. -/
noncomputable def rTildeVec {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : SpinVec M ℝ :=
  fun α k ↦ rVec e tₙ h α k + (4 / h) * spinCross (uVec e tₙ h) (rVec e tₙ h) α k

/-- Definitional entry formula for `rTildeVec`. -/
lemma rTildeVec_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) (α : PauliAxis) (k : Fin M) :
    rTildeVec e tₙ h α k =
      rVec e tₙ h α k + (4 / h) * spinCross (uVec e tₙ h) (rVec e tₙ h) α k :=
  rfl

/-- Commutator-free generator $W(t_n) = -i \tilde{\mathbf{r}}(t_n)^\top \mathbb{S}
- i \frac{h}{2} \mathbb{S}^\top C_{\mathrm{in}} \mathbb{S}$ conforming to
`commonStructure`. -/
noncomputable def eliminatedOp {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (tₙ h : ℝ) : QubitMat M :=
  commonStructure (rTildeVec e tₙ h) C h

/-- Definitional formula for `eliminatedOp`. -/
lemma eliminatedOp_def {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M) (tₙ h : ℝ) :
    eliminatedOp e C tₙ h = commonStructure (rTildeVec e tₙ h) C h :=
  rfl

/-- Skew-Hermiticity of `eliminatorOp`: $E(t_n)^\dagger = -E(t_n)$. -/
theorem eliminatorOp_conjTranspose {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) :
    (eliminatorOp e tₙ h)ᴴ = -eliminatorOp e tₙ h := by
  rw [eliminatorOp_def, Matrix.conjTranspose_smul, (singleSpinTerm_isHermitian _).eq]
  simp [neg_smul]

/-- Unitarity of $e^{E(t_n)}$. -/
theorem exp_eliminatorOp_mem_unitaryGroup {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) :
    NormedSpace.exp (eliminatorOp e tₙ h) ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  NumericalAnalysis.exp_mem_unitary_of_skew (eliminatorOp_conjTranspose e tₙ h)

/-- Unitarity of $e^{-E(t_n)}$. -/
theorem exp_neg_eliminatorOp_mem_unitaryGroup {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) :
    NormedSpace.exp (-eliminatorOp e tₙ h) ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  NumericalAnalysis.exp_mem_unitary_of_skew (by
    rw [star_neg, Matrix.star_eq_conjTranspose, eliminatorOp_conjTranspose])

/-- Skew-Hermiticity of `eliminatedOp` for strictly pairwise couplings:
$W(t_n)^\dagger = -W(t_n)$. -/
theorem eliminatedOp_conjTranspose {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (tₙ h : ℝ) :
    (eliminatedOp e C tₙ h)ᴴ = -eliminatedOp e C tₙ h :=
  commonStructure_conjTranspose (rTildeVec e tₙ h) hC h

/-- Unitarity of $e^{W(t_n)}$ for strictly pairwise couplings. -/
theorem exp_eliminatedOp_mem_unitaryGroup {M : ℕ} (e : ℝ → SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (tₙ h : ℝ) :
    NormedSpace.exp (eliminatedOp e C tₙ h) ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  NumericalAnalysis.exp_mem_unitary_of_skew (eliminatedOp_conjTranspose e hC tₙ h)

/-! ### 2. Quantitative Norm Bounds on $E(t_n)$, $\mathbf{r}(t_n)^\top \mathbb{S}$, and $W(t_n)$ -/

private lemma integral_sub_half_sq {h : ℝ} :
    (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) ^ 2) = h ^ 3 / 12 := by
  have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun x : ℝ ↦ (x - h / 2) ^ 3 / 3) ((ζ - h / 2) ^ 2) ζ := fun ζ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - h / 2) 1 ζ := (hasDerivAt_id ζ).sub_const (h / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - h / 2) ^ 3) (3 * (ζ - h / 2) ^ 2 * 1) ζ :=
      h1.pow 3
    have h3 := h2.div_const 3
    rwa [show 3 * (ζ - h / 2) ^ 2 * 1 / 3 = (ζ - h / 2) ^ 2 by ring] at h3
  have hcont : Continuous (fun ζ : ℝ ↦ (ζ - h / 2) ^ 2) :=
    (continuous_id.sub continuous_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 h)]
  ring

private lemma integral_abs_sub_half {h : ℝ} (hh : 0 ≤ h) :
    (∫ ζ in (0 : ℝ)..h, |ζ - h / 2|) = h ^ 2 / 4 := by
  have hcont : Continuous (fun ζ : ℝ ↦ |ζ - h / 2|) := (continuous_id.sub continuous_const).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (h / 2)) (hcont.intervalIntegrable (h / 2) h)]
  have hL : (∫ ζ in (0 : ℝ)..(h / 2), |ζ - h / 2|) = ∫ ζ in (0 : ℝ)..(h / 2), (h / 2 - ζ) := by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hζ
    rw [abs_of_nonpos (by linarith [hζ.2])]; ring
  have hR : (∫ ζ in (h / 2)..h, |ζ - h / 2|) = ∫ ζ in (h / 2)..h, (ζ - h / 2) := by
    refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hζ
    exact abs_of_nonneg (by linarith [hζ.1])
  have hid : Continuous (fun ζ : ℝ ↦ ζ) := continuous_id
  rw [hL, hR,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (h / 2))
      (hid.intervalIntegrable 0 (h / 2)),
    intervalIntegral.integral_sub (hid.intervalIntegrable (h / 2) h)
      (continuous_const.intervalIntegrable (h / 2) h),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id]
  simp only [smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  ring

private lemma integral_sub_half_eq_zero (h : ℝ) :
    (∫ ζ in (0 : ℝ)..h, (ζ - h / 2)) = 0 := by
  have hid : Continuous (fun ζ : ℝ ↦ ζ) := continuous_id
  rw [intervalIntegral.integral_sub (hid.intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h),
    integral_id, intervalIntegral.integral_const]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_eq_mul]
  ring

/-- Componentwise bound on `uVec`: if every control component has derivative bounded by `γₙ` on
`[tₙ, tₙ + h]`, then `|uVec e tₙ h α k| ≤ γₙ * h ^ 3 / 24`. -/
theorem abs_uVec_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he_diff : ∀ α k, Differentiable ℝ (fun t ↦ e t α k))
    {tₙ h γₙ : ℝ} (hh : 0 ≤ h)
    (hderiv : ∀ t ∈ Set.Icc tₙ (tₙ + h), ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γₙ)
    (α : PauliAxis) (k : Fin M) :
    |uVec e tₙ h α k| ≤ γₙ * h ^ 3 / 24 := by
  rw [uVec_def, abs_mul]
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf]
  have hcont_e : Continuous (fun ζ : ℝ ↦ e (tₙ + ζ) α k) :=
    (he_diff α k).continuous.comp (continuous_const.add continuous_id)
  have hshift : (∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * e (tₙ + ζ) α k) =
      ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k) := by
    have hsplit : (fun ζ : ℝ ↦ (ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)) =
        fun ζ ↦ (ζ - h / 2) * e (tₙ + ζ) α k - (ζ - h / 2) * e (tₙ + h / 2) α k := by
      ext ζ; ring
    have hc1 : Continuous (fun ζ : ℝ ↦ (ζ - h / 2) * e (tₙ + ζ) α k) :=
      (continuous_id.sub continuous_const).mul hcont_e
    have hc2 : Continuous (fun ζ : ℝ ↦ (ζ - h / 2) * e (tₙ + h / 2) α k) :=
      (continuous_id.sub continuous_const).mul continuous_const
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h)
      (hc2.intervalIntegrable 0 h), intervalIntegral.integral_mul_const,
      integral_sub_half_eq_zero h, zero_mul, sub_zero]
  rw [hshift]
  have hlip : ∀ ζ ∈ Set.Icc (0 : ℝ) h,
      |e (tₙ + ζ) α k - e (tₙ + h / 2) α k| ≤ γₙ * |ζ - h / 2| := fun ζ hζ ↦ by
    have hmv := (convex_Icc tₙ (tₙ + h)).norm_image_sub_le_of_norm_deriv_le
      (f := fun s ↦ e s α k) (C := γₙ)
      (fun x _ ↦ (he_diff α k).differentiableAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hderiv x hx α k)
      (x := tₙ + h / 2) (y := tₙ + ζ)
      ⟨by linarith, by linarith⟩ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    simpa only [Real.norm_eq_abs, add_sub_add_left_eq_sub] using hmv
  have hnorm_le : |∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)| ≤
      ∫ ζ in (0 : ℝ)..h, γₙ * (ζ - h / 2) ^ 2 := by
    have h1 : |∫ ζ in (0 : ℝ)..h, (ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)| ≤
        ∫ ζ in (0 : ℝ)..h, |(ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)| := by
      have h0 := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume)
        (f := fun ζ : ℝ ↦ (ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)) hh
      simpa only [Real.norm_eq_abs] using h0
    have hc_abs : Continuous (fun ζ : ℝ ↦
        |(ζ - h / 2) * (e (tₙ + ζ) α k - e (tₙ + h / 2) α k)|) :=
      ((continuous_id.sub continuous_const).mul (hcont_e.sub continuous_const)).abs
    have hc_sq : Continuous (fun ζ : ℝ ↦ γₙ * (ζ - h / 2) ^ 2) :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
    refine h1.trans (intervalIntegral.integral_mono_on hh
      (hc_abs.intervalIntegrable 0 h) (hc_sq.intervalIntegrable 0 h) fun ζ hζ ↦ ?_)
    rw [abs_mul]
    calc |ζ - h / 2| * |e (tₙ + ζ) α k - e (tₙ + h / 2) α k|
        ≤ |ζ - h / 2| * (γₙ * |ζ - h / 2|) :=
          mul_le_mul_of_nonneg_left (hlip ζ hζ) (abs_nonneg _)
      _ = γₙ * (|ζ - h / 2| ^ 2) := by ring
      _ = γₙ * (ζ - h / 2) ^ 2 := by rw [sq_abs]
  rw [intervalIntegral.integral_const_mul, integral_sub_half_sq] at hnorm_le
  nlinarith

/-- Derivative-based operator-norm bound on the commutator eliminator:
$\|E(t_n)\| \le \frac{M \gamma_n}{4} h^2$. -/
theorem norm_eliminatorOp_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he_diff : ∀ α k, Differentiable ℝ (fun t ↦ e t α k))
    {tₙ h γₙ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γₙ)
    (hderiv : ∀ t ∈ Set.Icc tₙ (tₙ + h), ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γₙ) :
    ‖eliminatorOp e tₙ h‖ ≤ (M : ℝ) * γₙ / 4 * h ^ 2 := by
  rw [eliminatorOp_def, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / h)]
  have hu_inf : spinVecInftyNorm (uVec e tₙ h) ≤ γₙ * h ^ 3 / 24 :=
    (spinVecInftyNorm_le_iff (by positivity)).mpr fun α k ↦
      abs_uVec_le he_diff hh.le hderiv α k
  have hu_op : ‖singleSpinTerm (uVec e tₙ h)‖ ≤ 3 * (M : ℝ) * (γₙ * h ^ 3 / 24) :=
    (norm_singleSpinTerm_le _).trans (mul_le_mul_of_nonneg_left hu_inf (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hu_op (by positivity : (0 : ℝ) ≤ 2 / h)
  refine hmul.trans_eq ?_
  field_simp [hh.ne']
  ring

private lemma continuous_sum_aux {ι : Type*} {M : ℕ} (s : Finset ι) (g : ι → ℝ → QubitMat M)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, g i t) = fun t ↦ g a t + ∑ i ∈ s, g i t from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {ι : Type*} {M : ℕ} (s : Finset ι) (g : ι → ℝ → QubitMat M)
    (hg : ∀ i ∈ s, Continuous (g i)) (a b : ℝ) :
    (∫ t in a..b, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | @insert a₀ s ha ih =>
    have h1 : Continuous (g a₀) := hg a₀ (Finset.mem_insert_self a₀ s)
    have h2 : Continuous (fun t ↦ ∑ i ∈ s, g i t) :=
      continuous_sum_aux s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun t ↦ ∑ i ∈ insert a₀ s, g i t) = fun t ↦ g a₀ t + ∑ i ∈ s, g i t from
      funext fun _ ↦ Finset.sum_insert ha,
      intervalIntegral.integral_add (h1.intervalIntegrable a b) (h2.intervalIntegrable a b),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma continuous_singleSpinTerm_of_cont {M : ℕ} {f : ℝ → SpinVec M ℝ}
    (hf : ∀ α k, Continuous (fun t ↦ f t α k)) :
    Continuous (fun t ↦ singleSpinTerm (f t)) := by
  change Continuous fun t ↦ ∑ α : PauliAxis, ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k
  refine continuous_sum_aux Finset.univ _ fun α _ ↦ continuous_sum_aux Finset.univ _ fun k _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const

private lemma integral_singleSpinTerm_eq {M : ℕ} (f : ℝ → SpinVec M ℝ)
    (hf : ∀ α k, Continuous (fun t ↦ f t α k)) (a b : ℝ) :
    (∫ t in a..b, singleSpinTerm (f t)) =
      singleSpinTerm (fun α k ↦ ∫ t in a..b, f t α k) := by
  change (∫ t in a..b, ∑ α : PauliAxis, ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k) =
    ∑ α : PauliAxis, ∑ k : Fin M, ((∫ t in a..b, f t α k : ℝ) : ℂ) • pauliSite M α k
  rw [integral_sum_aux Finset.univ
    (fun α t ↦ ∑ k : Fin M, (f t α k : ℂ) • pauliSite M α k)
    (fun α _ ↦ continuous_sum_aux Finset.univ _ fun k _ ↦
      (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_sum_aux Finset.univ
    (fun k t ↦ (f t α k : ℂ) • pauliSite M α k)
    (fun k _ ↦ (Complex.continuous_ofReal.comp (hf α k)).smul continuous_const)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (fun t ↦ (f t α k : ℂ) • pauliSite M α k) = fun t ↦ (f t α k) • pauliSite M α k := by
    ext t i j; simp [Complex.real_smul]
  rw [h1, intervalIntegral.integral_smul_const]
  ext i j; simp [Complex.real_smul]

/-- Spectral-radius operator-norm bound on the eliminator:
$\|E(t_n)\| \le \frac{1}{4} \rho_n h$, valid for all $h > 0$ and continuous controls. -/
theorem norm_eliminatorOp_le_rho {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 < h)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖eliminatorOp e tₙ h‖ ≤ (1 / 4 : ℝ) * ρₙ * h := by
  have hu_int : singleSpinTerm (uVec e tₙ h) =
      (-(1 / 2 : ℝ)) • ∫ ζ in (0 : ℝ)..h, (ζ - h / 2) • singleSpinTerm (e (tₙ + ζ)) := by
    have hsmul : ∀ (r : ℝ) (X : QubitMat M), r • X = (r : ℂ) • X := fun r X ↦ by
      ext i j; simp [Complex.real_smul]
    have h1 : (fun ζ : ℝ ↦ (ζ - h / 2) • singleSpinTerm (e (tₙ + ζ))) =
        fun ζ ↦ singleSpinTerm (fun α k ↦ (ζ - h / 2) * e (tₙ + ζ) α k) := by
      ext ζ i j; rw [singleSpinTerm_smul, hsmul]
    rw [h1, integral_singleSpinTerm_eq (fun ζ α k ↦ (ζ - h / 2) * e (tₙ + ζ) α k)
      (fun α k ↦ (continuous_id.sub continuous_const).mul
        ((he α k).comp (continuous_const.add continuous_id))),
      hsmul, ← singleSpinTerm_smul]
    rfl
  rw [eliminatorOp_def, hu_int, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / h),
    norm_smul, Real.norm_eq_abs, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hcont_s : Continuous (fun ζ : ℝ ↦ singleSpinTerm (e (tₙ + ζ))) :=
    continuous_singleSpinTerm_of_cont fun α k ↦ (he α k).comp (continuous_const.add continuous_id)
  have hint_le : ‖∫ ζ in (0 : ℝ)..h, (ζ - h / 2) • singleSpinTerm (e (tₙ + ζ))‖ ≤
      ∫ ζ in (0 : ℝ)..h, |ζ - h / 2| * ρₙ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hh.le).trans
      (intervalIntegral.integral_mono_on hh.le ?_ ?_ fun ζ hζ ↦ ?_)
    · exact (((continuous_id.sub continuous_const).smul hcont_s).norm).intervalIntegrable 0 h
    · exact ((continuous_id.sub continuous_const).abs.mul continuous_const).intervalIntegrable 0 h
    · rw [norm_smul, Real.norm_eq_abs]
      have hHs : ‖singleSpinTerm (e (tₙ + ζ))‖ ≤ ρₙ :=
        (norm_singleSpinTerm_le_norm_fullHam (e (tₙ + ζ)) C).trans
          (hnorm (tₙ + ζ) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
      exact mul_le_mul_of_nonneg_left hHs (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const, integral_abs_sub_half hh.le] at hint_le
  have hmul : (2 / h) * ((1 / 2) * ‖∫ ζ in (0 : ℝ)..h, (ζ - h / 2) • singleSpinTerm (e (tₙ + ζ))‖) ≤
      (2 / h) * ((1 / 2) * (h ^ 2 / 4 * ρₙ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
  refine hmul.trans_eq ?_
  field_simp [hh.ne']

private lemma norm_double_wedge_singleSpinTerm_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖singleSpinTerm (fun α k ↦
        ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)‖ ≤
      (1 / 2 : ℝ) * (ρₙ * h) ^ 2 := by
  have hcont_s : Continuous (fun ζ : ℝ ↦ singleSpinTerm (e (tₙ + ζ))) :=
    continuous_singleSpinTerm_of_cont fun α k ↦ (he α k).comp (continuous_const.add continuous_id)
  have hwedge_op : ∀ ξ ζ : ℝ,
      singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ)) =
        (-(Complex.I / 2)) • (singleSpinTerm (e (tₙ + ξ)) * singleSpinTerm (e (tₙ + ζ)) -
          singleSpinTerm (e (tₙ + ζ)) * singleSpinTerm (e (tₙ + ξ))) := fun ξ ζ ↦ by
    rw [wedgeProd_self_eq_spinCross, comm_singleSpinTerm_eq_spinCross, smul_smul]
    have hcoeff : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      have : -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      rw [this, Complex.I_mul_I, neg_neg]
    rw [hcoeff, one_smul]
  have hcont_w_pair : ∀ α k, Continuous (fun p : ℝ × ℝ ↦
      wedgeProd e e (tₙ + p.1) (tₙ + p.2) α k) := fun α k ↦ by
    have he' : ∀ β, Continuous (fun t ↦ e (tₙ + t) β k) := fun β ↦
      (he β k).comp (continuous_const.add continuous_id)
    cases α with
    | X =>
      exact ((he' .Y).comp continuous_fst).mul ((he' .Z).comp continuous_snd)
        |>.sub (((he' .Z).comp continuous_fst).mul ((he' .Y).comp continuous_snd))
    | Y =>
      exact ((he' .Z).comp continuous_fst).mul ((he' .X).comp continuous_snd)
        |>.sub (((he' .X).comp continuous_fst).mul ((he' .Z).comp continuous_snd))
    | Z =>
      exact ((he' .X).comp continuous_fst).mul ((he' .Y).comp continuous_snd)
        |>.sub (((he' .Y).comp continuous_fst).mul ((he' .X).comp continuous_snd))
  have hcont_inner : ∀ α k, Continuous (fun ζ : ℝ ↦
      ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) := fun α k ↦ by
    have hsub : ∀ β γ : PauliAxis, Continuous (fun ζ : ℝ ↦
        ∫ ξ in (0 : ℝ)..ζ, (e (tₙ + ξ) β k * e (tₙ + ζ) γ k -
          e (tₙ + ξ) γ k * e (tₙ + ζ) β k)) := fun β γ ↦ by
      have hβ : Continuous (fun t ↦ e (tₙ + t) β k) :=
        (he β k).comp (continuous_const.add continuous_id)
      have hγ : Continuous (fun t ↦ e (tₙ + t) γ k) :=
        (he γ k).comp (continuous_const.add continuous_id)
      have heq : (fun ζ : ℝ ↦ ∫ ξ in (0 : ℝ)..ζ,
            (e (tₙ + ξ) β k * e (tₙ + ζ) γ k - e (tₙ + ξ) γ k * e (tₙ + ζ) β k)) =
          fun ζ ↦ (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) β k) * e (tₙ + ζ) γ k -
            (∫ ξ in (0 : ℝ)..ζ, e (tₙ + ξ) γ k) * e (tₙ + ζ) β k := by
        ext ζ
        have hc1 : Continuous (fun ξ : ℝ ↦ e (tₙ + ξ) β k * e (tₙ + ζ) γ k) :=
          hβ.mul continuous_const
        have hc2 : Continuous (fun ξ : ℝ ↦ e (tₙ + ξ) γ k * e (tₙ + ζ) β k) :=
          hγ.mul continuous_const
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 ζ)
          (hc2.intervalIntegrable 0 ζ),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      rw [heq]
      exact ((intervalIntegral.continuous_primitive (fun a b ↦ hβ.intervalIntegrable a b) 0).mul hγ)
        |>.sub
        ((intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) 0).mul hβ)
    cases α with
    | X => exact hsub .Y .Z
    | Y => exact hsub .Z .X
    | Z => exact hsub .X .Y
  rw [← integral_singleSpinTerm_eq
    (fun ζ α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) hcont_inner]
  have hinner_eq : ∀ ζ : ℝ,
      singleSpinTerm (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) =
      ∫ ξ in (0 : ℝ)..ζ, singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ)) := fun ζ ↦
    (integral_singleSpinTerm_eq (fun ξ ↦ wedgeProd e e (tₙ + ξ) (tₙ + ζ))
      (fun α k ↦ (hcont_w_pair α k).comp (continuous_id.prodMk continuous_const)) 0 ζ).symm
  have hcont_outer : Continuous (fun ζ : ℝ ↦
      singleSpinTerm (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)) :=
    continuous_singleSpinTerm_of_cont hcont_inner
  refine (intervalIntegral.norm_integral_le_integral_norm hh).trans ?_
  have hpt : ∀ ζ ∈ Set.Icc (0 : ℝ) h,
      ‖singleSpinTerm (fun α k ↦ ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)‖ ≤
        ρₙ ^ 2 * ζ := fun ζ hζ ↦ by
    rw [hinner_eq ζ]
    refine (intervalIntegral.norm_integral_le_integral_norm hζ.1).trans ?_
    have hcont_in : Continuous (fun ξ : ℝ ↦ singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ))) :=
      continuous_singleSpinTerm_of_cont fun α k ↦
        (hcont_w_pair α k).comp (continuous_id.prodMk continuous_const)
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hζ.1
      (hcont_in.norm.intervalIntegrable 0 ζ)
      ((continuous_const : Continuous (fun _ : ℝ ↦ ρₙ ^ 2)).intervalIntegrable 0 ζ)
      fun ξ hξ ↦ show ‖singleSpinTerm (wedgeProd e e (tₙ + ξ) (tₙ + ζ))‖ ≤ ρₙ ^ 2 by
      rw [hwedge_op ξ ζ, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have h1 : ‖singleSpinTerm (e (tₙ + ξ))‖ ≤ ρₙ :=
        (norm_singleSpinTerm_le_norm_fullHam _ C).trans
          (hnorm (tₙ + ξ) ⟨by linarith [hξ.1], by linarith [hξ.2, hζ.2]⟩)
      have h2 : ‖singleSpinTerm (e (tₙ + ζ))‖ ≤ ρₙ :=
        (norm_singleSpinTerm_le_norm_fullHam _ C).trans
          (hnorm (tₙ + ζ) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
      have hcomm : ‖singleSpinTerm (e (tₙ + ξ)) * singleSpinTerm (e (tₙ + ζ)) -
          singleSpinTerm (e (tₙ + ζ)) * singleSpinTerm (e (tₙ + ξ))‖ ≤ 2 * ρₙ ^ 2 := by
        calc ‖_ - _‖ ≤ ‖singleSpinTerm (e (tₙ + ξ)) * singleSpinTerm (e (tₙ + ζ))‖ +
                ‖singleSpinTerm (e (tₙ + ζ)) * singleSpinTerm (e (tₙ + ξ))‖ := norm_sub_le _ _
          _ ≤ ‖singleSpinTerm (e (tₙ + ξ))‖ * ‖singleSpinTerm (e (tₙ + ζ))‖ +
                ‖singleSpinTerm (e (tₙ + ζ))‖ * ‖singleSpinTerm (e (tₙ + ξ))‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ ρₙ * ρₙ + ρₙ * ρₙ := add_le_add
              (mul_le_mul h1 h2 (norm_nonneg _) hρ) (mul_le_mul h2 h1 (norm_nonneg _) hρ)
          _ = 2 * ρₙ ^ 2 := by ring
      nlinarith
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  have hc_rhs : Continuous (fun ζ : ℝ ↦ ρₙ ^ 2 * ζ) := continuous_const.mul continuous_id
  have houter := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
    (hcont_outer.norm.intervalIntegrable 0 h) (hc_rhs.intervalIntegrable 0 h) hpt
  rw [intervalIntegral.integral_const_mul, integral_id] at houter
  refine houter.trans_eq ?_
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  ring

/-- Operator-norm bound on the effective single-spin term $\mathbf{r}(t_n)^\top \mathbb{S}$:
$\|\mathbf{r}(t_n)^\top \mathbb{S}\| \le \rho_n h + \frac{1}{2} (\rho_n h)^2$. -/
theorem norm_singleSpinTerm_rVec_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖singleSpinTerm (rVec e tₙ h)‖ ≤ ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2 := by
  have hr_split : singleSpinTerm (rVec e tₙ h) =
      singleSpinTerm (muVec e tₙ h) -
        singleSpinTerm (fun α k ↦
          ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) := by
    rw [← singleSpinTerm_sub]; rfl
  rw [hr_split]
  have hmu : ‖singleSpinTerm (muVec e tₙ h)‖ ≤ ρₙ * h := by
    have hmu_eq : singleSpinTerm (muVec e tₙ h) = ∫ ζ in (0 : ℝ)..h, singleSpinTerm (e (tₙ + ζ)) :=
      (integral_singleSpinTerm_eq (fun ζ ↦ e (tₙ + ζ))
        (fun α k ↦ (he α k).comp (continuous_const.add continuous_id)) 0 h).symm
    rw [hmu_eq]
    have hcont_s : Continuous (fun ζ : ℝ ↦ singleSpinTerm (e (tₙ + ζ))) :=
      continuous_singleSpinTerm_of_cont fun α k ↦ (he α k).comp (continuous_const.add continuous_id)
    refine (intervalIntegral.norm_integral_le_integral_norm hh).trans ?_
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
      (hcont_s.norm.intervalIntegrable 0 h)
      ((continuous_const : Continuous (fun _ : ℝ ↦ ρₙ)).intervalIntegrable 0 h) fun ζ hζ ↦
      (norm_singleSpinTerm_le_norm_fullHam (e (tₙ + ζ)) C).trans
        (hnorm (tₙ + ζ) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  have hw := norm_double_wedge_singleSpinTerm_le he C hh hρ hnorm
  exact (norm_sub_le _ _).trans (add_le_add hmu hw)

/-- Decomposition of $W(t_n)$ into $\Theta_1(t_n)$, the wedge-product correction, and the
single-spin commutator $[E(t_n), -i \mathbf{r}(t_n)^\top \mathbb{S}]$. -/
theorem norm_eliminatedOp_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖eliminatedOp e C tₙ h‖ ≤
      ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2 +
        2 * ‖eliminatorOp e tₙ h‖ * (ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2) := by
  let E := eliminatorOp e tₙ h
  let R := (-Complex.I) • singleSpinTerm (rVec e tₙ h)
  let Δ := Complex.I • singleSpinTerm (fun α k ↦
    ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k)
  have hER : E * R - R * E =
      (-Complex.I * ((4 / h : ℝ) : ℂ)) •
        singleSpinTerm (spinCross (uVec e tₙ h) (rVec e tₙ h)) := by
    simp only [E, R, eliminatorOp_def, smul_mul_smul_comm]
    rw [mul_comm (-Complex.I) (-Complex.I * ((2 / h : ℝ) : ℂ)), ← smul_sub,
      comm_singleSpinTerm_eq_spinCross, smul_smul]
    congr 1
    have hcast : ((4 / h : ℝ) : ℂ) = 2 * ((2 / h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    linear_combination 2 * ((2 / h : ℝ) : ℂ) * Complex.I * Complex.I_sq
  have hW_split : eliminatedOp e C tₙ h = theta1 e C tₙ h + Δ + (E * R - R * E) := by
    rw [eliminatedOp_def, theta1_eq_commonStructure he C tₙ h, hER]
    have hcs1 : commonStructure (rTildeVec e tₙ h) C h =
        (-Complex.I) • singleSpinTerm (rTildeVec e tₙ h) +
          (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
    have hcs2 : commonStructure (muVec e tₙ h) C h =
        (-Complex.I) • singleSpinTerm (muVec e tₙ h) +
          (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C := rfl
    have hrt : singleSpinTerm (rTildeVec e tₙ h) =
        singleSpinTerm (rVec e tₙ h) +
          ((4 / h : ℝ) : ℂ) • singleSpinTerm (spinCross (uVec e tₙ h) (rVec e tₙ h)) := by
      rw [← singleSpinTerm_smul, ← singleSpinTerm_add]; rfl
    have hr : singleSpinTerm (rVec e tₙ h) =
        singleSpinTerm (muVec e tₙ h) -
          singleSpinTerm (fun α k ↦
            ∫ ζ in (0 : ℝ)..h, ∫ ξ in (0 : ℝ)..ζ, wedgeProd e e (tₙ + ξ) (tₙ + ζ) α k) := by
      rw [← singleSpinTerm_sub]; rfl
    rw [hcs1, hcs2, hrt, hr, smul_add, smul_sub, smul_smul]
    dsimp only [Δ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hT1 : ‖theta1 e C tₙ h‖ ≤ ρₙ * h := by
    rw [theta1_def, NumericalAnalysis.magnusOrder2_def, NumericalAnalysis.magnusTerm1_def]
    have hcont_A : Continuous (fun ζ : ℝ ↦ schrodingerGen e C (tₙ + ζ)) := by
      have hc : Continuous (fun ζ : ℝ ↦ singleSpinTerm (e (tₙ + ζ))) :=
        continuous_singleSpinTerm_of_cont fun α k ↦
          (he α k).comp (continuous_const.add continuous_id)
      change Continuous fun ζ ↦ (-Complex.I) • (singleSpinTerm (e (tₙ + ζ)) + interactionHam C)
      exact (hc.add continuous_const).const_smul (-Complex.I)
    refine (intervalIntegral.norm_integral_le_integral_norm hh.le).trans ?_
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh.le
      (hcont_A.norm.intervalIntegrable 0 h)
      ((continuous_const : Continuous (fun _ : ℝ ↦ ρₙ)).intervalIntegrable 0 h) fun ζ hζ ↦ by
      have hA : schrodingerGen e C (tₙ + ζ) = (-Complex.I) • fullHam e C (tₙ + ζ) := rfl
      rw [hA, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hnorm (tₙ + ζ) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  have hΔ : ‖Δ‖ ≤ (1 / 2 : ℝ) * (ρₙ * h) ^ 2 := by
    dsimp only [Δ]
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_double_wedge_singleSpinTerm_le he C hh.le hρ hnorm
  have hR : ‖R‖ ≤ ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2 := by
    dsimp only [R]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact norm_singleSpinTerm_rVec_le he C hh.le hρ hnorm
  have hcomm : ‖E * R - R * E‖ ≤ 2 * ‖E‖ * (ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2) := by
    calc ‖E * R - R * E‖ ≤ ‖E * R‖ + ‖R * E‖ := norm_sub_le _ _
      _ ≤ ‖E‖ * ‖R‖ + ‖R‖ * ‖E‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖E‖ * ‖R‖ := by ring
      _ ≤ 2 * ‖E‖ * (ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
  rw [hW_split]
  calc ‖theta1 e C tₙ h + Δ + (E * R - R * E)‖
      ≤ ‖theta1 e C tₙ h + Δ‖ + ‖E * R - R * E‖ := norm_add_le _ _
    _ ≤ (‖theta1 e C tₙ h‖ + ‖Δ‖) + ‖E * R - R * E‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- In the small-step regime $\rho_n h \le 1$, the modified generator satisfies
$\|W(t_n)\| \le \frac{9}{4} \rho_n h$. -/
theorem norm_eliminatedOp_le_of_mul_le_one {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρₙ) (hρh : ρₙ * h ≤ 1)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖eliminatedOp e C tₙ h‖ ≤ (9 / 4 : ℝ) * (ρₙ * h) := by
  have hb0 : 0 ≤ ρₙ * h := mul_nonneg hρ hh.le
  have hE := norm_eliminatorOp_le_rho he C hh hnorm
  have hW := norm_eliminatedOp_le he C hh hρ hnorm
  have hsq : (ρₙ * h) ^ 2 ≤ ρₙ * h := by nlinarith
  have hcb : (ρₙ * h) ^ 3 ≤ ρₙ * h := by nlinarith
  nlinarith [norm_nonneg (eliminatorOp e tₙ h)]

/-! ### 3. Exact Similarity Conjugation Identity and Theorem 2 -/

/-- Exact algebraic cancellation of the interaction commutator: for $h \ne 0$ and continuous
controls, $W(t_n) - [E(t_n), W(t_n)] - \Theta_2(t_n) = -[E(t_n), [E(t_n), -i \mathbf{r}(t_n)^\top
\mathbb{S}]]$. -/
theorem eliminatedOp_sub_comm_eliminatorOp_sub_theta2 {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) (C : InteractionTensor M)
    (tₙ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let E := eliminatorOp e tₙ h
    let W := eliminatedOp e C tₙ h
    let R := (-Complex.I) • singleSpinTerm (rVec e tₙ h)
    W - (E * W - W * E) - theta2 e C tₙ h =
      -(E * (E * R - R * E) - (E * R - R * E) * E) := by
  dsimp only
  set E := eliminatorOp e tₙ h
  set W := eliminatedOp e C tₙ h
  set R := (-Complex.I) • singleSpinTerm (rVec e tₙ h)
  set K := (-Complex.I * ((h / 2 : ℝ) : ℂ)) • interactionOp C
  have hER : E * R - R * E =
      (-Complex.I * ((4 / h : ℝ) : ℂ)) •
        singleSpinTerm (spinCross (uVec e tₙ h) (rVec e tₙ h)) := by
    simp only [E, R, eliminatorOp_def, smul_mul_smul_comm]
    rw [mul_comm (-Complex.I) (-Complex.I * ((2 / h : ℝ) : ℂ)), ← smul_sub,
      comm_singleSpinTerm_eq_spinCross, smul_smul]
    congr 1
    have hcast : ((4 / h : ℝ) : ℂ) = 2 * ((2 / h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    linear_combination 2 * ((2 / h : ℝ) : ℂ) * Complex.I * Complex.I_sq
  have hEK : E * K - K * E =
      -(singleSpinTerm (uVec e tₙ h) * interactionOp C -
        interactionOp C * singleSpinTerm (uVec e tₙ h)) := by
    simp only [E, K, eliminatorOp_def, smul_mul_smul_comm]
    rw [mul_comm (-Complex.I * ((h / 2 : ℝ) : ℂ)) (-Complex.I * ((2 / h : ℝ) : ℂ)), ← smul_sub]
    have hcoeff : (-Complex.I * ((2 / h : ℝ) : ℂ)) * (-Complex.I * ((h / 2 : ℝ) : ℂ)) = -1 := by
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
      have hprod : ((2 / h : ℝ) : ℂ) * ((h / 2 : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hhC]
      calc (-Complex.I * ((2 / h : ℝ) : ℂ)) * (-Complex.I * ((h / 2 : ℝ) : ℂ))
          = (Complex.I * Complex.I) * (((2 / h : ℝ) : ℂ) * ((h / 2 : ℝ) : ℂ)) := by ring
        _ = (-1) * 1 := by rw [Complex.I_mul_I, hprod]
        _ = -1 := by ring
    rw [hcoeff, neg_one_smul]
  have hW : W = R + (E * R - R * E) + K := by
    rw [hER]
    have hcs : W = (-Complex.I) • singleSpinTerm (rTildeVec e tₙ h) + K := rfl
    have hrt : singleSpinTerm (rTildeVec e tₙ h) =
        singleSpinTerm (rVec e tₙ h) +
          ((4 / h : ℝ) : ℂ) • singleSpinTerm (spinCross (uVec e tₙ h) (rVec e tₙ h)) := by
      rw [← singleSpinTerm_smul, ← singleSpinTerm_add]; rfl
    rw [hcs, hrt, smul_add, smul_smul]
  have hT2 : theta2 e C tₙ h = R + K - (E * K - K * E) := by
    rw [theta2_eq he C tₙ h, hEK, sub_neg_eq_add]; rfl
  rw [hW, hT2]
  noncomm_ring

private lemma exp_neg_mul_exp_mul_exp {M : ℕ} (E W : QubitMat M) :
    NormedSpace.exp (-E) * NormedSpace.exp W * NormedSpace.exp E =
      NormedSpace.exp (NormedSpace.exp (-E) * W * NormedSpace.exp E) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let u : (QubitMat M)ˣ :=
    ⟨NormedSpace.exp (-E), NormedSpace.exp E,
      by rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl E)),
        neg_add_cancel, NormedSpace.exp_zero],
      by rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl E)),
        add_neg_cancel, NormedSpace.exp_zero]⟩
  exact (NormedSpace.exp_units_conj u W).symm

/-- Exact second-order integral Taylor identity for similarity conjugation by $e^{\pm E}$:
$e^{-E} W e^E - (W - [E, W]) = \int_0^1 (1 - s)\, e^{-sE} [E, [E, W]] e^{sE}\,\mathrm{d}s$. -/
theorem exp_neg_mul_mul_exp_sub_sub_comm {M : ℕ} (E W : QubitMat M) :
    NormedSpace.exp (-E) * W * NormedSpace.exp E - (W - (E * W - W * E)) =
      ∫ s in (0 : ℝ)..1,
        (1 - s) • (NormedSpace.exp ((-s) • E) *
          (E * (E * W - W * E) - (E * W - W * E) * E) * NormedSpace.exp (s • E)) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → QubitMat M := fun s ↦ NormedSpace.exp ((-s) • E) * W * NormedSpace.exp (s • E)
  let C₁ : QubitMat M := E * W - W * E
  let C₂ : QubitMat M := E * C₁ - C₁ * E
  let g₁_pos : ℝ → QubitMat M := fun s ↦ NormedSpace.exp ((-s) • E) * C₁ * NormedSpace.exp (s • E)
  let g₂ : ℝ → QubitMat M := fun s ↦ NormedSpace.exp ((-s) • E) * C₂ * NormedSpace.exp (s • E)
  have hconj_deriv : ∀ (X : QubitMat M) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • E) * X * NormedSpace.exp (t • E))
        (-(NormedSpace.exp ((-s) • E) * (E * X - X * E) * NormedSpace.exp (s • E))) s := by
    intro X s
    have hL : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • E))
        (-(NormedSpace.exp ((-s) • E) * E)) s := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) s := (hasDerivAt_id s).neg
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const E (-s)).scomp s hneg
    have hR : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • E))
        (E * NormedSpace.exp (s • E)) s :=
      hasDerivAt_exp_smul_const' E s
    have hLX : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • E) * X)
        (-(NormedSpace.exp ((-s) • E) * E) * X) s :=
      hL.mul_const X
    have hfull := hLX.mul hR
    convert hfull using 1
    noncomm_ring
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (-g₁_pos s) s := fun s ↦ hconj_deriv W s
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁_pos (-g₂ s) s := fun s ↦ hconj_deriv C₁ s
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ g t - (1 - t) • g₁_pos t) ((1 - s) • g₂ s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) • g₁_pos t)
        ((1 - s) • (-g₂ s) + (-1 : ℝ) • g₁_pos s) s :=
      h1.smul (hg₁_deriv s)
    have h3 := (hg_deriv s).sub h2
    convert h3 using 1
    simp only [smul_neg, neg_smul, one_smul]
    abel
  have hcont_g₂ : Continuous (fun s : ℝ ↦ (1 - s) • g₂ s) := by
    have h1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • E)) :=
      NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
    have h2 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • E)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (continuous_const.sub continuous_id).smul ((h1.mul continuous_const).mul h2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_g₂.intervalIntegrable 0 1)]
  simp only [g, g₁_pos, C₁, sub_self, zero_smul, sub_zero, neg_smul, one_smul, neg_zero,
    NormedSpace.exp_zero, one_mul, mul_one]

/-- Commutator-elimination error bound: for strictly pairwise couplings, differentiable controls
with $\|e'(t)\|_\infty \le \gamma_n$ and $\|\mathcal{H}(t)\| \le \rho_n$ on $[t_n, t_n + h]$,
and every step size $h > 0$,
$$\|e^{-E(t_n)} e^{W(t_n)} e^{E(t_n)} - e^{\Theta_2(t_n)}\| \le
(M^2 \gamma_n^2 \rho_n + 2 M \gamma_n \rho_n^3) h^5.$$ -/
theorem commutator_elimination_error_bound {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he_diff : ∀ α k, Differentiable ℝ (fun t ↦ e t α k))
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C)
    {tₙ h ρₙ γₙ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρₙ) (hγ : 0 ≤ γₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ)
    (hderiv : ∀ t ∈ Set.Icc tₙ (tₙ + h), ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γₙ) :
    ‖NormedSpace.exp (-eliminatorOp e tₙ h) * NormedSpace.exp (eliminatedOp e C tₙ h) *
        NormedSpace.exp (eliminatorOp e tₙ h) - NormedSpace.exp (theta2 e C tₙ h)‖ ≤
      ((M : ℝ) ^ 2 * γₙ ^ 2 * ρₙ + 2 * (M : ℝ) * γₙ * ρₙ ^ 3) * h ^ 5 := by
  have he : ∀ α k, Continuous (fun t ↦ e t α k) := fun α k ↦ (he_diff α k).continuous
  set E := eliminatorOp e tₙ h
  set W := eliminatedOp e C tₙ h
  set R := (-Complex.I) • singleSpinTerm (rVec e tₙ h)
  set a : ℝ := (M : ℝ) * γₙ * h ^ 2
  set b : ℝ := ρₙ * h
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hrhs_eq : ((M : ℝ) ^ 2 * γₙ ^ 2 * ρₙ + 2 * (M : ℝ) * γₙ * ρₙ ^ 3) * h ^ 5 =
      a ^ 2 * b + 2 * a * b ^ 3 := by dsimp only [a, b]; ring
  rw [hrhs_eq]
  have hE_skew : star E = -E := eliminatorOp_conjTranspose e tₙ h
  have hW_skew : star W = -W := eliminatedOp_conjTranspose e hC tₙ h
  have hT2_skew : star (theta2 e C tₙ h) = -theta2 e C tₙ h := theta2_conjTranspose he hC tₙ h
  have hU_E : NormedSpace.exp E ∈ unitary (QubitMat M) := exp_eliminatorOp_mem_unitaryGroup e tₙ h
  have hU_nE : NormedSpace.exp (-E) ∈ unitary (QubitMat M) :=
    exp_neg_eliminatorOp_mem_unitaryGroup e tₙ h
  have hU_W : NormedSpace.exp W ∈ unitary (QubitMat M) :=
    exp_eliminatedOp_mem_unitaryGroup e hC tₙ h
  have hU_T2 : NormedSpace.exp (theta2 e C tₙ h) ∈ unitary (QubitMat M) :=
    exp_theta2_mem_unitaryGroup he hC tₙ h
  -- First establish the exact generator-difference bound via skew-Hermiticity
  have hgen_le : ‖NormedSpace.exp (-E) * NormedSpace.exp W * NormedSpace.exp E -
      NormedSpace.exp (theta2 e C tₙ h)‖ ≤
      4 * ‖E‖ ^ 2 * ‖R‖ + 2 * ‖E‖ ^ 2 * ‖W‖ := by
    rw [exp_neg_mul_exp_mul_exp E W]
    have hconj_skew : star (NormedSpace.exp (-E) * W * NormedSpace.exp E) =
        -(NormedSpace.exp (-E) * W * NormedSpace.exp E) := by
      have hstar_E : star (NormedSpace.exp E) = NormedSpace.exp (-E) := by
        have h1 : star (NormedSpace.exp E) * NormedSpace.exp E = 1 :=
          (Unitary.mem_iff.mp hU_E).1
        have h3 := congr_arg (· * NormedSpace.exp (-E)) h1
        have h4 : NormedSpace.exp E * NormedSpace.exp (-E) = 1 := by
          let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl E)),
            add_neg_cancel, NormedSpace.exp_zero]
        simpa only [mul_assoc, h4, mul_one, one_mul] using h3
      have hstar_nE : star (NormedSpace.exp (-E)) = NormedSpace.exp E := by
        simpa only [star_star] using (congr_arg star hstar_E).symm
      rw [star_mul, star_mul, hstar_E, hstar_nE, hW_skew, neg_mul, mul_neg, mul_assoc]
    refine (NumericalAnalysis.norm_exp_sub_exp_le_of_skew hconj_skew hT2_skew).trans ?_
    have hdiff : NormedSpace.exp (-E) * W * NormedSpace.exp E - theta2 e C tₙ h =
        (NormedSpace.exp (-E) * W * NormedSpace.exp E - (W - (E * W - W * E))) +
          (W - (E * W - W * E) - theta2 e C tₙ h) := by abel
    rw [hdiff, exp_neg_mul_mul_exp_sub_sub_comm E W,
      eliminatedOp_sub_comm_eliminatorOp_sub_theta2 he C tₙ hh.ne']
    have hT1 : ‖-(E * (E * R - R * E) - (E * R - R * E) * E)‖ ≤ 4 * ‖E‖ ^ 2 * ‖R‖ := by
      rw [norm_neg]
      have hc1 : ‖E * R - R * E‖ ≤ 2 * ‖E‖ * ‖R‖ := by
        calc ‖E * R - R * E‖ ≤ ‖E * R‖ + ‖R * E‖ := norm_sub_le _ _
          _ ≤ ‖E‖ * ‖R‖ + ‖R‖ * ‖E‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖E‖ * ‖R‖ := by ring
      calc ‖E * (E * R - R * E) - (E * R - R * E) * E‖
          ≤ ‖E * (E * R - R * E)‖ + ‖(E * R - R * E) * E‖ := norm_sub_le _ _
        _ ≤ ‖E‖ * ‖E * R - R * E‖ + ‖E * R - R * E‖ * ‖E‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖E‖ * ‖E * R - R * E‖ := by ring
        _ ≤ 2 * ‖E‖ * (2 * ‖E‖ * ‖R‖) := mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = 4 * ‖E‖ ^ 2 * ‖R‖ := by ring
    have hT2 : ‖∫ s in (0 : ℝ)..1,
        (1 - s) • (NormedSpace.exp ((-s) • E) *
          (E * (E * W - W * E) - (E * W - W * E) * E) * NormedSpace.exp (s • E))‖ ≤
        2 * ‖E‖ ^ 2 * ‖W‖ := by
      let C₂ : QubitMat M := E * (E * W - W * E) - (E * W - W * E) * E
      have hC₂ : ‖C₂‖ ≤ 4 * ‖E‖ ^ 2 * ‖W‖ := by
        have hc1 : ‖E * W - W * E‖ ≤ 2 * ‖E‖ * ‖W‖ := by
          calc ‖E * W - W * E‖ ≤ ‖E * W‖ + ‖W * E‖ := norm_sub_le _ _
            _ ≤ ‖E‖ * ‖W‖ + ‖W‖ * ‖E‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ = 2 * ‖E‖ * ‖W‖ := by ring
        calc ‖C₂‖ ≤ ‖E * (E * W - W * E)‖ + ‖(E * W - W * E) * E‖ := norm_sub_le _ _
          _ ≤ ‖E‖ * ‖E * W - W * E‖ + ‖E * W - W * E‖ * ‖E‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖E‖ * ‖E * W - W * E‖ := by ring
          _ ≤ 2 * ‖E‖ * (2 * ‖E‖ * ‖W‖) := mul_le_mul_of_nonneg_left hc1 (by positivity)
          _ = 4 * ‖E‖ ^ 2 * ‖W‖ := by ring
      have hcont_int : Continuous (fun s : ℝ ↦
          (1 - s) • (NormedSpace.exp ((-s) • E) * C₂ * NormedSpace.exp (s • E))) := by
        let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
        have h1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • E)) :=
          NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
        have h2 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • E)) :=
          NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
        exact (continuous_const.sub continuous_id).smul ((h1.mul continuous_const).mul h2)
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖(1 - s) • (NormedSpace.exp ((-s) • E) * C₂ * NormedSpace.exp (s • E))‖ ≤
            (1 - s) * (4 * ‖E‖ ^ 2 * ‖W‖) := fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
        have hu1 : NormedSpace.exp ((-s) • E) ∈ unitary (QubitMat M) :=
          NumericalAnalysis.exp_mem_unitary_of_skew (by
            rw [star_smul, star_trivial, hE_skew, smul_neg])
        have hu2 : NormedSpace.exp (s • E) ∈ unitary (QubitMat M) :=
          NumericalAnalysis.exp_mem_unitary_of_skew (by
            rw [star_smul, star_trivial, hE_skew, smul_neg])
        rw [CStarRing.norm_mul_mem_unitary _ hu2, CStarRing.norm_mem_unitary_mul _ hu1]
        exact mul_le_mul_of_nonneg_left hC₂ (by linarith [hs.2])
      have hc_rhs : Continuous (fun s : ℝ ↦ (1 - s) * (4 * ‖E‖ ^ 2 * ‖W‖)) :=
        (continuous_const.sub continuous_id).mul continuous_const
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hcont_int.norm.intervalIntegrable 0 1) (hc_rhs.intervalIntegrable 0 1) hpt
      have hhalf_int : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
        have hid : Continuous (fun s : ℝ ↦ s) := continuous_id
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
          (hid.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
        norm_num
      rw [intervalIntegral.integral_mul_const, hhalf_int] at hle
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hEa : ‖E‖ ≤ a / 4 := by
    have h1 := norm_eliminatorOp_le he_diff hh hγ hderiv
    exact h1.trans_eq (by dsimp only [a]; ring)
  have hEb : ‖E‖ ≤ b / 4 := by
    have h1 := norm_eliminatorOp_le_rho he C hh hnorm
    exact h1.trans_eq (by dsimp only [b]; ring)
  have hR_le : ‖R‖ ≤ b + (1 / 2 : ℝ) * b ^ 2 := by
    dsimp only [R, b]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact norm_singleSpinTerm_rVec_le he C hh.le hρ hnorm
  have hW_le : ‖W‖ ≤ b + (1 / 2 : ℝ) * b ^ 2 + 2 * ‖E‖ * (b + (1 / 2 : ℝ) * b ^ 2) :=
    norm_eliminatedOp_le he C hh hρ hnorm
  have hpos1 : 0 ≤ a ^ 2 * b := by positivity
  have hpos2 : 0 ≤ a * b ^ 3 := by positivity
  -- Case split on small step (b ≤ 1) vs large step (b > 1)
  by_cases hb1 : b ≤ 1
  · have hE2 : ‖E‖ ^ 2 ≤ a ^ 2 / 16 := by nlinarith [norm_nonneg E]
    have hR1 : ‖R‖ ≤ (3 / 2 : ℝ) * b := by nlinarith
    have hW1 : ‖W‖ ≤ (9 / 4 : ℝ) * b := by
      have hsq : b ^ 2 ≤ b := by nlinarith
      have hcb : b ^ 3 ≤ b := by nlinarith
      nlinarith [norm_nonneg E]
    have h1 : 4 * ‖E‖ ^ 2 * ‖R‖ ≤ (3 / 8 : ℝ) * a ^ 2 * b := by
      have : 4 * ‖E‖ ^ 2 * ‖R‖ ≤ 4 * (a ^ 2 / 16) * ((3 / 2 : ℝ) * b) := by gcongr
      linarith
    have h2 : 2 * ‖E‖ ^ 2 * ‖W‖ ≤ (9 / 32 : ℝ) * a ^ 2 * b := by
      have : 2 * ‖E‖ ^ 2 * ‖W‖ ≤ 2 * (a ^ 2 / 16) * ((9 / 4 : ℝ) * b) := by gcongr
      linarith
    linarith [hgen_le, h1, h2]
  · push Not at hb1
    by_cases hab : 1 ≤ a * b ^ 3
    · have hU_prod : NormedSpace.exp (-E) * NormedSpace.exp W * NormedSpace.exp E ∈
          unitary (QubitMat M) :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ hU_nE hU_W) hU_E
      have hle2 : ‖NormedSpace.exp (-E) * NormedSpace.exp W * NormedSpace.exp E -
          NormedSpace.exp (theta2 e C tₙ h)‖ ≤ 2 := by
        calc ‖_ - _‖ ≤ ‖NormedSpace.exp (-E) * NormedSpace.exp W * NormedSpace.exp E‖ +
              ‖NormedSpace.exp (theta2 e C tₙ h)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (NumericalAnalysis.norm_mem_unitary_le_one hU_prod)
              (NumericalAnalysis.norm_mem_unitary_le_one hU_T2)
          _ = 2 := by norm_num
      linarith
    · push Not at hab
      have hE2 : ‖E‖ ^ 2 ≤ a * b / 16 := by
        have hm := mul_le_mul hEa hEb (norm_nonneg E) (by positivity)
        nlinarith [sq_nonneg ‖E‖]
      have hR2 : ‖R‖ ≤ (3 / 2 : ℝ) * b ^ 2 := by nlinarith
      have hab2 : a * b ^ 2 ≤ b ^ 2 := by
        have h1 : a * b ^ 2 * b < 1 * b ^ 2 := by nlinarith [sq_nonneg b]
        nlinarith
      have hW2 : ‖W‖ ≤ (9 / 4 : ℝ) * b ^ 2 := by
        have h2E : 2 * ‖E‖ * (b + (1 / 2 : ℝ) * b ^ 2) ≤ (3 / 4 : ℝ) * b ^ 2 := by
          have h1 : 2 * ‖E‖ * (b + (1 / 2 : ℝ) * b ^ 2) ≤ 2 * (a / 4) * ((3 / 2 : ℝ) * b ^ 2) :=
            mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
          linarith
        nlinarith
      have h1 : 4 * ‖E‖ ^ 2 * ‖R‖ ≤ (3 / 8 : ℝ) * a * b ^ 3 := by
        have : 4 * ‖E‖ ^ 2 * ‖R‖ ≤ 4 * (a * b / 16) * ((3 / 2 : ℝ) * b ^ 2) := by gcongr
        linarith
      have h2 : 2 * ‖E‖ ^ 2 * ‖W‖ ≤ (9 / 32 : ℝ) * a * b ^ 3 := by
        have : 2 * ‖E‖ ^ 2 * ‖W‖ ≤ 2 * (a * b / 16) * ((9 / 4 : ℝ) * b ^ 2) := by gcongr
        linarith
      linarith [hgen_le, h1, h2]

end Papers.arxiv_2312_08310
