module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.Integrability
public import Papers.arxiv_2302_05108.Examples
public import Papers.arxiv_2302_05108.PoleDynamics
public import Papers.arxiv_2302_05108.Solitons

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

Formalizes `0`-sorry, standard-Lean-axioms disproofs for every literal typographical discrepancy
in `preprintR.tex` (`arXiv:2302.05108v1`), together with explicit
non-vacuity witnesses inhabiting the paper's admissibility predicates and solution hypotheses.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`), lines 419, 447, 458, 459,
  480, 568–569, 624, 649–650, 664, 839, 841, 900, 902.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Filter MeasureTheory Set Topology

public section

noncomputable section

/-! ### Non-vacuity witnesses -/

private def waveOneWitness : WaveParams 1 where
  k := ![1]; v := ![-1]; x0 := ![0]; ρ := 1; χ := 0

private def waveTwoWitness : WaveParams 2 where
  k := ![1, 2]; v := ![-1, 3]; x0 := ![0, 0]; ρ := 1; χ := 0

private def defocOneWitness : WaveParams 1 where
  k := ![1 / 2]; v := ![-1]; x0 := ![0]; ρ := 1; χ := 0

private def defocTwoWitness : WaveParams 2 where
  k := ![1 / 2, 1 / 4]; v := ![-1, -3 / 2]; x0 := ![0, 0]; ρ := 1; χ := 0

/-- Explicit 1-soliton parameters `(v_1 = 0, x_{10} = 0, \rho = 1, \chi = 0)`. -/
def oneSolitonExample : SolitonParams 1 where
  v := ![0]; x0 := ![0]; ρ := 1; χ := 0

private lemma waveOneWitness_admissible : IsAdmissibleWaveParams waveOneWitness := by
  refine ⟨by simp [waveOneWitness], by simp [waveOneWitness], ?_, ?_, ?_⟩
  · intro j; fin_cases j; simp [waveOneWitness]
  · intro j hj; fin_cases j; exact absurd rfl hj
  · intro j l _ hjl; fin_cases j; fin_cases l; simp at hjl

private lemma waveTwoWitness_admissible : IsAdmissibleWaveParams waveTwoWitness := by
  refine ⟨by simp [waveTwoWitness], by simp [waveTwoWitness], ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [waveTwoWitness]
  · intro j hj; fin_cases j
    · exact absurd rfl hj
    · simp [waveTwoWitness]; norm_num
  · intro j l hj hjl; fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hj | exact absurd hjl (by decide)

private lemma defocOneWitness_admissible : IsAdmissibleDefocusingWaveParams defocOneWitness := by
  intro j; fin_cases j; simp [defocOneWitness]; norm_num

private lemma defocTwoWitness_admissible : IsAdmissibleDefocusingWaveParams defocTwoWitness := by
  intro j; fin_cases j <;> simp [defocTwoWitness] <;> norm_num

/-- Non-vacuity witness for `IsAdmissibleWaveParams` (`N = 1`). -/
theorem exists_admissibleWaveParams_one : ∃ W : WaveParams 1, IsAdmissibleWaveParams W :=
  ⟨waveOneWitness, waveOneWitness_admissible⟩

/-- Non-vacuity witness for `IsAdmissibleWaveParams` (`N = 2`). -/
theorem exists_admissibleWaveParams_two : ∃ W : WaveParams 2, IsAdmissibleWaveParams W :=
  ⟨waveTwoWitness, waveTwoWitness_admissible⟩

/-- Non-vacuity witness for `IsAdmissibleDefocusingWaveParams` (`N = 1`). -/
theorem exists_admissibleDefocusingWaveParams_one :
    ∃ W : WaveParams 1, IsAdmissibleDefocusingWaveParams W :=
  ⟨defocOneWitness, defocOneWitness_admissible⟩

/-- Non-vacuity witness for `IsAdmissibleDefocusingWaveParams` (`N = 2`). -/
theorem exists_admissibleDefocusingWaveParams_two :
    ∃ W : WaveParams 2, IsAdmissibleDefocusingWaveParams W :=
  ⟨defocTwoWitness, defocTwoWitness_admissible⟩

/-- Non-vacuity witness for `IsAdmissibleNPhaseParams` (`N = 2`). -/
theorem exists_admissibleNPhaseParams_two : ∃ P : NPhaseParams 2, IsAdmissibleNPhaseParams P :=
  ⟨waveTwoWitness.toNPhaseParams, (isAdmissibleWaveParams_iff waveTwoWitness).mp
    waveTwoWitness_admissible⟩

/-- Admissibility check for `oneSolitonExample` (`0 < \rho`, `v_1 = 0`, strict monotonicity). -/
theorem oneSolitonExample_admissible :
    0 < oneSolitonExample.ρ ∧ oneSolitonExample.v 0 = 0 ∧
      (∀ j : Fin 1, j ≠ 0 → 0 < oneSolitonExample.v j) ∧ StrictMono oneSolitonExample.v :=
  ⟨by simp [oneSolitonExample], by simp [oneSolitonExample],
    fun j hj ↦ absurd (Subsingleton.elim j 0) hj, Subsingleton.strictMono _⟩

/-- Non-vacuity witness for the equal-wavenumber admissibility conditions (`N = 2`). -/
theorem equalWavenumberExample_admissible :
    ∃ E : EqualWavenumberParams 2,
      0 < E.k ∧ 0 < E.ρ ∧ E.v 0 = -E.k ∧
        (∀ j : Fin 2, j ≠ 0 → E.k < E.v j) ∧
        (∀ j l : Fin 2, j ≠ 0 → j < l → E.v j + 2 * E.k < E.v l) := by
  refine ⟨⟨1, ![-1, 2], ![0, 0], 1, 0⟩, by norm_num, by norm_num, by simp, ?_, ?_⟩
  · intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num
  · intro j l hj hjl; fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hj | exact absurd hjl (by decide)

/-! ### Section 3 errata -/

/-- `(3.4a)` (`preprintR.tex:419`) prints `(1 - e^{-2 k_1 \rho}) / k_1` instead of
`(e^{2 k_1 \rho} - 1) / k_1`. -/
theorem erratum_3_4a_neg_sign :
    ¬ ∀ W : WaveParams 1, IsAdmissibleWaveParams W →
      g0NormSq W.toNPhaseParams =
        ((1 - Real.exp (-2 * W.k 0 * W.ρ)) / W.k 0) *
          ∏ j : Fin (1 - 1),
            (W.v ⟨j.1 + 1, by omega⟩ + W.k ⟨j.1 + 1, by omega⟩) /
              (W.v ⟨j.1 + 1, by omega⟩ - W.k ⟨j.1 + 1, by omega⟩) := by
  intro h
  have h0 := h waveOneWitness waveOneWitness_admissible
  rw [g0NormSq_toNPhaseParams (W := waveOneWitness) (by simp [waveOneWitness])
    (by simp [waveOneWitness])] at h0
  simp only [mul_one, waveOneWitness, Matrix.cons_val_zero] at h0
  have hexp1 : (3 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  linarith [Real.exp_pos (-2)]

/-- `(3.10a)` (`preprintR.tex:447`) omits the overall `k_1` factor in the numerator (and prints
subscript `\xi_i` instead of `\xi_1`). -/
theorem erratum_3_10a_missing_k1 :
    ¬ ∀ W : WaveParams 1, IsAdmissibleWaveParams W → ∀ x t : ℂ,
      nPhaseSol W.toNPhaseParams x t =
        g0Coeff W.toNPhaseParams /
          (Complex.exp (-Complex.I * (W.k 0 : ℂ) *
            (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) + ((W.k 0 * W.ρ : ℝ) : ℂ)) + 1) := by
  intro h
  let W : WaveParams 1 := ⟨![2], ![-2], ![0], 1, 0⟩
  have hW : IsAdmissibleWaveParams W := by
    refine ⟨by simp [W], by simp [W], ?_, ?_, ?_⟩
    · intro j; fin_cases j; simp [W]
    · intro j hj; fin_cases j; exact absurd rfl hj
    · intro j l _ hjl; fin_cases j; fin_cases l; simp at hjl
  have h0 := h W hW 0 0
  rw [onePhaseSol_eq (W := W) (by simp [W]) (by simp [W]) 0 0] at h0
  have hg_ne : g0Coeff W.toNPhaseParams ≠ 0 := by
    intro hg0
    have hn := normSq_g0Coeff ((isAdmissibleWaveParams_iff W).mp hW)
    rw [hg0, Complex.normSq_zero] at hn
    linarith [((isAdmissibleWaveParams_iff W).mp hW).g0NormSq_pos]
  have hden_ne : Complex.exp (-Complex.I * (W.k 0 : ℂ) *
      (0 - (W.v 0 : ℂ) * 0 - (W.x0 0 : ℂ)) + ((W.k 0 * W.ρ : ℝ) : ℂ)) + 1 ≠ 0 := by
    simpa [W] using Complex.ofReal_ne_zero.mpr
      (by linarith [Real.exp_pos (2 : ℝ)] : Real.exp 2 + 1 ≠ 0)
  have hnum := (div_left_inj₀ hden_ne).mp (by simpa [W] using h0)
  have h21 : ((2 : ℂ) - 1) * g0Coeff W.toNPhaseParams = 0 := by linear_combination hnum
  exact hg_ne ((mul_eq_zero.mp h21).resolve_left (by norm_num))

/-- `(3.11c)` (`preprintR.tex:458`) prints `(v_1 - k_1) / (v_2 - k_2)` instead of
`(v_1 - k_1) / (v_1 + k_1)`. -/
theorem erratum_3_11c_index_typo :
    ¬ ∀ W : WaveParams 2, IsAdmissibleDefocusingWaveParams W →
      defocG0NormSq ⟨![W.k 0], ![W.v 0], ![W.x0 0], W.ρ, W.χ⟩ =
        (W.v 0 - W.k 0) / (W.v 1 - W.k 1) := by
  intro h
  have h0 := h defocTwoWitness defocTwoWitness_admissible
  rw [defocG0NormSq_def] at h0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    defocTwoWitness, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

/-- `(3.11d)` (`preprintR.tex:459`) prints `((v_1 + k_1) / (v_1 - k_1)) \tilde{\phi}_1`
missing `e^{\cdot}` around `\tilde{\phi}_1`. -/
theorem erratum_3_11d_missing_exp :
    ¬ ∀ W : WaveParams 1, IsAdmissibleDefocusingWaveParams W →
      Real.exp (defocPsiParam W 0) =
        ((W.v 0 + W.k 0) / (W.v 0 - W.k 0)) * defocPhiParam W 0 := by
  intro h
  have h0 := h defocOneWitness defocOneWitness_admissible
  rw [exp_defocPsiParam defocOneWitness_admissible 0] at h0
  have hkv_ne : (defocOneWitness.v 0 + defocOneWitness.k 0) /
      (defocOneWitness.v 0 - defocOneWitness.k 0) ≠ 0 := by
    simp [defocOneWitness]; norm_num
  have hexp_eq := mul_left_cancel₀ hkv_ne h0
  have hphi : defocPhiParam defocOneWitness 0 = Real.log 3 := by
    rw [defocPhiParam_def]; simp only [defocOneWitness, Matrix.cons_val_zero]
    rw [show ((-1 + 1 / 2 + 2) * (-1 - 1 / 2)) / ((-1 - 1 / 2 + 2) * (-1 + 1 / 2)) =
        (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hphi, Real.exp_log (by norm_num)] at hexp_eq
  have hlog : Real.log 3 < Real.log (Real.exp 3) :=
    Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)])
  rw [Real.log_exp] at hlog; linarith

/-- `(3.13b)` (`preprintR.tex:480`) prints `v_1 - v_2 + k_1 - k_2` instead of
`v_2 - v_1 + k_1 - k_2` in the numerator of the rational term. -/
theorem erratum_3_13b_numerator_sign :
    ¬ ∀ W : WaveParams 2, IsAdmissibleWaveParams W → ∀ x t : ℂ,
      (matrixG W.toNPhaseParams x t).det =
        zetaEntry W.toNPhaseParams 1 x t +
          (1 / (W.k 1 : ℂ)) *
            (((W.v 0 - W.v 1 + W.k 0 - W.k 1 : ℝ) : ℂ) /
              ((W.v 1 - W.v 0 + W.k 0 + W.k 1 : ℝ) : ℂ)) := by
  intro h
  have h0 := h waveTwoWitness waveTwoWitness_admissible 0 0
  rw [twoPhaseMatrixG_det_eq (W := waveTwoWitness) (by simp [waveTwoWitness])
    (by simp [waveTwoWitness]; norm_num) 0 0] at h0
  simp only [waveTwoWitness, Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj] at h0
  norm_num at h0

/-! ### Section 4 errata -/

private def err4c (_ : Fin 2) (_ : ℝ) : ℂ := 1

private def err4x (j : Fin 2) (t : ℝ) : ℂ :=
  (if j = 0 then 0 else (Real.pi : ℂ)) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ)

private lemma err4c_deriv (j : Fin 2) (t : ℝ) : deriv (err4c j) t = 0 :=
  (hasDerivAt_const t (1 : ℂ)).deriv

private lemma err4x_zero (s : ℝ) :
    err4x 0 s = -Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (s : ℂ) := by
  simp [err4x]

private lemma err4x_one (s : ℝ) :
    err4x 1 s = (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (s : ℂ) := by
  simp [err4x]

private lemma err4x_hasDeriv (j : Fin 2) (t : ℝ) : HasDerivAt (err4x j) (-(4 / 15 : ℂ)) t := by
  have hc : HasDerivAt (fun _ : ℝ ↦ (if j = 0 then 0 else (Real.pi : ℂ)) -
      Complex.I * (Real.log 2 : ℂ)) 0 t := hasDerivAt_const t _
  have hl : HasDerivAt (fun s : ℝ ↦ (4 / 15 : ℂ) * (s : ℂ)) (4 / 15 : ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (4 / 15 : ℂ)
  change HasDerivAt (fun s : ℝ ↦ (if j = 0 then 0 else (Real.pi : ℂ)) -
      Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (s : ℂ)) (-(4 / 15 : ℂ)) t
  simpa using hc.fun_sub hl

private lemma err4x_im_neg (j : Fin 2) (t : ℝ) : (err4x j t).im < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [err4x, show (4 / 15 : ℂ) * (t : ℂ) = ((4 / 15 * t : ℝ) : ℂ) by push_cast; rfl]
  split_ifs <;> simp only [Complex.sub_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub] <;> linarith

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma err4x_dist (j l : Fin 2) (hjl : j ≠ l) (t : ℝ) :
    Complex.sin (((1 : ℝ) : ℂ) * (err4x j t - err4x l t) / 2) ≠ 0 := by
  rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases l with rfl | rfl
  · exact absurd rfl hjl
  · rw [err4x_zero, err4x_one, show ((1 : ℝ) : ℂ) *
        ((-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ)) -
          ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ))) / 2 =
        -((Real.pi : ℂ) / 2) by push_cast; ring, Complex.sin_neg, Complex.sin_pi_div_two]
    norm_num
  · rw [err4x_one, err4x_zero, show ((1 : ℝ) : ℂ) *
        (((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ)) -
          (-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ))) / 2 =
        (Real.pi : ℂ) / 2 by push_cast; ring, Complex.sin_pi_div_two]
    norm_num
  · exact absurd rfl hjl

private lemma cotKernel_one_neg_two_I_log2 :
    cotKernel 1 (-2 * Complex.I * (Real.log 2 : ℂ)) = (5 / 6 : ℂ) * Complex.I := by
  rw [cotKernel_def, show ((1 : ℝ) : ℂ) * (-2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
      -Complex.I * (Real.log 2 : ℂ) by push_cast; ring, mul_div_assoc,
    ← Complex.cot_eq_cos_div_sin, Complex.cot_eq_exp_ratio]
  have hexp : Complex.exp (2 * Complex.I * (-Complex.I * (Real.log 2 : ℂ))) = 4 := by
    rw [show 2 * Complex.I * (-Complex.I * (Real.log 2 : ℂ)) =
        -(2 * Complex.I ^ 2 * (Real.log 2 : ℂ)) by ring, Complex.I_sq,
      show -(2 * (-1 : ℂ) * (Real.log 2 : ℂ)) = ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; simp,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]; push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

private lemma cotKernel_one_pi_sub_two_I_log2 :
    cotKernel 1 ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) =
      (3 / 10 : ℂ) * Complex.I := by
  rw [cotKernel_def, show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
      (Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ) by push_cast; ring, mul_div_assoc,
    ← Complex.cot_eq_cos_div_sin, Complex.cot_eq_exp_ratio]
  have hexp :
      Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ))) = -4 := by
    rw [show 2 * Complex.I * ((Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ)) =
        ((Real.pi : ℂ) * Complex.I) - 2 * Complex.I ^ 2 * (Real.log 2 : ℂ) by ring, Complex.I_sq,
      show ((Real.pi : ℂ) * Complex.I) - 2 * (-1 : ℂ) * (Real.log 2 : ℂ) =
        ((Real.pi : ℂ) * Complex.I) + ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; simp,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]; push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

private lemma err4_poleAmpA_eq_I (t : ℝ) (j : Fin 2) :
    poleAmpA 1 (-2 / 15) (fun i ↦ err4c i t) (fun i ↦ err4x i t) j = Complex.I := by
  rw [poleAmpA_def, Fin.sum_univ_two]
  have h00 : err4x 0 t - star (err4x 0 t) = -2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [err4x_zero, Complex.star_def, map_sub, map_mul, map_neg, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have h11 : err4x 1 t - star (err4x 1 t) = -2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [err4x_one, Complex.star_def, map_sub, map_mul, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have h10 : err4x 1 t - star (err4x 0 t) = (Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [err4x_one, err4x_zero, Complex.star_def, map_sub, map_mul, map_neg, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have h01 : err4x 0 t - star (err4x 1 t) =
      -((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ)) := by
    simp only [err4x_zero, err4x_one, Complex.star_def, map_sub, map_mul, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have hneg_pi : cotKernel 1 (-((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ))) =
      (3 / 10 : ℂ) * Complex.I := by
    have heq : -(cotKernel 1 ((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ))) =
        cotKernel 1 ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) := by
      rw [cotKernel_def, cotKernel_def,
        show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
          (Real.pi : ℂ) / 2 + Complex.I * (Real.log 2 : ℂ) by push_cast; ring,
        show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
          (Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ) by push_cast; ring,
        Complex.sin_add, Complex.cos_add, Complex.sin_sub, Complex.cos_sub,
        Complex.sin_pi_div_two, Complex.cos_pi_div_two]
      ring
    rw [cotKernel_neg, heq, cotKernel_one_pi_sub_two_I_log2]
  rcases fin2_cases j with rfl | rfl <;> dsimp only [err4c] <;>
    simp only [star_one, mul_one]
  · rw [h00, h01, cotKernel_one_neg_two_I_log2, hneg_pi]; push_cast; ring
  · rw [h10, h11, cotKernel_one_neg_two_I_log2, cotKernel_one_pi_sub_two_I_log2]; push_cast; ring

private lemma err4_cot_pair_cancel (z : ℂ)
    (hz0 : Complex.sin (z / 2) ≠ 0) (hz1 : Complex.sin ((z - Real.pi) / 2) ≠ 0) :
    cotKernel 1 (z - Real.pi) * cotKernelDeriv 1 z +
      cotKernel 1 z * cotKernelDeriv 1 (z - Real.pi) = 0 := by
  have hsin_shift : Complex.sin ((z - Real.pi) / 2) = -Complex.cos (z / 2) := by
    rw [show (z - Real.pi) / 2 = z / 2 - Real.pi / 2 by ring, Complex.sin_sub_pi_div_two]
  have hcos_shift : Complex.cos ((z - Real.pi) / 2) = Complex.sin (z / 2) := by
    rw [show (z - Real.pi) / 2 = z / 2 - Real.pi / 2 by ring, Complex.cos_sub_pi_div_two]
  have hc : Complex.cos (z / 2) ≠ 0 := by simpa [hsin_shift] using hz1
  have h0_mul : cotKernel 1 (z - Real.pi) = -(1 / 4 : ℂ) / cotKernel 1 z := by
    rw [cotKernel_def, cotKernel_def, Complex.ofReal_one, one_mul, hsin_shift, hcos_shift]
    push_cast; field_simp [hz0, hc]; ring
  have hcz : cotKernel 1 z ≠ 0 := by
    rw [cotKernel_def, Complex.ofReal_one, one_mul]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc) hz0
  rw [cotKernelDeriv_eq_neg_sq (k := 1) (by simpa using hz0),
    cotKernelDeriv_eq_neg_sq (k := 1) (by simpa using hz1), h0_mul]
  push_cast; field_simp [hcz]; ring

private noncomputable def err4H : (ℝ → ℂ) → ℝ → ℂ := fun _ y ↦
  Complex.I * ∑ j : Fin 2, poleAmpA 1 (-2 / 15) (fun i ↦ err4c i 0) (fun i ↦ err4x i 0) j *
      cotKernelDeriv 1 ((y : ℂ) - err4x j 0) -
    Complex.I * ∑ j : Fin 2,
      star (poleAmpA 1 (-2 / 15) (fun i ↦ err4c i 0) (fun i ↦ err4x i 0) j) *
        cotKernelDeriv 1 ((y : ℂ) - star (err4x j 0))

private lemma err4_sol (x : ℝ) :
    fnnlsResidual err4H
      (fun y s ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j s) (fun j ↦ err4x j s) y)
      x 0 = 0 := by
  let z₀ : ℂ := (x : ℂ) - err4x 0 0; let z₁ : ℂ := (x : ℂ) - err4x 1 0
  have hsin_y (y : ℝ) (j : Fin 2) :
      Complex.sin (((1 : ℝ) : ℂ) * ((y : ℂ) - err4x j 0) / 2) ≠ 0 :=
    sin_half_mul_ne_zero_of_im_ne_zero (by norm_num)
      (by simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]; linarith [err4x_im_neg j 0])
  have hu_t : deriv (fun s ↦
      periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j s) (fun j ↦ err4x j s) x) 0 =
      Complex.I * ((4 / 15 : ℂ) * cotKernelDeriv 1 z₀ + (4 / 15 : ℂ) * cotKernelDeriv 1 z₁) := by
    have hd (j : Fin 2) : HasDerivAt (fun s : ℝ ↦ cotKernel 1 ((x : ℂ) - err4x j s))
        ((4 / 15 : ℂ) * cotKernelDeriv 1 ((x : ℂ) - err4x j 0)) 0 := by
      refine ((hasDerivAt_cotKernel (hsin_y x j)).scomp 0
        ((hasDerivAt_const 0 (x : ℂ)).fun_sub (err4x_hasDeriv j 0))).congr_deriv ?_
      simp [smul_eq_mul]
    rw [show (fun s ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j s)
        (fun j ↦ err4x j s) x) = fun s ↦ ((-2 / 15 : ℝ) : ℂ) +
        Complex.I * (cotKernel 1 ((x : ℂ) - err4x 0 s) + cotKernel 1 ((x : ℂ) - err4x 1 s)) from
      funext fun s ↦ by simp [periodicPoleAnsatz_def, Fin.sum_univ_two, err4c]]
    exact ((hasDerivAt_const 0 _).fun_add ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I)
      |>.congr_deriv (by ring)).deriv
  have hu_x (y : ℝ) : deriv (fun z : ℝ ↦
      periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j 0) (fun j ↦ err4x j 0) z) y =
      Complex.I * (cotKernelDeriv 1 ((y : ℂ) - err4x 0 0) +
        cotKernelDeriv 1 ((y : ℂ) - err4x 1 0)) := by
    have hd (j : Fin 2) : HasDerivAt (fun z : ℝ ↦ cotKernel 1 ((z : ℂ) - err4x j 0))
        (cotKernelDeriv 1 ((y : ℂ) - err4x j 0)) y := by
      simpa [Function.comp_def, smul_eq_mul] using (hasDerivAt_cotKernel (hsin_y y j)).scomp y
        ((hasDerivAt_id' y).ofReal_comp.sub_const (err4x j 0))
    rw [show (fun z : ℝ ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j 0)
        (fun j ↦ err4x j 0) z) = fun z : ℝ ↦ ((-2 / 15 : ℝ) : ℂ) +
        Complex.I * (cotKernel 1 ((z : ℂ) - err4x 0 0) + cotKernel 1 ((z : ℂ) - err4x 1 0)) from
      funext fun z ↦ by simp [periodicPoleAnsatz_def, Fin.sum_univ_two, err4c]]
    exact ((hasDerivAt_const y _).fun_add ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I)
      |>.congr_deriv (by ring)).deriv
  have hu_xx : deriv (fun y ↦ deriv (fun z ↦
      periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j 0) (fun j ↦ err4x j 0) z) y) x =
      Complex.I * ((2 * cotKernel 1 z₀ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₀) +
        (2 * cotKernel 1 z₁ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₁)) := by
    rw [funext hu_x]
    have hd (j : Fin 2) : HasDerivAt (fun y : ℝ ↦ cotKernelDeriv 1 ((y : ℂ) - err4x j 0))
        (2 * cotKernel 1 ((x : ℂ) - err4x j 0) ^ 3 +
          (1 / 2 : ℂ) * cotKernel 1 ((x : ℂ) - err4x j 0)) x := by
      simpa [Function.comp_def, smul_eq_mul, Complex.ofReal_one, one_pow] using
        (hasDerivAt_cotKernelDeriv (hsin_y x j)).scomp x
          ((hasDerivAt_id' x).ofReal_comp.sub_const (err4x j 0))
    exact ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I).deriv
  have hnorm : deriv (fun y : ℝ ↦ (Complex.normSq (periodicPoleAnsatz 1 (-2 / 15)
        (fun j ↦ err4c j 0) (fun j ↦ err4x j 0) y) : ℂ)) x -
      Complex.I * err4H (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz 1
        (-2 / 15) (fun j ↦ err4c j 0) (fun j ↦ err4x j 0) z) : ℂ)) y) x =
      2 * Complex.I * (cotKernelDeriv 1 z₀ + cotKernelDeriv 1 z₁) := by
    rw [(hasDerivAt_normSq_periodicPoleAnsatz (by norm_num) (fun j ↦ err4c j 0)
      (fun j ↦ err4x j 0) (fun j ↦ err4x_im_neg j 0) x).deriv]
    dsimp only [err4H]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, err4_poleAmpA_eq_I 0 0, err4_poleAmpA_eq_I 0 1,
      show star Complex.I = -Complex.I by simp]
    linear_combination -(Complex.I * (cotKernelDeriv 1 z₀ + cotKernelDeriv 1 z₁) +
      Complex.I * (cotKernelDeriv 1 ((x : ℂ) - star (err4x 0 0)) +
        cotKernelDeriv 1 ((x : ℂ) - star (err4x 1 0)))) * Complex.I_sq
  have hz1_eq : z₁ = z₀ - Real.pi := by dsimp only [z₀, z₁]; rw [err4x_zero, err4x_one]; ring
  have hpair := err4_cot_pair_cancel z₀ (by simpa using hsin_y x 0)
    (by simpa [← hz1_eq] using hsin_y x 1)
  rw [← hz1_eq] at hpair
  have h0 := cotKernelDeriv_eq_neg_sq (hsin_y x 0)
  have h1 := cotKernelDeriv_eq_neg_sq (hsin_y x 1)
  have hu0 : periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ err4c j 0) (fun j ↦ err4x j 0) x =
      (-2 / 15 : ℂ) + Complex.I * (cotKernel 1 z₀ + cotKernel 1 z₁) := by
    simp [periodicPoleAnsatz_def, Fin.sum_univ_two, err4c, z₀, z₁]
  rw [fnnlsResidual_apply, hu_t, hu_xx, hnorm, hu0]
  have hI2 : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  push_cast at h0 h1 ⊢
  linear_combination 2 * Complex.I * Complex.I ^ 2 *
    (cotKernel 1 z₀ * h0 + cotKernel 1 z₁ * h1 + hpair) -
    Complex.I * (2 * cotKernel 1 z₀ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₀ +
      2 * cotKernel 1 z₁ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₁) * hI2

private lemma err4_cotKernelDeriv_diff :
    cotKernelDeriv 1 (err4x 0 0 - err4x 1 0) = -(1 / 4 : ℂ) := by
  rw [cotKernelDeriv_def, err4x_zero, err4x_one]
  rw [show ((1 : ℝ) : ℂ) * ((-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ)) -
      ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ))) / 2 =
      -((Real.pi : ℂ) / 2) by push_cast; ring, Complex.sin_neg, Complex.sin_pi_div_two]
  push_cast; norm_num

/-- Literal `(4.3)` (`preprintR.tex:568`) prints `\Phi'(x_j - x_k)` (`cotKernelDeriv`)
instead of `\Phi(x_j - x_k)` (`cotKernel`). -/
theorem erratum_4_3_ode_kernel_typo :
    ¬ ∀ {N : ℕ} {k β : ℝ} (_hk : k ≠ 0) (H : (ℝ → ℂ) → ℝ → ℂ)
      {c x_pole : Fin N → ℝ → ℂ} {t : ℝ},
      (∀ j : Fin N, DifferentiableAt ℝ (c j) t) →
      (∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t) →
      (∀ j : Fin N, (x_pole j t).im < 0) →
      (∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0) →
      (∀ j : Fin N, c j t ≠ 0) →
      (∀ x : ℝ,
        H (fun y : ℝ ↦ deriv (fun z : ℝ ↦
          (Complex.normSq (periodicPoleAnsatz k β (fun j ↦ c j t) (fun j ↦ x_pole j t) z) : ℂ))
          y) x =
        Complex.I * ∑ j : Fin N, poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j *
            cotKernelDeriv k ((x : ℂ) - x_pole j t) -
        Complex.I * ∑ j : Fin N, star (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j) *
            cotKernelDeriv k ((x : ℂ) - star (x_pole j t))) →
      (∀ x : ℝ,
        fnnlsResidual H
          (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) →
      ∀ j : Fin N,
        deriv (x_pole j) t =
          2 * (β : ℂ) / c j t +
            (2 * Complex.I / c j t) *
              ∑ l ∈ Finset.univ.erase j, c l t * cotKernelDeriv k (x_pole j t - x_pole l t) := by
  intro h
  have h0 := h (N := 2) (k := 1) (β := -2 / 15) (by norm_num) err4H (c := err4c)
    (x_pole := err4x) (t := 0) (fun _ ↦ differentiableAt_const _)
    (fun j ↦ (err4x_hasDeriv j 0).differentiableAt) (fun j ↦ err4x_im_neg j 0)
    (fun j l hjl ↦ err4x_dist j l hjl 0) (fun _ ↦ by simp [err4c]) (fun _ ↦ rfl) err4_sol 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [(err4x_hasDeriv 0 0).deriv, he0, Finset.sum_singleton, err4_cotKernelDeriv_diff] at h0
  simp only [err4c, one_mul, div_one] at h0; push_cast at h0
  exact Complex.I_ne_zero (by linear_combination 2 * h0)

/-- Literal `(4.4)` (`preprintR.tex:569`) prints `c_k^*` (`star (c l t)`) instead of
`c_j - c_l`. -/
theorem erratum_4_4_residue_ode_typo :
    ¬ ∀ {N : ℕ} {k β : ℝ} (_hk : k ≠ 0) (H : (ℝ → ℂ) → ℝ → ℂ)
      {c x_pole : Fin N → ℝ → ℂ} {t : ℝ},
      (∀ j : Fin N, DifferentiableAt ℝ (c j) t) →
      (∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t) →
      (∀ j : Fin N, (x_pole j t).im < 0) →
      (∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0) →
      (∀ j : Fin N, c j t ≠ 0) →
      (∀ x : ℝ,
        H (fun y : ℝ ↦ deriv (fun z : ℝ ↦
          (Complex.normSq (periodicPoleAnsatz k β (fun j ↦ c j t) (fun j ↦ x_pole j t) z) : ℂ))
          y) x =
        Complex.I * ∑ j : Fin N, poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j *
            cotKernelDeriv k ((x : ℂ) - x_pole j t) -
        Complex.I * ∑ j : Fin N, star (poleAmpA k β (fun i ↦ c i t) (fun i ↦ x_pole i t) j) *
            cotKernelDeriv k ((x : ℂ) - star (x_pole j t))) →
      (∀ x : ℝ,
        fnnlsResidual H
          (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) →
      ∀ j : Fin N,
        deriv (c j) t = -2 * Complex.I * ∑ l ∈ Finset.univ.erase j,
          star (c l t) * cotKernelDeriv k (x_pole j t - x_pole l t) := by
  intro h
  have h0 := h (N := 2) (k := 1) (β := -2 / 15) (by norm_num) err4H (c := err4c)
    (x_pole := err4x) (t := 0) (fun _ ↦ differentiableAt_const _)
    (fun j ↦ (err4x_hasDeriv j 0).differentiableAt) (fun j ↦ err4x_im_neg j 0)
    (fun j l hjl ↦ err4x_dist j l hjl 0) (fun _ ↦ by simp [err4c]) (fun _ ↦ rfl) err4_sol 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [err4c_deriv 0 0, he0, Finset.sum_singleton, err4_cotKernelDeriv_diff] at h0
  simp only [err4c, star_one, one_mul] at h0
  exact Complex.I_ne_zero (by linear_combination -2 * h0)

/-- `(4.11)` (`preprintR.tex:624`) prints `\sum_{j=1}^N c_k^* / (x_j - x_k^*)`
instead of `\sum_{k=1}^N c_k^* / (x_j - x_k^*)`. -/
theorem erratum_4_11_sum_index :
    ¬ ∀ {N : ℕ} (c x_pole : Fin N → ℂ),
      (∀ j : Fin N, (x_pole j).im < 0) →
      (∀ j : Fin N, c j ≠ 0) →
      (∀ j : Fin N,
        1 + Complex.I * c j * ∑ l : Fin N, star (c l) / (x_pole j - star (x_pole l)) = 0) →
      ∀ j l : Fin N,
        1 + Complex.I * c j * ∑ m : Fin N, star (c l) / (x_pole m - star (x_pole l)) = 0 := by
  intro h
  let c : Fin 2 → ℂ := ![3, -2]
  let x_pole : Fin 2 → ℂ := ![-Complex.I * (9 / 26 : ℂ), -Complex.I * (2 / 13 : ℂ)]
  have h411 : ∀ j : Fin 2,
      1 + Complex.I * c j * ∑ l : Fin 2, star (c l) / (x_pole j - star (x_pole l)) = 0 := by
    intro j; fin_cases j <;> simp [Fin.sum_univ_two, c, x_pole, map_ofNat] <;>
      field_simp [Complex.I_ne_zero] <;> norm_num
  have hbad := h c x_pole (fun j ↦ by fin_cases j <;> simp [x_pole])
    (fun j ↦ by fin_cases j <;> simp [c]) h411 0 0
  simp [Fin.sum_univ_two, c, x_pole] at hbad; field_simp [Complex.I_ne_zero] at hbad
  norm_num at hbad

/-- `(4.16a)` (`preprintR.tex:649`) omits the numerator
`x - v_1 t - x_{10} + {\rm i}(1/a_1 + 2/v_1)` required for `(4.13)` and `(4.16b)`. -/
theorem erratum_4_16a_missing_numerator :
    ¬ ∀ (v₁ a₁ x₁₀ χ x t : ℝ),
      v₁ * (v₁ + 2) + 2 * a₁ = 0 → 0 < a₁ → a₁ < 1 / 2 →
      Complex.normSq (Complex.exp (Complex.I * (χ : ℂ)) /
        ((x - v₁ * t - x₁₀ : ℝ) + Complex.I / (a₁ : ℂ))) =
        1 - 2 * a₁ / (a₁ ^ 2 * (x - v₁ * t - x₁₀) ^ 2 + 1) := by
  intro h
  have h0 := h (-1 / 2) (3 / 8) 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, zero_add, map_div₀,
    Complex.normSq_one, Complex.normSq_I, Complex.normSq_ofReal] at h0
  norm_num at h0

private lemma oneSoliton_eq (x t : ℂ) :
    nSolitonSol oneSolitonExample x t = -Complex.I * (Real.sqrt 2 : ℂ) / (x + Complex.I) := by
  rw [nSolitonSol_def, solitonTauG_def, solitonTauF_def, Matrix.det_fin_one, Matrix.det_fin_one,
    solitonMatrixG_apply, solitonMatrixF_apply, solitonG0_def, solitonXi_apply]
  simp [oneSolitonExample]

private lemma normSq_oneSoliton (y t : ℝ) :
    (Complex.normSq (nSolitonSol oneSolitonExample (y : ℂ) (t : ℂ)) : ℂ) =
      ((2 / (y ^ 2 + 1) : ℝ) : ℂ) := by
  rw [oneSoliton_eq, map_div₀, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num),
    show Complex.normSq ((y : ℂ) + Complex.I) = y ^ 2 + 1 by rw [Complex.normSq_apply]; simp [sq]]

private lemma hasDerivAt_normSq_oneSoliton (y t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (Complex.normSq (nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) : ℂ))
      (((-4 * y / (y ^ 2 + 1) ^ 2 : ℝ) : ℂ)) y := by
  rw [show (fun z : ℝ ↦ (Complex.normSq (nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) : ℂ)) =
      fun z : ℝ ↦ ((2 / (z ^ 2 + 1) : ℝ) : ℂ) from funext fun z ↦ normSq_oneSoliton z t]
  have hden : y ^ 2 + 1 ≠ 0 := by positivity
  have hd_real : HasDerivAt (fun z : ℝ ↦ 2 / (z ^ 2 + 1)) (-4 * y / (y ^ 2 + 1) ^ 2) y := by
    refine ((hasDerivAt_const y (2 : ℝ)).fun_div
      (((hasDerivAt_id' y).fun_pow 2).add_const 1) hden).congr_deriv ?_
    field_simp [hden]; ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_real

private noncomputable def solKernel (x y : ℝ) : ℝ := (-4 * y / (y ^ 2 + 1) ^ 2) / (x - y)

private noncomputable def solPrim (x y : ℝ) : ℝ :=
  (2 * x / (x ^ 2 + 1) ^ 2) * Real.log ((y - x) ^ 2 / (y ^ 2 + 1)) +
    (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * Real.arctan y +
    (2 * (x + y)) / ((x ^ 2 + 1) * (y ^ 2 + 1))

private lemma hasDerivAt_solPrim {x y : ℝ} (hyx : y ≠ x) :
    HasDerivAt (solPrim x) (solKernel x y) y := by
  have hyx_sub : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hx1 : x ^ 2 + 1 ≠ 0 := by positivity
  have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log ((z - x) ^ 2 / (z ^ 2 + 1)))
      ((2 * (y - x) * (y ^ 2 + 1) - (y - x) ^ 2 * (2 * y)) / (y ^ 2 + 1) ^ 2 /
        ((y - x) ^ 2 / (y ^ 2 + 1))) y := by
    have hq := (((hasDerivAt_id' y).sub_const x).fun_pow 2).fun_div
      (((hasDerivAt_id' y).fun_pow 2).add_const 1) hy1
    simpa [mul_one, pow_one] using
      hq.log (div_pos (sq_pos_of_ne_zero hyx_sub) (by positivity : 0 < y ^ 2 + 1)).ne'
  have hnum : HasDerivAt (fun z : ℝ ↦ 2 * (x + z)) 2 y := by
    simpa using ((hasDerivAt_id' y).const_add x).const_mul 2
  have hden : HasDerivAt (fun z : ℝ ↦ (x ^ 2 + 1) * (z ^ 2 + 1)) ((x ^ 2 + 1) * (2 * y)) y := by
    simpa using (((hasDerivAt_id' y).fun_pow 2).add_const 1).const_mul (x ^ 2 + 1)
  refine (((hlog.const_mul (2 * x / (x ^ 2 + 1) ^ 2)).fun_add
    ((Real.hasDerivAt_arctan y).const_mul (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2))).fun_add
    (hnum.fun_div hden (mul_ne_zero hx1 hy1))).congr_deriv ?_
  dsimp only [solKernel]
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm; have h1y : 1 + y ^ 2 ≠ 0 := by positivity
  field_simp [hyx_sub, hxy, hx1, hy1, h1y]; ring

private lemma tendsto_solPrim_atTop (x : ℝ) :
    Tendsto (solPrim x) atTop (𝓝 ((2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * (Real.pi / 2))) := by
  have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlog_sub : Tendsto (fun y : ℝ ↦ (1 - 2 * x * y⁻¹ + x ^ 2 * (y⁻¹) ^ 2) / (1 + (y⁻¹) ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ ↦ (1 - 2 * x * y⁻¹ + x ^ 2 * (y⁻¹) ^ 2) / (1 + (y⁻¹) ^ 2))
        atTop (𝓝 ((1 - 2 * x * 0 + x ^ 2 * 0 ^ 2) / (1 + 0 ^ 2))) :=
      (((tendsto_const_nhds.sub (hinv.const_mul (2 * x))).add
        ((hinv.pow 2).const_mul (x ^ 2))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)) (by norm_num)).congr
        fun _ ↦ rfl
    simpa using ht
  have hlog_arg : Tendsto (fun y : ℝ ↦ (y - x) ^ 2 / (y ^ 2 + 1)) atTop (𝓝 1) := by
    refine hlog_sub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne'; field_simp [hy0]; ring
  have hlog : Tendsto (fun y : ℝ ↦ (2 * x / (x ^ 2 + 1) ^ 2) *
      Real.log ((y - x) ^ 2 / (y ^ 2 + 1))) atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlog_arg).const_mul _
  have harc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul
    (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2)
  have hrat_sub : Tendsto (fun y : ℝ ↦
      (2 * x * (y⁻¹) ^ 2 + 2 * y⁻¹) / ((x ^ 2 + 1) * (1 + (y⁻¹) ^ 2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦
          (2 * x * (y⁻¹) ^ 2 + 2 * y⁻¹) / ((x ^ 2 + 1) * (1 + (y⁻¹) ^ 2)))
        atTop (𝓝 ((2 * x * 0 ^ 2 + 2 * 0) / ((x ^ 2 + 1) * (1 + 0 ^ 2)))) :=
      ((((hinv.pow 2).const_mul (2 * x)).add (hinv.const_mul 2)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)).const_mul (x ^ 2 + 1))
        (by positivity)).congr fun _ ↦ rfl
    simpa using ht
  have hrat : Tendsto (fun y : ℝ ↦ (2 * (x + y)) / ((x ^ 2 + 1) * (y ^ 2 + 1))) atTop (𝓝 0) := by
    refine hrat_sub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne'; field_simp [hy0]
  change Tendsto (fun y : ℝ ↦ (2 * x / (x ^ 2 + 1) ^ 2) * Real.log ((y - x) ^ 2 / (y ^ 2 + 1)) +
    (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * Real.arctan y +
    (2 * (x + y)) / ((x ^ 2 + 1) * (y ^ 2 + 1))) atTop _
  simpa using (hlog.add harc).add hrat

private lemma tendsto_solPrim_atBot (x : ℝ) :
    Tendsto (solPrim x) atBot (𝓝 ((2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * (-(Real.pi / 2)))) := by
  have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have hlog_sub : Tendsto (fun y : ℝ ↦ (1 - 2 * x * y⁻¹ + x ^ 2 * (y⁻¹) ^ 2) / (1 + (y⁻¹) ^ 2))
      atBot (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ ↦ (1 - 2 * x * y⁻¹ + x ^ 2 * (y⁻¹) ^ 2) / (1 + (y⁻¹) ^ 2))
        atBot (𝓝 ((1 - 2 * x * 0 + x ^ 2 * 0 ^ 2) / (1 + 0 ^ 2))) :=
      (((tendsto_const_nhds.sub (hinv.const_mul (2 * x))).add
        ((hinv.pow 2).const_mul (x ^ 2))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)) (by norm_num)).congr
        fun _ ↦ rfl
    simpa using ht
  have hlog_arg : Tendsto (fun y : ℝ ↦ (y - x) ^ 2 / (y ^ 2 + 1)) atBot (𝓝 1) := by
    refine hlog_sub.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne; field_simp [hy0]; ring
  have hlog : Tendsto (fun y : ℝ ↦ (2 * x / (x ^ 2 + 1) ^ 2) *
      Real.log ((y - x) ^ 2 / (y ^ 2 + 1))) atBot (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlog_arg).const_mul _
  have harc := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul
    (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2)
  have hrat_sub : Tendsto (fun y : ℝ ↦
      (2 * x * (y⁻¹) ^ 2 + 2 * y⁻¹) / ((x ^ 2 + 1) * (1 + (y⁻¹) ^ 2))) atBot (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦
          (2 * x * (y⁻¹) ^ 2 + 2 * y⁻¹) / ((x ^ 2 + 1) * (1 + (y⁻¹) ^ 2)))
        atBot (𝓝 ((2 * x * 0 ^ 2 + 2 * 0) / ((x ^ 2 + 1) * (1 + 0 ^ 2)))) :=
      ((((hinv.pow 2).const_mul (2 * x)).add (hinv.const_mul 2)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)).const_mul (x ^ 2 + 1))
        (by positivity)).congr fun _ ↦ rfl
    simpa using ht
  have hrat : Tendsto (fun y : ℝ ↦ (2 * (x + y)) / ((x ^ 2 + 1) * (y ^ 2 + 1))) atBot (𝓝 0) := by
    refine hrat_sub.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne; field_simp [hy0]
  change Tendsto (fun y : ℝ ↦ (2 * x / (x ^ 2 + 1) ^ 2) * Real.log ((y - x) ^ 2 / (y ^ 2 + 1)) +
    (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * Real.arctan y +
    (2 * (x + y)) / ((x ^ 2 + 1) * (y ^ 2 + 1))) atBot _
  simpa using (hlog.add harc).add hrat

private lemma integrableOn_solKernel {x δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ {y : ℝ | δ ≤ |x - y|}) :
    IntegrableOn (solKernel x) A := by
  have hcont : ContinuousOn (solKernel x) A := by
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
      fun y hy ↦ abs_pos.mp (hδ.trans_le (hAsub hy))
    exact (continuousOn_const.mul continuousOn_id).div
      (((continuousOn_id.pow 2).add continuousOn_const).pow 2)
      fun y _ ↦ ne_of_gt (by positivity : 0 < (y ^ 2 + 1) ^ 2)
  refine (integrable_inv_one_add_sq.const_mul (2 / δ)).integrableOn.mono'
    (hcont.aestronglyMeasurable hA) ?_
  filter_upwards [ae_restrict_mem hA] with y hy
  have h1y : 0 < 1 + y ^ 2 := by positivity
  rw [Real.norm_eq_abs]; dsimp only [solKernel]
  rw [abs_div, abs_div, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg,
    abs_of_pos (by positivity : 0 < (y ^ 2 + 1) ^ 2)]
  have hle1 : 4 * |y| ≤ 2 * (y ^ 2 + 1) := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hle2 : 4 * |y| / (y ^ 2 + 1) ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc 4 * |y| ≤ 2 * (y ^ 2 + 1) := hle1
      _ = 2 * (1 + y ^ 2)⁻¹ * (y ^ 2 + 1) ^ 2 := by
        have hy1 : 1 + y ^ 2 ≠ 0 := h1y.ne'
        rw [show y ^ 2 + 1 = 1 + y ^ 2 by ring]; field_simp [hy1]
  exact (div_le_div_of_nonneg_left (by positivity) hδ (hAsub hy)).trans
    ((div_le_div_of_nonneg_right hle2 hδ.le).trans_eq (by ring))

private lemma hilbertTransform_normSq_deriv_oneSoliton (x t : ℝ) :
    hilbertTransform (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ (Complex.normSq (nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) : ℂ)) y)
      x = -((2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
  have hd_fn : (fun y : ℝ ↦ deriv (fun z : ℝ ↦
      (Complex.normSq (nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) : ℂ)) y) =
      fun y : ℝ ↦ ((-4 * y / (y ^ 2 + 1) ^ 2 : ℝ) : ℂ) :=
    funext fun y ↦ (hasDerivAt_normSq_oneSoliton y t).deriv
  rw [hilbertTransform_apply, hd_fn]
  have hset (δ : ℝ) : {s' : ℝ | δ ≤ |x - s'|} = Set.Iic (x - δ) ∪ Set.Ici (x + δ) := by
    ext s'; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have htrunc (δ : ℝ) (hδ : 0 < δ) :
      (∫ s' in {s' : ℝ | δ ≤ |x - s'|},
        ((-4 * s' / (s' ^ 2 + 1) ^ 2 : ℝ) : ℂ) / ((x - s' : ℝ) : ℂ)) =
      ((Real.pi * (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) -
        (solPrim x (x + δ) - solPrim x (x - δ)) : ℝ) : ℂ) := by
    have hIic_int : IntegrableOn (solKernel x) (Set.Iic (x - δ)) :=
      integrableOn_solKernel hδ measurableSet_Iic fun _ hy ↦ (hset δ) ▸ Or.inl hy
    have hIci_int : IntegrableOn (solKernel x) (Set.Ici (x + δ)) :=
      integrableOn_solKernel hδ measurableSet_Ici fun _ hy ↦ (hset δ) ▸ Or.inr hy
    have hdisj : Disjoint (Set.Iic (x - δ)) (Set.Ici (x + δ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
    have hrew : (fun s' : ℝ ↦ ((-4 * s' / (s' ^ 2 + 1) ^ 2 : ℝ) : ℂ) / ((x - s' : ℝ) : ℂ)) =
        fun s' : ℝ ↦ (solKernel x s' : ℂ) := funext fun s' ↦ by
      dsimp only [solKernel]; push_cast; rfl
    have hIic_c : IntegrableOn (fun s' ↦ (solKernel x s' : ℂ)) (Set.Iic (x - δ)) :=
      Complex.ofRealCLM.integrable_comp hIic_int
    have hIci_c : IntegrableOn (fun s' ↦ (solKernel x s' : ℂ)) (Set.Ici (x + δ)) :=
      Complex.ofRealCLM.integrable_comp hIci_int
    rw [hrew, hset δ, setIntegral_union hdisj measurableSet_Ici hIic_c hIci_c]
    have h1c : (∫ s' in Set.Iic (x - δ), (solKernel x s' : ℂ)) =
        ((∫ s' in Set.Iic (x - δ), solKernel x s' : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hIic_int
    have h2c : (∫ s' in Set.Ici (x + δ), (solKernel x s' : ℂ)) =
        ((∫ s' in Set.Ici (x + δ), solKernel x s' : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hIci_int
    have h1 := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun y (hy : y ≤ x - δ) ↦ hasDerivAt_solPrim (by linarith))
      hIic_int (tendsto_solPrim_atBot x)
    have h2 : ∫ y in Set.Ici (x + δ), solKernel x y =
        (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * (Real.pi / 2) - solPrim x (x + δ) := by
      rw [integral_Ici_eq_integral_Ioi]
      exact integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun y (hy : x + δ ≤ y) ↦ hasDerivAt_solPrim (by linarith))
        (hIci_int.mono_set Ioi_subset_Ici_self) (tendsto_solPrim_atTop x)
    rw [h1c, h2c, h1, h2]; push_cast; ring
  have hdiff_zero :
      Tendsto (fun δ : ℝ ↦ solPrim x (x + δ) - solPrim x (x - δ)) (𝓝[>] 0) (𝓝 0) := by
    have hlog_sub : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        Real.log (((x + δ) - x) ^ 2 / ((x + δ) ^ 2 + 1)) -
          Real.log (((x - δ) - x) ^ 2 / ((x - δ) ^ 2 + 1)) =
        Real.log ((x - δ) ^ 2 + 1) - Real.log ((x + δ) ^ 2 + 1) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hd2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
      rw [show x + δ - x = δ by ring, show x - δ - x = -δ by ring, neg_sq,
        Real.log_div hd2 (by positivity), Real.log_div hd2 (by positivity)]
      ring
    have hcont : ContinuousAt (fun δ : ℝ ↦
        (2 * x / (x ^ 2 + 1) ^ 2) * (Real.log ((x - δ) ^ 2 + 1) - Real.log ((x + δ) ^ 2 + 1)) +
        (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * (Real.arctan (x + δ) - Real.arctan (x - δ)) +
        ((2 * (x + (x + δ))) / ((x ^ 2 + 1) * ((x + δ) ^ 2 + 1)) -
          (2 * (x + (x - δ))) / ((x ^ 2 + 1) * ((x - δ) ^ 2 + 1)))) 0 := by
      refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.mul continuousAt_const ?_)
        (ContinuousAt.mul continuousAt_const ?_)) ?_
      · refine ContinuousAt.sub (Real.continuousAt_log (by positivity) |>.comp ?_)
          (Real.continuousAt_log (by positivity) |>.comp ?_) <;> fun_prop
      · refine ContinuousAt.sub (Real.continuous_arctan.continuousAt.comp (by fun_prop))
          (Real.continuous_arctan.continuousAt.comp (by fun_prop))
      · refine ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    have hlim : Tendsto (fun δ : ℝ ↦
        (2 * x / (x ^ 2 + 1) ^ 2) * (Real.log ((x - δ) ^ 2 + 1) - Real.log ((x + δ) ^ 2 + 1)) +
        (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) * (Real.arctan (x + δ) - Real.arctan (x - δ)) +
        ((2 * (x + (x + δ))) / ((x ^ 2 + 1) * ((x + δ) ^ 2 + 1)) -
          (2 * (x + (x - δ))) / ((x ^ 2 + 1) * ((x - δ) ^ 2 + 1)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hlog_sub] with δ hδ
    dsimp only [solPrim]; linear_combination (2 * x / (x ^ 2 + 1) ^ 2) * hδ.symm
  have hpv : Complex.hilbertTransformPV
      (fun y : ℝ ↦ ((-4 * y / (y ^ 2 + 1) ^ 2 : ℝ) : ℂ)) x =
      ((2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.hilbertTransformPV_def]
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Real.pi * (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2))).sub
        hdiff_zero)).const_mul (Real.pi : ℂ)⁻¹
    have hpi : (Real.pi : ℂ)⁻¹ *
        ((Real.pi * (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) - 0 : ℝ) : ℂ) =
        ((2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi0]; ring
    rw [hpi] at hc
    exact (hc.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ; dsimp; rw [htrunc δ hδ])).limUnder_eq
  rw [hpv]

/-- The 1-soliton solution `(4.15)` is a genuine global solution of the focusing nonlocal NLS
equation `(1.1a)` with the canonical Cauchy principal-value Hilbert transform. -/
theorem oneSoliton_isFnnlsSolution :
    IsFnnlsSolution hilbertTransform
      (fun x t : ℝ ↦ nSolitonSol oneSolitonExample (x : ℂ) (t : ℂ)) := by
  rw [IsFnnlsSolution_def]; intro x t; rw [fnnlsResidual_apply]
  have hu_t : deriv (fun s : ℝ ↦ nSolitonSol oneSolitonExample (x : ℂ) (s : ℂ)) t = 0 := by
    simp_rw [oneSoliton_eq]; simp
  have hden (y : ℝ) : (y : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im h0; simp at this
  have hu_x (y : ℝ) : deriv (fun z : ℝ ↦ nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) y =
      Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2 := by
    simp_rw [oneSoliton_eq]
    refine (((hasDerivAt_const y (-Complex.I * (Real.sqrt 2 : ℂ))).fun_div
      ((hasDerivAt_id' y).ofReal_comp.add_const Complex.I) (hden y)).congr_deriv ?_).deriv
    push_cast; ring
  have hu_xx : deriv (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ nSolitonSol oneSolitonExample (z : ℂ) (t : ℂ)) y) x =
      -2 * Complex.I * (Real.sqrt 2 : ℂ) / ((x : ℂ) + Complex.I) ^ 3 := by
    rw [funext hu_x]
    refine (((hasDerivAt_const x (Complex.I * (Real.sqrt 2 : ℂ))).fun_div
      (((hasDerivAt_id' x).ofReal_comp.add_const Complex.I).fun_pow 2)
      (pow_ne_zero 2 (hden x))).congr_deriv ?_).deriv
    push_cast; field_simp [hden x]; ring
  have hnorm_d : deriv (fun y : ℝ ↦
      (Complex.normSq (nSolitonSol oneSolitonExample (y : ℂ) (t : ℂ)) : ℂ)) x =
      ((-4 * x / (x ^ 2 + 1) ^ 2 : ℝ) : ℂ) := (hasDerivAt_normSq_oneSoliton x t).deriv
  rw [hu_t, hu_xx, hnorm_d, hilbertTransform_normSq_deriv_oneSoliton x t, oneSoliton_eq]
  have hden2 : ((x : ℂ) ^ 2 + 1) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by positivity : x ^ 2 + 1 ≠ 0)
  push_cast at hden2 ⊢; field_simp [hden x, hden2]; ring_nf; simp [Complex.I_sq]; ring

/-- `preprintR.tex:664` prints the Galilean map
`u(x, t) \mapsto e^{{\rm i} v x - {\rm i} v^2 t} u(x - 2 v t, t)`, which fails to preserve
solutions of `(1.1a)` for `v \ne 0` (the `+{\rm i} v^2 t` and `x + 2 v t` signs are needed
because `(1.1a)` has `-u_{xx}`). -/
theorem erratum_galilean_sign :
    ¬ ∀ (H : (ℝ → ℂ) → ℝ → ℂ) (u : ℝ → ℝ → ℂ) (v : ℝ),
      IsFnnlsSolution H u →
      IsFnnlsSolution H (fun x t ↦
        Complex.exp (Complex.I * (v : ℂ) * (x : ℂ) - Complex.I * (v : ℂ) ^ 2 * (t : ℂ)) *
          u (x - 2 * v * t) t) := by
  intro h
  have h00 := h hilbertTransform
    (fun x t : ℝ ↦ nSolitonSol oneSolitonExample (x : ℂ) (t : ℂ)) 1 oneSoliton_isFnnlsSolution
  rw [IsFnnlsSolution_def] at h00
  have h0 := h00 0 0; rw [fnnlsResidual_apply] at h0
  let u_t : ℝ → ℝ → ℂ := fun x t ↦
    Complex.exp (Complex.I * ((x : ℂ) - (t : ℂ))) *
      (-Complex.I * (Real.sqrt 2 : ℂ) / (((x - 2 * t : ℝ) : ℂ) + Complex.I))
  have hut_eq (x t : ℝ) : Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ) -
      Complex.I * ((1 : ℝ) : ℂ) ^ 2 * (t : ℂ)) *
      nSolitonSol oneSolitonExample ((x - 2 * (1 : ℝ) * t : ℝ) : ℂ) (t : ℂ) = u_t x t := by
    rw [oneSoliton_eq]; dsimp only [u_t]; congr 2 <;> [congr 1; skip] <;> (push_cast; ring)
  have hden (y : ℝ) : (y : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im h0; simp at this
  have h_ut : deriv (fun s : ℝ ↦ u_t 0 s) 0 = 3 * Complex.I * (Real.sqrt 2 : ℂ) := by
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((0 : ℂ) - (s : ℂ))))
        (-Complex.I) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_sub 0).const_mul Complex.I).cexp
    have hden_s : HasDerivAt (fun s : ℝ ↦ ((0 - 2 * s : ℝ) : ℂ) + Complex.I) (-2 : ℂ) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (0 - 2 * s : ℝ)) (-2 : ℝ) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 0
      simpa using hlin.ofReal_comp.add_const Complex.I
    have hq : HasDerivAt (fun s : ℝ ↦
        -Complex.I * (Real.sqrt 2 : ℂ) / (((0 - 2 * s : ℝ) : ℂ) + Complex.I))
        (2 * Complex.I * (Real.sqrt 2 : ℂ)) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (-Complex.I * (Real.sqrt 2 : ℂ))).fun_div hden_s
        (by simp [Complex.I_ne_zero])).congr_deriv ?_
      simp; ring
    have hm : HasDerivAt (u_t 0) (3 * Complex.I * (Real.sqrt 2 : ℂ)) 0 := by
      refine ((he.fun_mul hq).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
        ?_
      · simp [u_t]
      · simp; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
    exact hm.deriv
  have h_ux (y : ℝ) : deriv (fun z : ℝ ↦ u_t z 0) y =
      Complex.exp (Complex.I * (y : ℂ)) * ((Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) +
        Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2) := by
    have he : HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
      simpa [mul_comm] using ((hasDerivAt_id' y).ofReal_comp.const_mul Complex.I).cexp
    have hq : HasDerivAt (fun z : ℝ ↦ -Complex.I * (Real.sqrt 2 : ℂ) / ((z : ℂ) + Complex.I))
        (Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2) y := by
      refine ((hasDerivAt_const y (-Complex.I * (Real.sqrt 2 : ℂ))).fun_div
        ((hasDerivAt_id' y).ofReal_comp.add_const Complex.I) (hden y)).congr_deriv ?_
      push_cast; ring
    have hm : HasDerivAt (fun z : ℝ ↦ u_t z 0)
        (Complex.exp (Complex.I * (y : ℂ)) * ((Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) +
          Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2)) y := by
      refine ((he.fun_mul hq).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv
        ?_
      · simp [u_t]
      · field_simp [hden y]; ring_nf; simp [Complex.I_sq]; ring
    exact hm.deriv
  have h_uxx : deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u_t z 0) y) 0 = 5 * (Real.sqrt 2 : ℂ) := by
    rw [funext h_ux]
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ))) Complex.I 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul Complex.I).cexp
    have hq : HasDerivAt (fun y : ℝ ↦ (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) +
        Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2) (3 * (Real.sqrt 2 : ℂ)) 0 := by
      have h0I : ((0 : ℝ) : ℂ) + Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      have hd1 := (hasDerivAt_const (0 : ℝ) (Real.sqrt 2 : ℂ)).fun_div
        ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.add_const Complex.I) h0I
      have hd2 := (hasDerivAt_const (0 : ℝ) (Complex.I * (Real.sqrt 2 : ℂ))).fun_div
        (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.add_const Complex.I).fun_pow 2)
        (pow_ne_zero 2 h0I)
      refine (hd1.fun_add hd2).congr_deriv ?_
      simp; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
    have hm : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)) *
        ((Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) +
          Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I) ^ 2))
        (5 * (Real.sqrt 2 : ℂ)) 0 := by
      refine (he.fun_mul hq).congr_deriv ?_
      simp; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
    exact hm.deriv
  have hnorm_eq : (fun y : ℝ ↦ (Complex.normSq (u_t y 0) : ℂ)) =
      fun y : ℝ ↦ (Complex.normSq (nSolitonSol oneSolitonExample (y : ℂ) ((0 : ℝ) : ℂ)) : ℂ) := by
    ext y
    rw [normSq_oneSoliton, show u_t y 0 = Complex.exp (Complex.I * (y : ℂ)) *
        (-Complex.I * (Real.sqrt 2 : ℂ) / ((y : ℂ) + Complex.I)) by simp [u_t],
      map_mul, Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul, map_div₀, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num),
      show Complex.normSq ((y : ℂ) + Complex.I) = y ^ 2 + 1 by
        rw [Complex.normSq_apply]; simp [sq]]
  have hnorm_d : deriv (fun y : ℝ ↦ (Complex.normSq (u_t y 0) : ℂ)) 0 = 0 := by
    rw [hnorm_eq, (hasDerivAt_normSq_oneSoliton 0 0).deriv]; simp
  have hH_val : hilbertTransform (fun y : ℝ ↦ deriv (fun z : ℝ ↦
      (Complex.normSq (u_t z 0) : ℂ)) y) 0 = -2 := by
    simp_rw [hnorm_eq]; rw [hilbertTransform_normSq_deriv_oneSoliton 0 0]; norm_num
  have hu0 : u_t 0 0 = -(Real.sqrt 2 : ℂ) := by
    simp [u_t]; linear_combination (Real.sqrt 2 : ℂ) * Complex.I_sq
  simp_rw [hut_eq] at h0
  rw [h_ut, h_uxx, hnorm_d, hH_val, hu0] at h0
  ring_nf at h0; rw [Complex.I_sq] at h0
  exact mul_ne_zero (by norm_num : (-6 : ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
    (by linear_combination h0)

/-! ### Appendix A errata -/

/-- `(A.3)` (`preprintR.tex:839`) prints `+ 2 \sigma (1 + {\rm i} H)(|u|^2)_x \psi^-` instead of
`+ \sigma (1 + {\rm i} H)(|u|^2)_x \psi^-`. -/
theorem erratum_A3_two_sigma :
    ¬ ∀ {sig lam kap u ux uConj uxConj uxxConj utConj absSqx hAbsSqx
        φ φx φxx φt ψp ψpx ψpxx ψpt ψm ψmx ψmxx ψmt : ℂ},
      absSqx = uxConj * u + uConj * ux → linearEq13 lam u ψp φ φx = 0 →
      ψp - sig * ψm - uConj * φ = 0 → ψpx - sig * ψmx - (uxConj * φ + uConj * φx) = 0 →
      ψpxx - sig * ψmxx - (uxxConj * φ + 2 * uxConj * φx + uConj * φxx) = 0 →
      ψpt - sig * ψmt - (utConj * φ + uConj * φt) = 0 →
      linearEq15 lam kap ux ψp φ φx φxx φt = 0 →
      linearEq16Plus lam kap (absSqx - Complex.I * hAbsSqx) ψp ψpx ψpxx ψpt = 0 →
      linearEq16Minus lam kap (-absSqx - Complex.I * hAbsSqx) ψm ψmx ψmxx ψmt = 0 →
      Complex.I * (ψpxx - sig * ψmxx) + 2 * lam * (ψpx - sig * ψmx) -
        Complex.I * kap * (ψp - sig * ψm - uConj * φ) + (absSqx - Complex.I * hAbsSqx) * ψp +
        2 * sig * (absSqx + Complex.I * hAbsSqx) * ψm -
        uConj * (Complex.I * φxx + 2 * lam * φx + 2 * ux * ψp) - utConj * φ = 0 := by
  intro h
  have h0 := h (sig := 1) (lam := 0) (kap := 0) (u := 1) (ux := 0) (uConj := 1) (uxConj := 0)
    (uxxConj := 0) (utConj := -Complex.I) (absSqx := 0) (hAbsSqx := 1)
    (φ := 1) (φx := 2 * Complex.I) (φxx := 0) (φt := 0)
    (ψp := 2) (ψpx := 2 * Complex.I) (ψpxx := 0) (ψpt := -2 * Complex.I)
    (ψm := 1) (ψmx := 0) (ψmxx := 0) (ψmt := -Complex.I)
    (by ring) (by simp [linearEq13_apply]; linear_combination 2 * Complex.I_sq)
    (by ring) (by ring) (by ring) (by ring) (by simp [linearEq15_apply])
    (by simp [linearEq16Plus_apply]; ring_nf; simp [Complex.I_sq])
    (by simp [linearEq16Minus_apply])
  exact Complex.I_ne_zero (by linear_combination h0)

/-- `(A.4)` (`preprintR.tex:841`) prints `+\sigma (1 - {\rm i} H)(|u|^2)_x \psi^-` instead of
`+\sigma (1 + {\rm i} H)(|u|^2)_x \psi^-`. -/
theorem erratum_A4_hardy_sign :
    ¬ ∀ {sig lam kap u ux uConj uxConj uxxConj utConj absSqx hAbsSqx
        φ φx φxx φt ψp ψpx ψpxx ψpt ψm ψmx ψmxx ψmt : ℂ},
      absSqx = uxConj * u + uConj * ux → linearEq13 lam u ψp φ φx = 0 →
      ψp - sig * ψm - uConj * φ = 0 → ψpx - sig * ψmx - (uxConj * φ + uConj * φx) = 0 →
      ψpxx - sig * ψmxx - (uxxConj * φ + 2 * uxConj * φx + uConj * φxx) = 0 →
      ψpt - sig * ψmt - (utConj * φ + uConj * φt) = 0 →
      linearEq15 lam kap ux ψp φ φx φxx φt = 0 →
      linearEq16Plus lam kap (absSqx - Complex.I * hAbsSqx) ψp ψpx ψpxx ψpt = 0 →
      linearEq16Minus lam kap (-absSqx - Complex.I * hAbsSqx) ψm ψmx ψmxx ψmt = 0 →
      Complex.I * (uxxConj * φ + 2 * uxConj * φx + uConj * φxx) +
        2 * lam * (uxConj * φ + uConj * φx) + (absSqx - Complex.I * hAbsSqx) * ψp +
        sig * (absSqx - Complex.I * hAbsSqx) * ψm -
        uConj * (Complex.I * φxx + 2 * lam * φx + 2 * ux * ψp) - utConj * φ = 0 := by
  intro h
  have h0 := h (sig := 1) (lam := 0) (kap := 0) (u := 1) (ux := 0) (uConj := 1) (uxConj := 0)
    (uxxConj := 0) (utConj := -Complex.I) (absSqx := 0) (hAbsSqx := 1)
    (φ := 1) (φx := 2 * Complex.I) (φxx := 0) (φt := 0)
    (ψp := 2) (ψpx := 2 * Complex.I) (ψpxx := 0) (ψpt := -2 * Complex.I)
    (ψm := 1) (ψmx := 0) (ψmxx := 0) (ψmt := -Complex.I)
    (by ring) (by simp [linearEq13_apply]; linear_combination 2 * Complex.I_sq)
    (by ring) (by ring) (by ring) (by ring) (by simp [linearEq15_apply])
    (by simp [linearEq16Plus_apply]; ring_nf; simp [Complex.I_sq])
    (by simp [linearEq16Minus_apply])
  exact mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) Complex.I_ne_zero (by linear_combination h0)

/-- `(A.26)` (`preprintR.tex:900`) prints `u P_+(u^* u P_+(u^* u \phi))` with a spurious factor
`u` inside the innermost `P_+`. -/
theorem erratum_A26_toeplitz_square :
    ¬ ∀ (Pplus : (ℝ → ℂ) → ℝ → ℂ) (u φ : ℝ → ℂ) (x : ℝ),
      (∀ g y, Pplus (fun z ↦ u z * Pplus g z) y = u y * Pplus g y) →
      toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y))
        (toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ))) x =
      u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
        (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * (u z * φ z)) y)) x := by
  intro h
  have h0 := h id (fun _ ↦ 2) (fun _ ↦ 1) 0 (fun _ _ ↦ rfl)
  rw [toeplitzOp_mul_conj_sq_eq (fun _ _ ↦ rfl)] at h0
  norm_num at h0

/-- `(A.27)` (`preprintR.tex:902`) prints `P_+(u^* u \phi)` inside the cubic term and `P_+(u\phi)`
in `-2\lambda u P_+(u\phi)` instead of `P_+(u^*\phi)`. -/
theorem erratum_A27_second_deriv :
    ¬ ∀ (Pplus : (ℝ → ℂ) → ℝ → ℂ) (lam : ℂ) (u φ : ℝ → ℂ) (x : ℝ),
      (∀ f g y, Pplus (fun z ↦ f z + g z) y = Pplus f y + Pplus g y) →
      (∀ (c : ℂ) f y, Pplus (fun z ↦ c * f z) y = c * Pplus f y) →
      (∀ g y, deriv (Pplus g) y = Pplus (deriv g) y) →
      (∀ y, linLaxL Pplus u φ y = lam * φ y) →
      Differentiable ℝ u → Differentiable ℝ φ →
      Differentiable ℝ (Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y)) →
      Differentiable ℝ (fun y ↦ starRingEnd ℂ (u y)) →
      (∀ y, deriv (fun z ↦ starRingEnd ℂ (u z)) y = starRingEnd ℂ (deriv u y)) →
      deriv (deriv φ) x =
        Complex.I * deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x +
          Complex.I * u x * Pplus (fun y ↦ starRingEnd ℂ (deriv u y) * φ y) x -
          u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
            (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * (u z * φ z)) y)) x -
          2 * lam * u x * Pplus (fun y ↦ u y * φ y) x - lam ^ 2 * φ x := by
  intro h
  let u : ℝ → ℂ := fun _ ↦ 2 * Complex.I
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (5 * Complex.I * (y : ℂ))
  have hφ_deriv (y : ℝ) : HasDerivAt φ (5 * Complex.I * φ y) y := by
    simpa [φ, mul_comm] using ((hasDerivAt_id' y).ofReal_comp.const_mul (5 * Complex.I)).cexp
  have h0 := h id 1 u φ 0 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun y ↦ by
      rw [linLaxL_apply, (hφ_deriv y).deriv]
      simp only [id_eq, u, map_mul, map_ofNat, Complex.conj_I]
      linear_combination -φ y * Complex.I_sq)
    (differentiable_const _) (fun y ↦ (hφ_deriv y).differentiableAt)
    (by
      change Differentiable ℝ (fun y ↦ starRingEnd ℂ (u y) * φ y)
      rw [show (fun y ↦ starRingEnd ℂ (u y) * φ y) = fun y ↦ (-2 * Complex.I) * φ y from
        funext fun y ↦ by simp [u, map_ofNat]]
      exact (differentiable_const _).mul fun y ↦ (hφ_deriv y).differentiableAt)
    (by dsimp only [u]; exact differentiable_const _) (fun y ↦ by simp [u])
  have hφxx : deriv (deriv φ) 0 = -25 := by
    rw [show deriv φ = fun y ↦ 5 * Complex.I * φ y from funext fun y ↦ (hφ_deriv y).deriv]
    rw [((hφ_deriv 0).const_mul (5 * Complex.I)).deriv]
    simp [φ]; linear_combination 25 * Complex.I_sq
  rw [hφxx] at h0
  simp only [id_eq, deriv_const', zero_mul, mul_zero, zero_add, one_pow, mul_one,
    φ, Complex.ofReal_zero, Complex.exp_zero, u, map_mul, map_ofNat, Complex.conj_I, map_zero]
    at h0
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
      _ = Complex.I := by rw [Complex.I_sq]; norm_num
  ring_nf at h0; rw [Complex.I_sq, hI5] at h0
  exact absurd (congr_arg Complex.im h0) (by simp)

end

end

end Papers.arxiv_2302_05108
