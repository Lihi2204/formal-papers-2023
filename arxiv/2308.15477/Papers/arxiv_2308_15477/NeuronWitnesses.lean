module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Amakhin, Anton Chizhov, Guillaume
   Girier, Mathieu Desroches, Jan Sieber, Serafim Rodrigues, "Observing hidden neuronal states
   in experiments", arXiv:2308.15477 (v3), https://arxiv.org/abs/2308.15477. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15477.Models
public import Papers.arxiv_2308_15477.EquilibriumStability

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete Neuron Stability Witnesses for Morris–Lecar and Wang–Buzsáki Models

This module instantiates the voltage-clamp equilibrium, exact Jacobian Fréchet derivative
(`hasFDerivAt_vcVectorField_eqState`), `1`-norm contraction bound (`vcContractionBound < 1`),
and Gershgorin Hurwitz eigenvalue stability (`vcJacobian_eigenvalue_re_neg`) on all three
concrete neuronal models specified in Tables I and II of Amakhin et al. (`arXiv:2308.15477v3`):

1. **Morris–Lecar Type-I (`morrisLecarTypeI`, Table I)**: `g_{\mathrm{c}} = 40` nS at
   `V_{\mathrm{eq}} = 120` mV (`morrisLecarTypeI_jacobian_hurwitz_witness`).
2. **Morris–Lecar Type-II (`morrisLecarTypeII`, Table I)**: `g_{\mathrm{c}} = 150` nS at
   `V_{\mathrm{eq}} = 120` mV (`morrisLecarTypeII_jacobian_hurwitz_witness`).
3. **Wang–Buzsáki (`wangBuzsakiDefault`, Table II)**: `g_{\mathrm{c}} = 20` nS at
   `V_{\mathrm{eq}} = -80` mV (`wangBuzsaki_jacobian_hurwitz_witness`).

## Main declarations

- `Papers.arxiv_2308_15477.hasDerivAt_mlMinf`, `Papers.arxiv_2308_15477.hasDerivAt_mlWinf`,
  `Papers.arxiv_2308_15477.hasDerivAt_ml_relaxationRate`,
  `Papers.arxiv_2308_15477.hasFDerivAt_ml_channelCurrent`: exact derivatives of Morris–Lecar
  gating curves, relaxation rates, and channel currents.
- `Papers.arxiv_2308_15477.morrisLecarTypeI_jacobian_hurwitz_witness`: joint equilibrium,
  Jacobian Fréchet derivative, contraction bound `m_{\mathrm{c}} < 1`, and Hurwitz stability
  witness for `morrisLecarTypeI`.
- `Papers.arxiv_2308_15477.morrisLecarTypeII_jacobian_hurwitz_witness`: joint equilibrium,
  Jacobian Fréchet derivative, contraction bound `m_{\mathrm{c}} < 1`, and Hurwitz stability
  witness for `morrisLecarTypeII`.
- `Papers.arxiv_2308_15477.hasDerivAt_relExpQuot_of_ne_zero`,
  `Papers.arxiv_2308_15477.hasDerivAt_wbGateInf`,
  `Papers.arxiv_2308_15477.abs_wbGateInf_deriv_le`,
  `Papers.arxiv_2308_15477.hasFDerivAt_wb_channelCurrent`: exact derivatives and
  logarithmic-derivative bounds for Wang–Buzsáki rate and gating curves.
- `Papers.arxiv_2308_15477.wangBuzsaki_jacobian_hurwitz_witness`: joint equilibrium,
  Jacobian Fréchet derivative, contraction bound `m_{\mathrm{c}} < 1`, and Hurwitz stability
  witness for `wangBuzsakiDefault`.

## Source correspondence

- `ACGDSR_main_and_SI.tex`:
  - Table I (lines 285–297) & Eqs. `\eqref{eq:ML}`, `\eqref{eq:inact}` (lines 364–373):
    `hasDerivAt_mlMinf`, `hasDerivAt_mlWinf`, `hasDerivAt_ml_relaxationRate`,
    `hasFDerivAt_ml_channelCurrent`, `morrisLecarTypeI_jacobian_hurwitz_witness`,
    `morrisLecarTypeII_jacobian_hurwitz_witness`.
  - Table II (lines 329–338) & Eqs. `\eqref{eq:WB}`, `\eqref{eq:inactWB}` (lines 377–388):
    `hasDerivAt_relExpQuot_of_ne_zero`, `hasDerivAt_wbGateInf`, `abs_wbGateInf_deriv_le`,
    `hasFDerivAt_wb_channelCurrent`, `wangBuzsaki_jacobian_hurwitz_witness`.
  - SI Section S5 (lines 559–597): `vcContractionBound` and `vcJacobian_eigenvalue_re_neg`
    instantiated on all three models.
-/

public section

namespace Papers.arxiv_2308_15477

noncomputable section

/-! ### Morris–Lecar Derivatives and Table I Stability Witnesses -/

section MorrisLecarWitnesses

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hfn : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [hfn]
  refine hdiv.congr_deriv ?_
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  dsimp only
  field_simp [hch]

/-- Exact derivative of the instantaneous Morris–Lecar calcium activation `mlMinf p`. -/
theorem hasDerivAt_mlMinf (p : MorrisLecarNeuron) (V₀ : ℝ) :
    HasDerivAt (mlMinf p)
      ((1 / 2) * ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2))) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ (V - p.V_1) / p.V_2) (1 / p.V_2) V₀ := by
    simpa using ((hasDerivAt_id' V₀).sub_const p.V_1).div_const p.V_2
  have htanh : HasDerivAt (fun V : ℝ ↦ Real.tanh ((V - p.V_1) / p.V_2))
      ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2)) V₀ := by
    simpa [Function.comp_def] using (hasDerivAt_real_tanh ((V₀ - p.V_1) / p.V_2)).comp V₀ harg
  have hfn : mlMinf p = fun V : ℝ ↦ (1 / 2) * (1 + Real.tanh ((V - p.V_1) / p.V_2)) := by
    ext V; exact mlMinf_def p V
  rw [hfn]
  simpa using (htanh.const_add 1).const_mul (1 / 2 : ℝ)

/-- Exact derivative of the steady-state Morris–Lecar potassium activation `mlWinf p`. -/
theorem hasDerivAt_mlWinf (p : MorrisLecarNeuron) (V₀ : ℝ) :
    HasDerivAt (mlWinf p)
      ((1 / 2) * ((1 - Real.tanh ((V₀ - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4))) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ (V - p.V_3) / p.V_4) (1 / p.V_4) V₀ := by
    simpa using ((hasDerivAt_id' V₀).sub_const p.V_3).div_const p.V_4
  have htanh : HasDerivAt (fun V : ℝ ↦ Real.tanh ((V - p.V_3) / p.V_4))
      ((1 - Real.tanh ((V₀ - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4)) V₀ := by
    simpa [Function.comp_def] using (hasDerivAt_real_tanh ((V₀ - p.V_3) / p.V_4)).comp V₀ harg
  have hfn : mlWinf p = fun V : ℝ ↦ (1 / 2) * (1 + Real.tanh ((V - p.V_3) / p.V_4)) := by
    ext V; exact mlWinf_def p V
  rw [hfn]
  simpa using (htanh.const_add 1).const_mul (1 / 2 : ℝ)

/-- Exact derivative of the Morris–Lecar potassium relaxation rate
`V ↦ p.toConductanceMembrane.relaxationRate j V`. -/
theorem hasDerivAt_ml_relaxationRate (p : MorrisLecarNeuron) (j : Unit) (V₀ : ℝ) :
    HasDerivAt (fun V ↦ p.toConductanceMembrane.relaxationRate j V)
      (p.φ * (Real.sinh ((V₀ - p.V_3) / (2 * p.V_4)) * (1 / (2 * p.V_4)))) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ (V - p.V_3) / (2 * p.V_4)) (1 / (2 * p.V_4)) V₀ := by
    simpa using ((hasDerivAt_id' V₀).sub_const p.V_3).div_const (2 * p.V_4)
  have hcosh : HasDerivAt (fun V : ℝ ↦ Real.cosh ((V - p.V_3) / (2 * p.V_4)))
      (Real.sinh ((V₀ - p.V_3) / (2 * p.V_4)) * (1 / (2 * p.V_4))) V₀ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh ((V₀ - p.V_3) / (2 * p.V_4))).comp V₀ harg
  have hfn : (fun V ↦ p.toConductanceMembrane.relaxationRate j V) =
      fun V : ℝ ↦ p.φ * Real.cosh ((V - p.V_3) / (2 * p.V_4)) := by
    ext V
    rw [MorrisLecarNeuron.toConductanceMembrane_relaxationRate, mlTauW_def, div_inv_eq_mul]
  rw [hfn]
  exact hcosh.const_mul p.φ

/-- Exact Fréchet derivative of the Morris–Lecar total ionic current
`(w, V) ↦ p.toConductanceMembrane.channelCurrent j w V` at any `(w₀, V₀)`. -/
theorem hasFDerivAt_ml_channelCurrent (p : MorrisLecarNeuron) (j : Unit) (w₀ V₀ : ℝ) :
    let m_inf' := (1 / 2) * ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2))
    let I_x := p.g_K * (V₀ - p.V_K)
    let I_V := p.g_L + p.g_Ca * (m_inf' * (V₀ - p.V_Ca) + mlMinf p V₀) + p.g_K * w₀
    HasFDerivAt (fun q : ℝ × ℝ ↦ p.toConductanceMembrane.channelCurrent j q.1 q.2)
      (I_x • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V • ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) := by
  dsimp only
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (w₀, V₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_L * (q.2 - p.V_L))
      (p.g_L • ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) := by
    have hd : HasDerivAt (fun V : ℝ ↦ p.g_L * (V - p.V_L)) (p.g_L * 1) V₀ :=
      ((hasDerivAt_id' V₀).sub_const p.V_L).const_mul p.g_L
    simpa [Function.comp_def, smul_eq_mul] using hd.comp_hasFDerivAt (w₀, V₀) hsnd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_Ca * mlMinf p q.2 * (q.2 - p.V_Ca))
      ((p.g_Ca * (((1 / 2) * ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2))) *
        (V₀ - p.V_Ca) + mlMinf p V₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) := by
    have hm := hasDerivAt_mlMinf p V₀
    have hv : HasDerivAt (fun V : ℝ ↦ V - p.V_Ca) 1 V₀ := (hasDerivAt_id' V₀).sub_const p.V_Ca
    have hd : HasDerivAt (fun V : ℝ ↦ p.g_Ca * mlMinf p V * (V - p.V_Ca))
        ((p.g_Ca * ((1 / 2) * ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2)))) *
          (V₀ - p.V_Ca) + p.g_Ca * mlMinf p V₀ * 1) V₀ :=
      (hm.const_mul p.g_Ca).mul hv
    have hd' : HasDerivAt (fun V : ℝ ↦ p.g_Ca * mlMinf p V * (V - p.V_Ca))
        (p.g_Ca * (((1 / 2) * ((1 - Real.tanh ((V₀ - p.V_1) / p.V_2) ^ 2) * (1 / p.V_2))) *
          (V₀ - p.V_Ca) + mlMinf p V₀)) V₀ :=
      hd.congr_deriv (by ring)
    simpa [Function.comp_def, smul_eq_mul] using hd'.comp_hasFDerivAt (w₀, V₀) hsnd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_K * q.1 * (q.2 - p.V_K))
      ((p.g_K * (V₀ - p.V_K)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.g_K * w₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) := by
    have hK1 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_K * q.1)
        (p.g_K • ContinuousLinearMap.fst ℝ ℝ ℝ) (w₀, V₀) := hfst.const_mul p.g_K
    have hK2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - p.V_K)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (w₀, V₀) := hsnd.sub_const p.V_K
    refine (hK1.mul hK2).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [smul_eq_mul]
    ring
  have hfn : (fun q : ℝ × ℝ ↦ p.toConductanceMembrane.channelCurrent j q.1 q.2) =
      fun q : ℝ × ℝ ↦
        p.g_L * (q.2 - p.V_L) + p.g_Ca * mlMinf p q.2 * (q.2 - p.V_Ca) +
          p.g_K * q.1 * (q.2 - p.V_K) := by
    ext q
    exact MorrisLecarNeuron.toConductanceMembrane_channelCurrent p j q.1 q.2
  rw [hfn]
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp [smul_eq_mul]
  ring

private lemma mlMinf_mem_Icc (p : MorrisLecarNeuron) (V : ℝ) :
    0 ≤ mlMinf p V ∧ mlMinf p V ≤ 1 := by
  rw [mlMinf_def]
  have h1 := Real.neg_one_lt_tanh ((V - p.V_1) / p.V_2)
  have h2 := Real.tanh_lt_one ((V - p.V_1) / p.V_2)
  constructor <;> linarith

private lemma mlWinf_mem_Icc (p : MorrisLecarNeuron) (V : ℝ) :
    0 ≤ mlWinf p V ∧ mlWinf p V ≤ 1 := by
  rw [mlWinf_def]
  have h1 := Real.neg_one_lt_tanh ((V - p.V_3) / p.V_4)
  have h2 := Real.tanh_lt_one ((V - p.V_3) / p.V_4)
  constructor <;> linarith

private lemma one_sub_tanh_sq_nonneg (x : ℝ) : 0 ≤ 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma one_sub_tanh_sq_lt_of_cosh_gt {x B : ℝ} (hB : 0 < B) (hch : B < Real.cosh x) :
    1 - Real.tanh x ^ 2 < (B ^ 2)⁻¹ := by
  have hid : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hch_ne]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [hid]
  have hsq : B ^ 2 < Real.cosh x ^ 2 := by nlinarith
  exact inv_strictAnti₀ (by positivity) hsq

/-- **Morris–Lecar Type-I stability witness (Table I, `g_{\mathrm{c}} = 40` nS,
`V_{\mathrm{eq}} = 120` mV)**: instantiates `morrisLecarTypeI.toConductanceMembrane` at the exact
VC equilibrium `M.eqState 120` for `V_{\mathrm{h}} = 120 + I_{\mathrm{eq}}(120) / 40`, verifies
`isVCEquilibrium`, the exact Fréchet derivative `vcJacobian` via
`hasFDerivAt_vcVectorField_eqState`, the `1`-norm contraction bound `m_{\mathrm{c}} < 1`, and
Hurwitz eigenvalue stability `\mathrm{Re}(\mu) < 0` via `vcJacobian_eigenvalue_re_neg`. -/
theorem morrisLecarTypeI_jacobian_hurwitz_witness :
    let p := morrisLecarTypeI
    let M := p.toConductanceMembrane
    let V_eq : ℝ := 120
    let V_h : ℝ := V_eq + M.eqCurrent V_eq / p.g_c
    let w_inf' : Unit → ℝ := fun _ ↦
      (1 / 2) * ((1 - Real.tanh ((V_eq - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4))
    let I_x : Unit → ℝ := fun _ ↦ p.g_K * (V_eq - p.V_K)
    let I_V : Unit → ℝ := fun _ ↦
      p.g_L + p.g_Ca * mlMinf p V_eq + p.g_K * mlWinf p V_eq
    let r_eq : Unit → ℝ := fun j ↦ M.relaxationRate j V_eq
    p.g_c = 40 ∧ 0 < M.capacitance ∧ 0 < p.g_c ∧ (∀ j, 0 < r_eq j) ∧
      M.vcVectorField p.g_c V_h (M.eqState V_eq) = 0 ∧
      HasFDerivAt (M.vcVectorField p.g_c V_h)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (vcJacobian M.capacitance p.g_c I_x w_inf' I_V r_eq)))
        (M.eqState V_eq) ∧
      vcContractionBound p.g_c I_x w_inf' I_V < 1 ∧
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((vcJacobian M.capacitance p.g_c I_x w_inf' I_V r_eq).map
            (algebraMap ℝ ℂ))) μ →
          μ.re < 0 := by
  dsimp only
  let p := morrisLecarTypeI
  let M := p.toConductanceMembrane
  have hgc_val : p.g_c = 40 := by simp [p]
  have hgc_pos : (0 : ℝ) < p.g_c := by simp [p]
  have hC_pos : (0 : ℝ) < M.capacitance := M.capacitance_pos
  have hr_pos : ∀ j : Unit, 0 < M.relaxationRate j 120 := fun j ↦ M.relaxationRate_pos j 120
  have hfix : algFix M p.g_c (120 + M.eqCurrent 120 / p.g_c) 120 = 120 := by
    rw [algFix_def]
    ring
  have heq : M.vcVectorField p.g_c (120 + M.eqCurrent 120 / p.g_c) (M.eqState 120) = 0 :=
    (algFix_eq_self_iff_isVCEquilibrium M hgc_pos.ne' _ 120).mp hfix
  have hfderiv : HasFDerivAt (M.vcVectorField p.g_c (120 + M.eqCurrent 120 / p.g_c))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin'
          (vcJacobian M.capacitance p.g_c
            (fun _ : Unit ↦ p.g_K * (120 - p.V_K))
            (fun _ : Unit ↦
              (1 / 2) * ((1 - Real.tanh ((120 - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4)))
            (fun _ : Unit ↦ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120)
            (fun j : Unit ↦ M.relaxationRate j 120))))
      (M.eqState 120) := by
    refine hasFDerivAt_vcVectorField_eqState M p.g_c _ 120
      (fun _ ↦ by simpa [M] using hasDerivAt_mlWinf p 120)
      (fun j ↦ hasDerivAt_ml_relaxationRate p j 120)
      fun j ↦ ?_
    have hI := hasFDerivAt_ml_channelCurrent p j (mlWinf p 120) 120
    dsimp only at hI
    have hVCa : (120 : ℝ) - p.V_Ca = 0 := by simp [p]
    simpa [M, hVCa] using hI
  have hM_bounds := mlMinf_mem_Icc p 120
  have hW_bounds := mlWinf_mem_Icc p 120
  have hIV_nonneg : 0 ≤ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120 := by
    have : p.g_L = 2 ∧ p.g_Ca = 4 ∧ p.g_K = 12 := by simp [p]
    nlinarith [hM_bounds.1, hW_bounds.1]
  have hIV_le : p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120 ≤ 18 := by
    have : p.g_L = 2 ∧ p.g_Ca = 4 ∧ p.g_K = 12 := by simp [p]
    nlinarith [hM_bounds.2, hW_bounds.2]
  let y : ℝ := (120 - p.V_3) / p.V_4
  have hy_val : y = 180 / 29 := by
    dsimp only [y]
    simp only [morrisLecarTypeI_fields, p]
    norm_num
  have hcosh_gt : 7 / 2 < Real.cosh y := by
    have hexp1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hexp2 : 0 < Real.exp (-y) := Real.exp_pos (-y)
    rw [Real.cosh_eq]
    linarith [show (7 : ℝ) < y + 1 by rw [hy_val]; norm_num]
  have hsech_sq : 1 - Real.tanh y ^ 2 < 4 / 49 := by
    have h := one_sub_tanh_sq_lt_of_cosh_gt (by norm_num : (0 : ℝ) < 7 / 2) hcosh_gt
    linarith [show (((7 / 2 : ℝ) ^ 2)⁻¹) = 4 / 49 by norm_num]
  have hV4_val : p.V_4 = 87 / 5 := by simp [p]
  have hw_nonneg : 0 ≤ (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)) := by
    rw [hV4_val]
    exact mul_nonneg (by norm_num) (mul_nonneg (one_sub_tanh_sq_nonneg y) (by norm_num))
  have hw_lt : (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)) < 10 / 4263 := by
    rw [hV4_val]
    linarith
  have hm_lt : vcContractionBound p.g_c
      (fun _ : Unit ↦ p.g_K * (120 - p.V_K))
      (fun _ : Unit ↦ (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)))
      (fun _ : Unit ↦ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120) < 1 := by
    rw [vcContractionBound_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hIx_val : p.g_K * (120 - p.V_K) = 2448 := by
      simp only [morrisLecarTypeI_fields, p]
      norm_num
    rw [hIx_val, abs_of_nonneg (mul_nonneg (by norm_num) hw_nonneg),
      abs_of_nonneg hIV_nonneg, hgc_val]
    linarith
  exact ⟨hgc_val, hC_pos, hgc_pos, hr_pos, heq, hfderiv, hm_lt,
    fun μ hμ ↦ vcJacobian_eigenvalue_re_neg hC_pos hgc_pos hr_pos hm_lt hμ⟩

/-- **Morris–Lecar Type-II stability witness (Table I, `g_{\mathrm{c}} = 150` nS,
`V_{\mathrm{eq}} = 120` mV)**: instantiates `morrisLecarTypeII.toConductanceMembrane` at the exact
VC equilibrium `M.eqState 120` for `V_{\mathrm{h}} = 120 + I_{\mathrm{eq}}(120) / 150`, verifies
`isVCEquilibrium`, the exact Fréchet derivative `vcJacobian` via
`hasFDerivAt_vcVectorField_eqState`, the `1`-norm contraction bound `m_{\mathrm{c}} < 1`, and
Hurwitz eigenvalue stability `\mathrm{Re}(\mu) < 0` via `vcJacobian_eigenvalue_re_neg`. -/
theorem morrisLecarTypeII_jacobian_hurwitz_witness :
    let p := morrisLecarTypeII
    let M := p.toConductanceMembrane
    let V_eq : ℝ := 120
    let V_h : ℝ := V_eq + M.eqCurrent V_eq / p.g_c
    let w_inf' : Unit → ℝ := fun _ ↦
      (1 / 2) * ((1 - Real.tanh ((V_eq - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4))
    let I_x : Unit → ℝ := fun _ ↦ p.g_K * (V_eq - p.V_K)
    let I_V : Unit → ℝ := fun _ ↦
      p.g_L + p.g_Ca * mlMinf p V_eq + p.g_K * mlWinf p V_eq
    let r_eq : Unit → ℝ := fun j ↦ M.relaxationRate j V_eq
    p.g_c = 150 ∧ 0 < M.capacitance ∧ 0 < p.g_c ∧ (∀ j, 0 < r_eq j) ∧
      M.vcVectorField p.g_c V_h (M.eqState V_eq) = 0 ∧
      HasFDerivAt (M.vcVectorField p.g_c V_h)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (vcJacobian M.capacitance p.g_c I_x w_inf' I_V r_eq)))
        (M.eqState V_eq) ∧
      vcContractionBound p.g_c I_x w_inf' I_V < 1 ∧
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((vcJacobian M.capacitance p.g_c I_x w_inf' I_V r_eq).map
            (algebraMap ℝ ℂ))) μ →
          μ.re < 0 := by
  dsimp only
  let p := morrisLecarTypeII
  let M := p.toConductanceMembrane
  have hgc_val : p.g_c = 150 := by simp [p]
  have hgc_pos : (0 : ℝ) < p.g_c := by simp [p]
  have hC_pos : (0 : ℝ) < M.capacitance := M.capacitance_pos
  have hr_pos : ∀ j : Unit, 0 < M.relaxationRate j 120 := fun j ↦ M.relaxationRate_pos j 120
  have hfix : algFix M p.g_c (120 + M.eqCurrent 120 / p.g_c) 120 = 120 := by
    rw [algFix_def]
    ring
  have heq : M.vcVectorField p.g_c (120 + M.eqCurrent 120 / p.g_c) (M.eqState 120) = 0 :=
    (algFix_eq_self_iff_isVCEquilibrium M hgc_pos.ne' _ 120).mp hfix
  have hfderiv : HasFDerivAt (M.vcVectorField p.g_c (120 + M.eqCurrent 120 / p.g_c))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin'
          (vcJacobian M.capacitance p.g_c
            (fun _ : Unit ↦ p.g_K * (120 - p.V_K))
            (fun _ : Unit ↦
              (1 / 2) * ((1 - Real.tanh ((120 - p.V_3) / p.V_4) ^ 2) * (1 / p.V_4)))
            (fun _ : Unit ↦ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120)
            (fun j : Unit ↦ M.relaxationRate j 120))))
      (M.eqState 120) := by
    refine hasFDerivAt_vcVectorField_eqState M p.g_c _ 120
      (fun _ ↦ by simpa [M] using hasDerivAt_mlWinf p 120)
      (fun j ↦ hasDerivAt_ml_relaxationRate p j 120)
      fun j ↦ ?_
    have hI := hasFDerivAt_ml_channelCurrent p j (mlWinf p 120) 120
    dsimp only at hI
    have hVCa : (120 : ℝ) - p.V_Ca = 0 := by simp [p]
    simpa [M, hVCa] using hI
  have hM_bounds := mlMinf_mem_Icc p 120
  have hW_bounds := mlWinf_mem_Icc p 120
  have hIV_nonneg : 0 ≤ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120 := by
    have : p.g_L = 2 ∧ p.g_Ca = 22 / 5 ∧ p.g_K = 12 := by simp [p]
    nlinarith [hM_bounds.1, hW_bounds.1]
  have hIV_le : p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120 ≤ 92 / 5 := by
    have : p.g_L = 2 ∧ p.g_Ca = 22 / 5 ∧ p.g_K = 12 := by simp [p]
    nlinarith [hM_bounds.2, hW_bounds.2]
  let y : ℝ := (120 - p.V_3) / p.V_4
  have hy_val : y = 59 / 15 := by
    dsimp only [y]
    simp only [morrisLecarTypeII_fields, p]
    norm_num
  have hcosh_gt : 2 < Real.cosh y := by
    have hexp1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hexp2 : 0 < Real.exp (-y) := Real.exp_pos (-y)
    rw [Real.cosh_eq]
    linarith [show (4 : ℝ) < y + 1 by rw [hy_val]; norm_num]
  have hsech_sq : 1 - Real.tanh y ^ 2 < 1 / 4 := by
    have h := one_sub_tanh_sq_lt_of_cosh_gt zero_lt_two hcosh_gt
    linarith [show (((2 : ℝ) ^ 2)⁻¹) = 1 / 4 by norm_num]
  have hV4_val : p.V_4 = 30 := by simp [p]
  have hw_nonneg : 0 ≤ (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)) := by
    rw [hV4_val]
    exact mul_nonneg (by norm_num) (mul_nonneg (one_sub_tanh_sq_nonneg y) (by norm_num))
  have hw_lt : (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)) < 1 / 240 := by
    rw [hV4_val]
    linarith
  have hm_lt : vcContractionBound p.g_c
      (fun _ : Unit ↦ p.g_K * (120 - p.V_K))
      (fun _ : Unit ↦ (1 / 2) * ((1 - Real.tanh y ^ 2) * (1 / p.V_4)))
      (fun _ : Unit ↦ p.g_L + p.g_Ca * mlMinf p 120 + p.g_K * mlWinf p 120) < 1 := by
    rw [vcContractionBound_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hIx_val : p.g_K * (120 - p.V_K) = 2448 := by
      simp only [morrisLecarTypeII_fields, p]
      norm_num
    rw [hIx_val, abs_of_nonneg (mul_nonneg (by norm_num) hw_nonneg),
      abs_of_nonneg hIV_nonneg, hgc_val]
    linarith
  exact ⟨hgc_val, hC_pos, hgc_pos, hr_pos, heq, hfderiv, hm_lt,
    fun μ hμ ↦ vcJacobian_eigenvalue_re_neg hC_pos hgc_pos hr_pos hm_lt hμ⟩

end MorrisLecarWitnesses

/-! ### Wang–Buzsáki Derivatives and Table II Stability Witness -/

section WangBuzsakiWitness

/-- Exact derivative of `relExpQuot u = u / (1 - \exp(-u))` at any `u₀ \ne 0`. -/
theorem hasDerivAt_relExpQuot_of_ne_zero {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    HasDerivAt relExpQuot
      ((1 - Real.exp (-u₀) - u₀ * Real.exp (-u₀)) / (1 - Real.exp (-u₀)) ^ 2) u₀ := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u₀)) u₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u₀)).comp u₀ (hasDerivAt_neg u₀)
  have hden : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-u₀)) u₀ := by
    have hsub := (hasDerivAt_const u₀ (1 : ℝ)).sub hexp
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - fun u : ℝ ↦ Real.exp (-u)) =
        fun u : ℝ ↦ 1 - Real.exp (-u) := by ext u; rfl
    rw [hfn] at hsub
    simpa using hsub
  have hden_ne : 1 - Real.exp (-u₀) ≠ 0 := by
    intro h0
    have heq1 : Real.exp (-u₀) = 1 := by linarith
    exact hu₀ (neg_eq_zero.mp ((Real.exp_eq_one_iff (x := -u₀)).mp heq1))
  have hquot : HasDerivAt (fun u : ℝ ↦ u / (1 - Real.exp (-u)))
      ((1 * (1 - Real.exp (-u₀)) - u₀ * Real.exp (-u₀)) / (1 - Real.exp (-u₀)) ^ 2) u₀ :=
    (hasDerivAt_id' u₀).div hden hden_ne
  have hquot' : HasDerivAt (fun u : ℝ ↦ u / (1 - Real.exp (-u)))
      ((1 - Real.exp (-u₀) - u₀ * Real.exp (-u₀)) / (1 - Real.exp (-u₀)) ^ 2) u₀ :=
    hquot.congr_deriv (by ring)
  refine hquot'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hu₀] with u hu
  exact relExpQuot_of_ne_zero hu

/-- Exact derivative of the steady-state gating curve `wbGateInf α β V = α V / (α V + β V)`. -/
theorem hasDerivAt_wbGateInf {α β : ℝ → ℝ} {α' β' V₀ : ℝ}
    (hα : HasDerivAt α α' V₀) (hβ : HasDerivAt β β' V₀) (hne : α V₀ + β V₀ ≠ 0) :
    HasDerivAt (wbGateInf α β) ((α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2) V₀ := by
  have hquot : HasDerivAt (fun V : ℝ ↦ α V / (α V + β V))
      ((α' * (α V₀ + β V₀) - α V₀ * (α' + β')) / (α V₀ + β V₀) ^ 2) V₀ :=
    hα.div (hα.add hβ) hne
  have hfn : wbGateInf α β = fun V : ℝ ↦ α V / (α V + β V) := by
    ext V; exact wbGateInf_def α β V
  rw [hfn]
  exact hquot.congr_deriv (by ring)

/-- Logarithmic-derivative identity and upper bounds for `wbGateInf α β` when `α V₀ > 0` and
`β V₀ > 0`:
`|(α' β - α β') / (α + β)^2| = p_∞(1 - p_∞) |α'/α - β'/β| ≤ p_∞ (|α'/α| + |β'/β|)` and
`≤ (1/4)(|α'/α| + |β'/β|)`. -/
theorem abs_wbGateInf_deriv_le {α β : ℝ → ℝ} {α' β' V₀ : ℝ}
    (hα : 0 < α V₀) (hβ : 0 < β V₀) :
    let p := wbGateInf α β V₀
    |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| =
        p * (1 - p) * |α' / α V₀ - β' / β V₀| ∧
      |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| ≤
        p * (|α' / α V₀| + |β' / β V₀|) ∧
      |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| ≤
        (1 / 4) * (|α' / α V₀| + |β' / β V₀|) := by
  dsimp only
  have hsum_pos : 0 < α V₀ + β V₀ := add_pos hα hβ
  have hp_pos : 0 < wbGateInf α β V₀ := by
    rw [wbGateInf_def]
    exact div_pos hα hsum_pos
  have h1mp : 1 - wbGateInf α β V₀ = β V₀ / (α V₀ + β V₀) := by
    rw [wbGateInf_def]
    field_simp [hsum_pos.ne']
    ring
  have h1mp_pos : 0 < 1 - wbGateInf α β V₀ := by
    rw [h1mp]
    exact div_pos hβ hsum_pos
  have hid : (α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2 =
      wbGateInf α β V₀ * (1 - wbGateInf α β V₀) * (α' / α V₀ - β' / β V₀) := by
    rw [h1mp, wbGateInf_def]
    field_simp [hα.ne', hβ.ne', hsum_pos.ne']
  have habs_eq : |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| =
      wbGateInf α β V₀ * (1 - wbGateInf α β V₀) * |α' / α V₀ - β' / β V₀| := by
    rw [hid, abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_pos h1mp_pos]
  have htri : |α' / α V₀ - β' / β V₀| ≤ |α' / α V₀| + |β' / β V₀| := by
    simpa [sub_eq_add_neg] using abs_add_le (α' / α V₀) (-(β' / β V₀))
  have hbound_p : |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| ≤
      wbGateInf α β V₀ * (|α' / α V₀| + |β' / β V₀|) := by
    rw [habs_eq]
    have h1 : wbGateInf α β V₀ * (1 - wbGateInf α β V₀) ≤ wbGateInf α β V₀ := by nlinarith
    exact mul_le_mul h1 htri (abs_nonneg _) hp_pos.le
  have hbound_quarter : |(α' * β V₀ - α V₀ * β') / (α V₀ + β V₀) ^ 2| ≤
      (1 / 4) * (|α' / α V₀| + |β' / β V₀|) := by
    rw [habs_eq]
    have hq : wbGateInf α β V₀ * (1 - wbGateInf α β V₀) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (wbGateInf α β V₀ - 1 / 2)]
    exact mul_le_mul hq htri (abs_nonneg _) (by norm_num)
  exact ⟨habs_eq, hbound_p, hbound_quarter⟩

/-- Exact Fréchet derivative of the Wang–Buzsáki channel current
`(x, V) ↦ p.toConductanceMembrane.channelCurrent b x V` at `(x₀, V₀)` for both `b = true` (`h`)
and `b = false` (`n`). -/
theorem hasFDerivAt_wb_channelCurrent (p : WangBuzsakiNeuron) (b : Bool) (x₀ V₀ m_inf' : ℝ)
    (hm : HasDerivAt (wbGateInf wbAlphaM wbBetaM) m_inf' V₀) :
    let m₀ := wbGateInf wbAlphaM wbBetaM V₀
    let I_x : ℝ :=
      if b then p.g_Na * m₀ ^ 3 * (V₀ - p.V_Na) else p.g_K * (4 * x₀ ^ 3) * (V₀ - p.V_K)
    let I_V : ℝ :=
      if b then
        p.g_L + p.g_Na * (3 * m₀ ^ 2 * m_inf' * x₀ * (V₀ - p.V_Na) + m₀ ^ 3 * x₀)
      else
        p.g_K * x₀ ^ 4
    HasFDerivAt (fun q : ℝ × ℝ ↦ p.toConductanceMembrane.channelCurrent b q.1 q.2)
      (I_x • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) := by
  dsimp only
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, V₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) :=
    hasFDerivAt_snd
  cases b with
  | true =>
      simp only [↓reduceIte]
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_L * (q.2 - p.V_L))
          (p.g_L • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) := by
        have hd : HasDerivAt (fun V : ℝ ↦ p.g_L * (V - p.V_L)) (p.g_L * 1) V₀ :=
          ((hasDerivAt_id' V₀).sub_const p.V_L).const_mul p.g_L
        simpa [Function.comp_def, smul_eq_mul] using hd.comp_hasFDerivAt (x₀, V₀) hsnd
      have hm3 : HasDerivAt (fun V : ℝ ↦ p.g_Na * (wbGateInf wbAlphaM wbBetaM V) ^ 3)
          (p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM V₀) ^ 2 * m_inf')) V₀ := by
        simpa using (hm.pow 3).const_mul p.g_Na
      have hvNa : HasDerivAt (fun V : ℝ ↦ V - p.V_Na) 1 V₀ := (hasDerivAt_id' V₀).sub_const p.V_Na
      have hA : HasDerivAt
          (fun V : ℝ ↦ p.g_Na * (wbGateInf wbAlphaM wbBetaM V) ^ 3 * (V - p.V_Na))
          (p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM V₀) ^ 2 * m_inf' * (V₀ - p.V_Na) +
            (wbGateInf wbAlphaM wbBetaM V₀) ^ 3)) V₀ :=
        (hm3.mul hvNa).congr_deriv (by ring)
      have hAF : HasFDerivAt
          (fun q : ℝ × ℝ ↦ p.g_Na * (wbGateInf wbAlphaM wbBetaM q.2) ^ 3 * (q.2 - p.V_Na))
          ((p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM V₀) ^ 2 * m_inf' * (V₀ - p.V_Na) +
            (wbGateInf wbAlphaM wbBetaM V₀) ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) := by
        simpa [Function.comp_def, smul_eq_mul] using hA.comp_hasFDerivAt (x₀, V₀) hsnd
      have hprod : HasFDerivAt
          (fun q : ℝ × ℝ ↦
            p.g_Na * (wbGateInf wbAlphaM wbBetaM q.2) ^ 3 * (q.2 - p.V_Na) * q.1)
          ((p.g_Na * (wbGateInf wbAlphaM wbBetaM V₀) ^ 3 * (V₀ - p.V_Na)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM V₀) ^ 2 * m_inf' * x₀ * (V₀ - p.V_Na) +
              (wbGateInf wbAlphaM wbBetaM V₀) ^ 3 * x₀)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) := by
        refine (hAF.mul hfst).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
        simp [smul_eq_mul]
        ring
      have hfn : (fun q : ℝ × ℝ ↦ p.toConductanceMembrane.channelCurrent true q.1 q.2) =
          fun q : ℝ × ℝ ↦
            p.g_L * (q.2 - p.V_L) +
              p.g_Na * (wbGateInf wbAlphaM wbBetaM q.2) ^ 3 * (q.2 - p.V_Na) * q.1 := by
        ext q
        rw [WangBuzsakiNeuron.toConductanceMembrane_channelCurrent]
        simp only [↓reduceIte]
        ring
      rw [hfn]
      refine (h1.add hprod).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
      simp [smul_eq_mul]
      ring
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hx4 : HasDerivAt (fun x : ℝ ↦ p.g_K * x ^ 4) (p.g_K * (4 * x₀ ^ 3)) x₀ := by
        simpa using ((hasDerivAt_id' x₀).pow 4).const_mul p.g_K
      have hx4F : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g_K * q.1 ^ 4)
          ((p.g_K * (4 * x₀ ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, V₀) := by
        simpa [Function.comp_def, smul_eq_mul] using hx4.comp_hasFDerivAt (x₀, V₀) hfst
      have hvK : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - p.V_K)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, V₀) := hsnd.sub_const p.V_K
      have hfn : (fun q : ℝ × ℝ ↦ p.toConductanceMembrane.channelCurrent false q.1 q.2) =
          fun q : ℝ × ℝ ↦ p.g_K * q.1 ^ 4 * (q.2 - p.V_K) := by
        ext q
        rw [WangBuzsakiNeuron.toConductanceMembrane_channelCurrent]
        simp
      rw [hfn]
      refine (hx4F.mul hvK).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
      simp [smul_eq_mul]
      ring

private lemma hasDerivAt_wbAlphaM_of_ne {V₀ : ℝ} (hV : (1 / 10 : ℝ) * (V₀ + 35) ≠ 0) :
    let u := (1 / 10 : ℝ) * (V₀ + 35)
    HasDerivAt wbAlphaM
      ((1 / 10) * ((1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2)) V₀ := by
  dsimp only
  have harg : HasDerivAt (fun V : ℝ ↦ (1 / 10 : ℝ) * (V + 35)) (1 / 10) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 35).const_mul (1 / 10 : ℝ)
  have hfn : wbAlphaM = fun V : ℝ ↦ relExpQuot ((1 / 10 : ℝ) * (V + 35)) := by
    ext V; exact wbAlphaM_def V
  rw [hfn]
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_relExpQuot_of_ne_zero hV).comp V₀ harg

private lemma hasDerivAt_wbBetaM (V₀ : ℝ) :
    HasDerivAt wbBetaM (-(556 / 10000) * wbBetaM V₀) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ -(556 / 10000 : ℝ) * (V + 60)) (-(556 / 10000)) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 60).const_mul (-(556 / 10000 : ℝ))
  have hexp : HasDerivAt (fun V : ℝ ↦ Real.exp (-(556 / 10000 : ℝ) * (V + 60)))
      (Real.exp (-(556 / 10000 : ℝ) * (V₀ + 60)) * (-(556 / 10000))) V₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp V₀ harg
  have hfn : wbBetaM = fun V : ℝ ↦ 4 * Real.exp (-(556 / 10000 : ℝ) * (V + 60)) := by
    ext V; exact wbBetaM_def V
  rw [hfn]
  refine (hexp.const_mul 4).congr_deriv ?_
  dsimp only
  ring

private lemma hasDerivAt_wbAlphaH (V₀ : ℝ) :
    HasDerivAt wbAlphaH (-(1 / 20) * wbAlphaH V₀) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ -(1 / 20 : ℝ) * (V + 58)) (-(1 / 20)) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 58).const_mul (-(1 / 20 : ℝ))
  have hexp : HasDerivAt (fun V : ℝ ↦ Real.exp (-(1 / 20 : ℝ) * (V + 58)))
      (Real.exp (-(1 / 20 : ℝ) * (V₀ + 58)) * (-(1 / 20))) V₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp V₀ harg
  have hfn : wbAlphaH = fun V : ℝ ↦ (7 / 100 : ℝ) * Real.exp (-(1 / 20 : ℝ) * (V + 58)) := by
    ext V; exact wbAlphaH_def V
  rw [hfn]
  refine (hexp.const_mul (7 / 100 : ℝ)).congr_deriv ?_
  dsimp only
  ring

private lemma hasDerivAt_wbBetaH (V₀ : ℝ) :
    HasDerivAt wbBetaH
      ((1 / 10) * Real.exp (-(1 / 10) * (V₀ + 28)) /
        (1 + Real.exp (-(1 / 10) * (V₀ + 28))) ^ 2) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ -(1 / 10 : ℝ) * (V + 28)) (-(1 / 10)) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 28).const_mul (-(1 / 10 : ℝ))
  have hexp : HasDerivAt (fun V : ℝ ↦ Real.exp (-(1 / 10 : ℝ) * (V + 28)))
      (Real.exp (-(1 / 10 : ℝ) * (V₀ + 28)) * (-(1 / 10))) V₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp V₀ harg
  have hden : HasDerivAt (fun V : ℝ ↦ 1 + Real.exp (-(1 / 10 : ℝ) * (V + 28)))
      (Real.exp (-(1 / 10 : ℝ) * (V₀ + 28)) * (-(1 / 10))) V₀ := hexp.const_add 1
  have hden_ne : 1 + Real.exp (-(1 / 10 : ℝ) * (V₀ + 28)) ≠ 0 := by positivity
  have hfn : wbBetaH = fun V : ℝ ↦ (1 + Real.exp (-(1 / 10 : ℝ) * (V + 28)))⁻¹ := by
    ext V; exact wbBetaH_def V
  rw [hfn]
  refine (hden.inv hden_ne).congr_deriv ?_
  ring

private lemma hasDerivAt_wbAlphaN_of_ne {V₀ : ℝ} (hV : (1 / 10 : ℝ) * (V₀ + 34) ≠ 0) :
    let u := (1 / 10 : ℝ) * (V₀ + 34)
    HasDerivAt wbAlphaN
      ((1 / 100) * ((1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2)) V₀ := by
  dsimp only
  have harg : HasDerivAt (fun V : ℝ ↦ (1 / 10 : ℝ) * (V + 34)) (1 / 10) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 34).const_mul (1 / 10 : ℝ)
  have hfn : wbAlphaN = fun V : ℝ ↦ (1 / 10 : ℝ) * relExpQuot ((1 / 10 : ℝ) * (V + 34)) := by
    ext V; exact wbAlphaN_def V
  rw [hfn]
  have hcomp : HasDerivAt (fun V : ℝ ↦ relExpQuot ((1 / 10 : ℝ) * (V + 34)))
      (((1 - Real.exp (-((1 / 10) * (V₀ + 34))) -
        ((1 / 10) * (V₀ + 34)) * Real.exp (-((1 / 10) * (V₀ + 34)))) /
        (1 - Real.exp (-((1 / 10) * (V₀ + 34)))) ^ 2) * (1 / 10)) V₀ := by
    simpa [Function.comp_def] using (hasDerivAt_relExpQuot_of_ne_zero hV).comp V₀ harg
  refine (hcomp.const_mul (1 / 10 : ℝ)).congr_deriv ?_
  ring

private lemma hasDerivAt_wbBetaN (V₀ : ℝ) :
    HasDerivAt wbBetaN (-(1 / 80) * wbBetaN V₀) V₀ := by
  have harg : HasDerivAt (fun V : ℝ ↦ -(1 / 80 : ℝ) * (V + 44)) (-(1 / 80)) V₀ := by
    simpa using ((hasDerivAt_id' V₀).add_const 44).const_mul (-(1 / 80 : ℝ))
  have hexp : HasDerivAt (fun V : ℝ ↦ Real.exp (-(1 / 80 : ℝ) * (V + 44)))
      (Real.exp (-(1 / 80 : ℝ) * (V₀ + 44)) * (-(1 / 80))) V₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp V₀ harg
  have hfn : wbBetaN = fun V : ℝ ↦ (1 / 8 : ℝ) * Real.exp (-(1 / 80 : ℝ) * (V + 44)) := by
    ext V; exact wbBetaN_def V
  rw [hfn]
  refine (hexp.const_mul (1 / 8 : ℝ)).congr_deriv ?_
  dsimp only
  ring

private lemma relExpQuot_logDeriv_bound {t : ℝ} (ht : 1 ≤ t) :
    let u := -t
    let f' := (1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2
    |f' / relExpQuot u| ≤ 1 := by
  dsimp only
  have ht_pos : 0 < t := by linarith
  have hu_ne : -t ≠ 0 := neg_ne_zero.mpr ht_pos.ne'
  rw [relExpQuot_of_ne_zero hu_ne, neg_neg]
  have hexp_gt : t + 1 < Real.exp t := Real.add_one_lt_exp ht_pos.ne'
  have hden_pos : 0 < Real.exp t - 1 := by linarith
  have hnum_pos : 0 < 1 - Real.exp t + t * Real.exp t := by
    nlinarith [Real.exp_pos t]
  have hratio : ((1 - Real.exp t - -t * Real.exp t) / (1 - Real.exp t) ^ 2) /
      (-t / (1 - Real.exp t)) = (1 - Real.exp t + t * Real.exp t) / (t * (Real.exp t - 1)) := by
    have h1 : 1 - Real.exp t ≠ 0 := by linarith
    field_simp [h1, ht_pos.ne', hden_pos.ne']
    ring
  rw [hratio, abs_of_pos (div_pos hnum_pos (mul_pos ht_pos hden_pos)),
    div_le_one (mul_pos ht_pos hden_pos)]
  nlinarith

private lemma exp_nine_halves_gt_47 : (47 : ℝ) < Real.exp (9 / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 2 by norm_num) 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  linarith

private lemma wbGateInf_mem_Icc {α β : ℝ → ℝ} {V : ℝ} (hα : 0 < α V) (hβ : 0 < β V) :
    0 ≤ wbGateInf α β V ∧ wbGateInf α β V ≤ 1 := by
  rw [wbGateInf_def]
  have hsum : 0 < α V + β V := add_pos hα hβ
  refine ⟨div_nonneg hα.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩

private lemma wb_contraction_algebra
    {m h n m' h' n' : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 40)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hn0 : 0 ≤ n) (hn1 : n ≤ 2 / 25)
    (hm' : |m'| ≤ 1 / 200) (hh' : |h'| ≤ 3 / 80) (hn' : |n'| ≤ 1 / 100) :
    let I_x : Bool → ℝ := fun b ↦
      if b then 35 * m ^ 3 * (-80 - 55) else 9 * (4 * n ^ 3) * (-80 - -90)
    let x_inf' : Bool → ℝ := fun b ↦ if b then h' else n'
    let I_V : Bool → ℝ := fun b ↦
      if b then 1 / 10 + 35 * (3 * m ^ 2 * m' * h * (-80 - 55) + m ^ 3 * h) else 9 * n ^ 4
    vcContractionBound 20 I_x x_inf' I_V < 1 := by
  dsimp only
  rw [vcContractionBound_def]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have hm2 : m ^ 2 ≤ 1 / 1600 := by
    calc m ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := pow_le_pow_left₀ hm0 hm1 2
      _ = 1 / 1600 := by norm_num
  have hm3 : m ^ 3 ≤ 1 / 64000 := by
    calc m ^ 3 ≤ (1 / 40 : ℝ) ^ 3 := pow_le_pow_left₀ hm0 hm1 3
      _ = 1 / 64000 := by norm_num
  have hn3 : n ^ 3 ≤ 8 / 15625 := by
    calc n ^ 3 ≤ (2 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hn0 hn1 3
      _ = 8 / 15625 := by norm_num
  have hn4 : n ^ 4 ≤ 16 / 390625 := by
    calc n ^ 4 ≤ (2 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ hn0 hn1 4
      _ = 16 / 390625 := by norm_num
  have ht1 : |35 * m ^ 3 * (-80 - 55) * h'| ≤ 1 / 10 := by
    have heq : 35 * m ^ 3 * (-80 - 55) * h' = -(4725 * (m ^ 3 * h')) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4725), abs_mul,
      abs_of_nonneg (pow_nonneg hm0 3)]
    have hprod : m ^ 3 * |h'| ≤ (1 / 64000) * (3 / 80) :=
      mul_le_mul hm3 hh' (abs_nonneg _) (by norm_num)
    linarith
  have ht2 : |9 * (4 * n ^ 3) * (-80 - -90) * n'| ≤ 1 / 10 := by
    have heq : 9 * (4 * n ^ 3) * (-80 - -90) * n' = 360 * (n ^ 3 * n') := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 360), abs_mul,
      abs_of_nonneg (pow_nonneg hn0 3)]
    have hprod : n ^ 3 * |n'| ≤ (8 / 15625) * (1 / 100) :=
      mul_le_mul hn3 hn' (abs_nonneg _) (by norm_num)
    linarith
  have ht3 : |1 / 10 + 35 * (3 * m ^ 2 * m' * h * (-80 - 55) + m ^ 3 * h)| ≤ 1 / 2 := by
    have hsub1 : |3 * m ^ 2 * m' * h * (-80 - 55)| ≤ 405 / 320000 := by
      have heq2 : 3 * m ^ 2 * m' * h * (-80 - 55) = -(405 * ((m ^ 2 * h) * m')) := by ring
      rw [heq2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 405), abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg m) hh0)]
      have hm2h : m ^ 2 * h ≤ 1 / 1600 := by
        calc m ^ 2 * h ≤ (1 / 1600) * 1 := mul_le_mul hm2 hh1 hh0 (by norm_num)
          _ = 1 / 1600 := by norm_num
      have hprod : (m ^ 2 * h) * |m'| ≤ (1 / 1600) * (1 / 200) :=
        mul_le_mul hm2h hm' (abs_nonneg _) (by norm_num)
      linarith
    have hsub2 : |m ^ 3 * h| ≤ 1 / 64000 := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hm0 3) hh0)]
      calc m ^ 3 * h ≤ (1 / 64000) * 1 := mul_le_mul hm3 hh1 hh0 (by norm_num)
        _ = 1 / 64000 := by norm_num
    calc
      |(1 / 10 : ℝ) + 35 * (3 * m ^ 2 * m' * h * (-80 - 55) + m ^ 3 * h)|
          ≤ |(1 / 10 : ℝ)| + |35 * (3 * m ^ 2 * m' * h * (-80 - 55) + m ^ 3 * h)| :=
            abs_add_le _ _
      _ = 1 / 10 + 35 * |3 * m ^ 2 * m' * h * (-80 - 55) + m ^ 3 * h| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 35)]
      _ ≤ 1 / 10 + 35 * (|3 * m ^ 2 * m' * h * (-80 - 55)| + |m ^ 3 * h|) := by
            gcongr
            exact abs_add_le _ _
      _ ≤ 1 / 10 + 35 * (405 / 320000 + 1 / 64000) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have ht4 : |9 * n ^ 4| ≤ 1 / 10 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hn0 4))]
    linarith
  linarith

private lemma wb_deriv_bounds_at_neg80 :
    let V_eq : ℝ := -80
    let u_m : ℝ := (1 / 10) * (V_eq + 35)
    let u_n : ℝ := (1 / 10) * (V_eq + 34)
    let α_m' : ℝ :=
      (1 / 10) * ((1 - Real.exp (-u_m) - u_m * Real.exp (-u_m)) / (1 - Real.exp (-u_m)) ^ 2)
    let β_m' : ℝ := -(556 / 10000) * wbBetaM V_eq
    let m_inf' : ℝ :=
      (α_m' * wbBetaM V_eq - wbAlphaM V_eq * β_m') / (wbAlphaM V_eq + wbBetaM V_eq) ^ 2
    let α_h' : ℝ := -(1 / 20) * wbAlphaH V_eq
    let β_h' : ℝ :=
      (1 / 10) * Real.exp (-(1 / 10) * (V_eq + 28)) /
        (1 + Real.exp (-(1 / 10) * (V_eq + 28))) ^ 2
    let h_inf' : ℝ :=
      (α_h' * wbBetaH V_eq - wbAlphaH V_eq * β_h') / (wbAlphaH V_eq + wbBetaH V_eq) ^ 2
    let α_n' : ℝ :=
      (1 / 100) * ((1 - Real.exp (-u_n) - u_n * Real.exp (-u_n)) / (1 - Real.exp (-u_n)) ^ 2)
    let β_n' : ℝ := -(1 / 80) * wbBetaN V_eq
    let n_inf' : ℝ :=
      (α_n' * wbBetaN V_eq - wbAlphaN V_eq * β_n') / (wbAlphaN V_eq + wbBetaN V_eq) ^ 2
    0 ≤ wbGateInf wbAlphaM wbBetaM V_eq ∧ wbGateInf wbAlphaM wbBetaM V_eq ≤ 1 / 40 ∧
      0 ≤ wbGateInf wbAlphaH wbBetaH V_eq ∧ wbGateInf wbAlphaH wbBetaH V_eq ≤ 1 ∧
      0 ≤ wbGateInf wbAlphaN wbBetaN V_eq ∧ wbGateInf wbAlphaN wbBetaN V_eq ≤ 2 / 25 ∧
      |m_inf'| ≤ 1 / 200 ∧ |h_inf'| ≤ 3 / 80 ∧ |n_inf'| ≤ 1 / 100 := by
  dsimp only
  have hαM_pos : 0 < wbAlphaM (-80) := by rw [wbAlphaM_def]; exact relExpQuot_pos _
  have hβM_pos : 0 < wbBetaM (-80) := by rw [wbBetaM_def]; positivity
  have hαH_pos : 0 < wbAlphaH (-80) := by rw [wbAlphaH_def]; positivity
  have hβH_pos : 0 < wbBetaH (-80) := by rw [wbBetaH_def]; positivity
  have hαN_pos : 0 < wbAlphaN (-80) := by
    rw [wbAlphaN_def]; exact mul_pos (by norm_num) (relExpQuot_pos _)
  have hβN_pos : 0 < wbBetaN (-80) := by rw [wbBetaN_def]; positivity
  have hαM_lt : wbAlphaM (-80) < 1 / 10 := by
    rw [wbAlphaM_def, relExpQuot_of_ne_zero (by norm_num)]
    have heq1 : (1 / 10 : ℝ) * (-80 + 35) = -(9 / 2) := by norm_num
    rw [heq1, neg_neg]
    have hexp := exp_nine_halves_gt_47
    have hrew : (-(9 / 2 : ℝ)) / (1 - Real.exp (9 / 2)) = (9 / 2) / (Real.exp (9 / 2) - 1) := by
      field_simp [show (1 : ℝ) - Real.exp (9 / 2) ≠ 0 by linarith,
        show Real.exp (9 / 2) - 1 ≠ 0 by linarith]
      ring
    rw [hrew, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hβM_gt : 4 < wbBetaM (-80) := by
    rw [wbBetaM_def]
    have hexp : 1 < Real.exp (-(556 / 10000 : ℝ) * (-80 + 60)) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hm_bounds := wbGateInf_mem_Icc hαM_pos hβM_pos
  have hm_lt : wbGateInf wbAlphaM wbBetaM (-80) < 1 / 40 := by
    rw [wbGateInf_def, div_lt_div_iff₀ (add_pos hαM_pos hβM_pos) (by norm_num)]
    linarith
  have hαN_lt : wbAlphaN (-80) < 1 / 100 := by
    rw [wbAlphaN_def, relExpQuot_of_ne_zero (by norm_num)]
    have heq1 : (1 / 10 : ℝ) * (-80 + 34) = -(23 / 5) := by norm_num
    rw [heq1, neg_neg]
    have hexp_lt : Real.exp (9 / 2) < Real.exp (23 / 5) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hexp : (47 : ℝ) < Real.exp (23 / 5) := lt_trans exp_nine_halves_gt_47 hexp_lt
    have hrew : (1 / 10 : ℝ) * ((-(23 / 5)) / (1 - Real.exp (23 / 5))) =
        (23 / 50) / (Real.exp (23 / 5) - 1) := by
      field_simp [show (1 : ℝ) - Real.exp (23 / 5) ≠ 0 by linarith,
        show Real.exp (23 / 5) - 1 ≠ 0 by linarith]
      ring
    rw [hrew, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hβN_gt : 1 / 8 < wbBetaN (-80) := by
    rw [wbBetaN_def]
    have hexp : 1 < Real.exp (-(1 / 80 : ℝ) * (-80 + 44)) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hn_bounds := wbGateInf_mem_Icc hαN_pos hβN_pos
  have hn_lt : wbGateInf wbAlphaN wbBetaN (-80) < 2 / 25 := by
    rw [wbGateInf_def, div_lt_div_iff₀ (add_pos hαN_pos hβN_pos) (by norm_num)]
    linarith
  have hh_bounds := wbGateInf_mem_Icc hαH_pos hβH_pos
  have hm'_abs :
      |(((1 / 10) * ((1 - Real.exp (-((1 / 10) * (-80 + 35))) -
          ((1 / 10) * (-80 + 35)) * Real.exp (-((1 / 10) * (-80 + 35)))) /
          (1 - Real.exp (-((1 / 10) * (-80 + 35)))) ^ 2)) * wbBetaM (-80) -
        wbAlphaM (-80) * (-(556 / 10000) * wbBetaM (-80))) /
        (wbAlphaM (-80) + wbBetaM (-80)) ^ 2| ≤ 1 / 200 := by
    have hlog := (abs_wbGateInf_deriv_le
      (α' := (1 / 10) * ((1 - Real.exp (-((1 / 10) * (-80 + 35))) -
        ((1 / 10) * (-80 + 35)) * Real.exp (-((1 / 10) * (-80 + 35)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 35)))) ^ 2))
      (β' := -(556 / 10000) * wbBetaM (-80)) hαM_pos hβM_pos).2.1
    have hα_ratio : |((1 / 10) * ((1 - Real.exp (-((1 / 10) * (-80 + 35))) -
        ((1 / 10) * (-80 + 35)) * Real.exp (-((1 / 10) * (-80 + 35)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 35)))) ^ 2)) / wbAlphaM (-80)| ≤ 1 / 10 := by
      have hb := relExpQuot_logDeriv_bound (show (1 : ℝ) ≤ 9 / 2 by norm_num)
      dsimp only at hb
      have heq1 : (1 / 10 : ℝ) * (-80 + 35) = -(9 / 2) := by norm_num
      rw [heq1, wbAlphaM_def, heq1, mul_div_assoc, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      linarith
    have hβ_ratio : |(-(556 / 10000) * wbBetaM (-80)) / wbBetaM (-80)| ≤ 1 / 10 := by
      rw [mul_div_cancel_right₀ _ hβM_pos.ne']
      norm_num
    have hsum_r : |((1 / 10) * ((1 - Real.exp (-((1 / 10) * (-80 + 35))) -
        ((1 / 10) * (-80 + 35)) * Real.exp (-((1 / 10) * (-80 + 35)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 35)))) ^ 2)) / wbAlphaM (-80)| +
        |(-(556 / 10000) * wbBetaM (-80)) / wbBetaM (-80)| ≤ 1 / 5 := by linarith
    have hmul := mul_le_mul hm_lt.le hsum_r (by positivity) (by norm_num)
    linarith
  have hh'_abs :
      |((-(1 / 20) * wbAlphaH (-80)) * wbBetaH (-80) -
        wbAlphaH (-80) * ((1 / 10) * Real.exp (-(1 / 10) * (-80 + 28)) /
          (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2)) /
        (wbAlphaH (-80) + wbBetaH (-80)) ^ 2| ≤ 3 / 80 := by
    have hlog := (abs_wbGateInf_deriv_le (α' := -(1 / 20) * wbAlphaH (-80))
      (β' := (1 / 10) * Real.exp (-(1 / 10) * (-80 + 28)) /
        (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2) hαH_pos hβH_pos).2.2
    have hα_ratio : |(-(1 / 20) * wbAlphaH (-80)) / wbAlphaH (-80)| ≤ 1 / 20 := by
      rw [mul_div_cancel_right₀ _ hαH_pos.ne']
      norm_num
    have hβ_ratio : |((1 / 10) * Real.exp (-(1 / 10) * (-80 + 28)) /
        (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2) / wbBetaH (-80)| ≤ 1 / 10 := by
      have hsimp : ((1 / 10 : ℝ) * Real.exp (-(1 / 10) * (-80 + 28)) /
          (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2) / wbBetaH (-80) =
          (1 / 10) * (Real.exp (-(1 / 10) * (-80 + 28)) /
            (1 + Real.exp (-(1 / 10) * (-80 + 28)))) := by
        rw [wbBetaH_def]
        have hd : 1 + Real.exp (-(1 / 10 : ℝ) * (-80 + 28)) ≠ 0 := by positivity
        field_simp [hd]
      rw [hsimp, abs_of_pos (by positivity)]
      have he : 0 < Real.exp (-(1 / 10 : ℝ) * (-80 + 28)) := by positivity
      have hle1 : Real.exp (-(1 / 10 : ℝ) * (-80 + 28)) /
          (1 + Real.exp (-(1 / 10 : ℝ) * (-80 + 28))) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      linarith
    linarith
  have hn'_abs :
      |(((1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
          ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
          (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2)) * wbBetaN (-80) -
        wbAlphaN (-80) * (-(1 / 80) * wbBetaN (-80))) /
        (wbAlphaN (-80) + wbBetaN (-80)) ^ 2| ≤ 1 / 100 := by
    have hlog := (abs_wbGateInf_deriv_le
      (α' := (1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
        ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2))
      (β' := -(1 / 80) * wbBetaN (-80)) hαN_pos hβN_pos).2.1
    have hα_ratio : |((1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
        ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2)) / wbAlphaN (-80)| ≤ 1 / 10 := by
      have hb := relExpQuot_logDeriv_bound (show (1 : ℝ) ≤ 23 / 5 by norm_num)
      dsimp only at hb
      have heq1 : (1 / 10 : ℝ) * (-80 + 34) = -(23 / 5) := by norm_num
      rw [heq1, wbAlphaN_def, heq1]
      have hsimp :
          ((1 / 100 : ℝ) * ((1 - Real.exp (- -(23 / 5)) - -(23 / 5) * Real.exp (- -(23 / 5))) /
            (1 - Real.exp (- -(23 / 5))) ^ 2)) / ((1 / 10) * relExpQuot (-(23 / 5))) =
          (1 / 10) * (((1 - Real.exp (- -(23 / 5)) - -(23 / 5) * Real.exp (- -(23 / 5))) /
            (1 - Real.exp (- -(23 / 5))) ^ 2) / relExpQuot (-(23 / 5))) := by ring
      rw [hsimp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      linarith
    have hβ_ratio : |(-(1 / 80) * wbBetaN (-80)) / wbBetaN (-80)| ≤ 1 / 80 := by
      rw [mul_div_cancel_right₀ _ hβN_pos.ne']
      norm_num
    have hsum_r : |((1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
        ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2)) / wbAlphaN (-80)| +
        |(-(1 / 80) * wbBetaN (-80)) / wbBetaN (-80)| ≤ 9 / 80 := by linarith
    have hmul := mul_le_mul hn_lt.le hsum_r (by positivity) (by norm_num)
    linarith
  exact ⟨hm_bounds.1, hm_lt.le, hh_bounds.1, hh_bounds.2, hn_bounds.1, hn_lt.le,
    hm'_abs, hh'_abs, hn'_abs⟩

/-- **Wang–Buzsáki stability witness (Table II, `g_{\mathrm{c}} = 20` nS,
`V_{\mathrm{eq}} = -80` mV)**: instantiates `wangBuzsakiDefault.toConductanceMembrane`
(`ι = Bool`, with `true` indexing sodium inactivation `h` and `false` indexing potassium activation
`n`) at the exact VC equilibrium `M.eqState (-80)` for
`V_{\mathrm{h}} = -80 + I_{\mathrm{eq}}(-80) / 20`, verifies `isVCEquilibrium`, the exact Fréchet
derivative `vcJacobian` via `hasFDerivAt_vcVectorField_eqState`, the `1`-norm contraction bound
`m_{\mathrm{c}} < 1`, and Hurwitz eigenvalue stability `\mathrm{Re}(\mu) < 0` via
`vcJacobian_eigenvalue_re_neg`. -/
theorem wangBuzsaki_jacobian_hurwitz_witness :
    let p := wangBuzsakiDefault
    let M := p.toConductanceMembrane
    let V_eq : ℝ := -80
    let V_h : ℝ := V_eq + M.eqCurrent V_eq / p.g_c
    let u_m : ℝ := (1 / 10) * (V_eq + 35)
    let u_n : ℝ := (1 / 10) * (V_eq + 34)
    let α_m' : ℝ :=
      (1 / 10) * ((1 - Real.exp (-u_m) - u_m * Real.exp (-u_m)) / (1 - Real.exp (-u_m)) ^ 2)
    let β_m' : ℝ := -(556 / 10000) * wbBetaM V_eq
    let m_inf' : ℝ :=
      (α_m' * wbBetaM V_eq - wbAlphaM V_eq * β_m') / (wbAlphaM V_eq + wbBetaM V_eq) ^ 2
    let α_h' : ℝ := -(1 / 20) * wbAlphaH V_eq
    let β_h' : ℝ :=
      (1 / 10) * Real.exp (-(1 / 10) * (V_eq + 28)) /
        (1 + Real.exp (-(1 / 10) * (V_eq + 28))) ^ 2
    let α_n' : ℝ :=
      (1 / 100) * ((1 - Real.exp (-u_n) - u_n * Real.exp (-u_n)) / (1 - Real.exp (-u_n)) ^ 2)
    let β_n' : ℝ := -(1 / 80) * wbBetaN V_eq
    let x_inf' : Bool → ℝ := fun b ↦
      if b then
        (α_h' * wbBetaH V_eq - wbAlphaH V_eq * β_h') / (wbAlphaH V_eq + wbBetaH V_eq) ^ 2
      else
        (α_n' * wbBetaN V_eq - wbAlphaN V_eq * β_n') / (wbAlphaN V_eq + wbBetaN V_eq) ^ 2
    let I_x : Bool → ℝ := fun b ↦
      if b then
        p.g_Na * (wbGateInf wbAlphaM wbBetaM V_eq) ^ 3 * (V_eq - p.V_Na)
      else
        p.g_K * (4 * (wbGateInf wbAlphaN wbBetaN V_eq) ^ 3) * (V_eq - p.V_K)
    let I_V : Bool → ℝ := fun b ↦
      if b then
        p.g_L +
          p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM V_eq) ^ 2 * m_inf' *
            wbGateInf wbAlphaH wbBetaH V_eq * (V_eq - p.V_Na) +
            (wbGateInf wbAlphaM wbBetaM V_eq) ^ 3 * wbGateInf wbAlphaH wbBetaH V_eq)
      else
        p.g_K * (wbGateInf wbAlphaN wbBetaN V_eq) ^ 4
    let r_eq : Bool → ℝ := fun b ↦ M.relaxationRate b V_eq
    p.g_c = 20 ∧ 0 < M.capacitance ∧ 0 < p.g_c ∧ (∀ b, 0 < r_eq b) ∧
      M.vcVectorField p.g_c V_h (M.eqState V_eq) = 0 ∧
      HasFDerivAt (M.vcVectorField p.g_c V_h)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (vcJacobian M.capacitance p.g_c I_x x_inf' I_V r_eq)))
        (M.eqState V_eq) ∧
      vcContractionBound p.g_c I_x x_inf' I_V < 1 ∧
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((vcJacobian M.capacitance p.g_c I_x x_inf' I_V r_eq).map
            (algebraMap ℝ ℂ))) μ →
          μ.re < 0 := by
  dsimp only
  let p := wangBuzsakiDefault
  let M := p.toConductanceMembrane
  have hgc_val : p.g_c = 20 := by simp [p]
  have hgc_pos : (0 : ℝ) < p.g_c := by simp [p]
  have hC_pos : (0 : ℝ) < M.capacitance := M.capacitance_pos
  have hr_pos : ∀ b : Bool, 0 < M.relaxationRate b (-80) := fun b ↦ M.relaxationRate_pos b (-80)
  have hαM_pos : 0 < wbAlphaM (-80) := by rw [wbAlphaM_def]; exact relExpQuot_pos _
  have hβM_pos : 0 < wbBetaM (-80) := by rw [wbBetaM_def]; positivity
  have hαH_pos : 0 < wbAlphaH (-80) := by rw [wbAlphaH_def]; positivity
  have hβH_pos : 0 < wbBetaH (-80) := by rw [wbBetaH_def]; positivity
  have hαN_pos : 0 < wbAlphaN (-80) := by
    rw [wbAlphaN_def]; exact mul_pos (by norm_num) (relExpQuot_pos _)
  have hβN_pos : 0 < wbBetaN (-80) := by rw [wbBetaN_def]; positivity
  let m_inf' : ℝ :=
    (((1 / 10) * ((1 - Real.exp (-((1 / 10) * (-80 + 35))) -
        ((1 / 10) * (-80 + 35)) * Real.exp (-((1 / 10) * (-80 + 35)))) /
        (1 - Real.exp (-((1 / 10) * (-80 + 35)))) ^ 2)) * wbBetaM (-80) -
      wbAlphaM (-80) * (-(556 / 10000) * wbBetaM (-80))) /
      (wbAlphaM (-80) + wbBetaM (-80)) ^ 2
  let x_inf' : Bool → ℝ := fun b ↦
    if b then
      ((-(1 / 20) * wbAlphaH (-80)) * wbBetaH (-80) -
        wbAlphaH (-80) * ((1 / 10) * Real.exp (-(1 / 10) * (-80 + 28)) /
          (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2)) /
        (wbAlphaH (-80) + wbBetaH (-80)) ^ 2
    else
      (((1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
          ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
          (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2)) * wbBetaN (-80) -
        wbAlphaN (-80) * (-(1 / 80) * wbBetaN (-80))) /
        (wbAlphaN (-80) + wbBetaN (-80)) ^ 2
  let I_x : Bool → ℝ := fun b ↦
    if b then
      p.g_Na * (wbGateInf wbAlphaM wbBetaM (-80)) ^ 3 * (-80 - p.V_Na)
    else
      p.g_K * (4 * (wbGateInf wbAlphaN wbBetaN (-80)) ^ 3) * (-80 - p.V_K)
  let I_V : Bool → ℝ := fun b ↦
    if b then
      p.g_L +
        p.g_Na * (3 * (wbGateInf wbAlphaM wbBetaM (-80)) ^ 2 * m_inf' *
          wbGateInf wbAlphaH wbBetaH (-80) * (-80 - p.V_Na) +
          (wbGateInf wbAlphaM wbBetaM (-80)) ^ 3 * wbGateInf wbAlphaH wbBetaH (-80))
    else
      p.g_K * (wbGateInf wbAlphaN wbBetaN (-80)) ^ 4
  have hm_deriv : HasDerivAt (wbGateInf wbAlphaM wbBetaM) m_inf' (-80) :=
    hasDerivAt_wbGateInf
      (hasDerivAt_wbAlphaM_of_ne (by norm_num)) (hasDerivAt_wbBetaM (-80))
      (add_pos hαM_pos hβM_pos).ne'
  have hh_deriv : HasDerivAt (wbGateInf wbAlphaH wbBetaH) (x_inf' true) (-80) :=
    hasDerivAt_wbGateInf (hasDerivAt_wbAlphaH (-80)) (hasDerivAt_wbBetaH (-80))
      (add_pos hαH_pos hβH_pos).ne'
  have hn_deriv : HasDerivAt (wbGateInf wbAlphaN wbBetaN) (x_inf' false) (-80) :=
    hasDerivAt_wbGateInf
      (hasDerivAt_wbAlphaN_of_ne (by norm_num)) (hasDerivAt_wbBetaN (-80))
      (add_pos hαN_pos hβN_pos).ne'
  have hfix : algFix M p.g_c (-80 + M.eqCurrent (-80) / p.g_c) (-80) = -80 := by
    rw [algFix_def]
    ring
  have heq : M.vcVectorField p.g_c (-80 + M.eqCurrent (-80) / p.g_c) (M.eqState (-80)) = 0 :=
    (algFix_eq_self_iff_isVCEquilibrium M hgc_pos.ne' _ (-80)).mp hfix
  have hfderiv : HasFDerivAt (M.vcVectorField p.g_c (-80 + M.eqCurrent (-80) / p.g_c))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin'
          (vcJacobian M.capacitance p.g_c I_x x_inf' I_V
            (fun b : Bool ↦ M.relaxationRate b (-80)))))
      (M.eqState (-80)) := by
    refine hasFDerivAt_vcVectorField_eqState M p.g_c _ (-80)
      (fun b ↦ by
        cases b
        · simpa [M] using hn_deriv
        · simpa [M] using hh_deriv)
      (r_eq' := fun b ↦
        if b then
          p.φ * (-(1 / 20) * wbAlphaH (-80) +
            (1 / 10) * Real.exp (-(1 / 10) * (-80 + 28)) /
              (1 + Real.exp (-(1 / 10) * (-80 + 28))) ^ 2)
        else
          p.φ * ((1 / 100) * ((1 - Real.exp (-((1 / 10) * (-80 + 34))) -
            ((1 / 10) * (-80 + 34)) * Real.exp (-((1 / 10) * (-80 + 34)))) /
            (1 - Real.exp (-((1 / 10) * (-80 + 34)))) ^ 2) +
            -(1 / 80) * wbBetaN (-80)))
      (fun b ↦ by
        cases b with
        | false =>
            have hfn : (fun V ↦ M.relaxationRate false V) =
                fun V ↦ p.φ * (wbAlphaN V + wbBetaN V) := by
              ext V
              rw [WangBuzsakiNeuron.toConductanceMembrane_relaxationRate]
              simp [wbTau_def, div_inv_eq_mul]
            rw [hfn]
            exact ((hasDerivAt_wbAlphaN_of_ne (by norm_num)).add
              (hasDerivAt_wbBetaN (-80))).const_mul p.φ
        | true =>
            have hfn : (fun V ↦ M.relaxationRate true V) =
                fun V ↦ p.φ * (wbAlphaH V + wbBetaH V) := by
              ext V
              rw [WangBuzsakiNeuron.toConductanceMembrane_relaxationRate]
              simp [wbTau_def, div_inv_eq_mul]
            rw [hfn]
            exact ((hasDerivAt_wbAlphaH (-80)).add (hasDerivAt_wbBetaH (-80))).const_mul p.φ)
      fun b ↦ by
        have hI :=
          hasFDerivAt_wb_channelCurrent p b (M.steadyStateGate b (-80)) (-80) m_inf' hm_deriv
        cases b <;> simpa [M, I_x, I_V] using hI
  obtain ⟨hm0, hm1, hh0, hh1, hn0, hn1, hm'_b, hh'_b, hn'_b⟩ := wb_deriv_bounds_at_neg80
  have hmc_lt : vcContractionBound p.g_c I_x x_inf' I_V < 1 := by
    have halg := wb_contraction_algebra hm0 hm1 hh0 hh1 hn0 hn1 hm'_b hh'_b hn'_b
    dsimp only at halg
    have hIx_eq : I_x = fun b : Bool ↦
        if b then 35 * (wbGateInf wbAlphaM wbBetaM (-80)) ^ 3 * (-80 - 55)
        else 9 * (4 * (wbGateInf wbAlphaN wbBetaN (-80)) ^ 3) * (-80 - -90) := by
      ext b
      cases b <;> simp [I_x, p]
    have hIV_eq : I_V = fun b : Bool ↦
        if b then
          1 / 10 + 35 * (3 * (wbGateInf wbAlphaM wbBetaM (-80)) ^ 2 * m_inf' *
            wbGateInf wbAlphaH wbBetaH (-80) * (-80 - 55) +
            (wbGateInf wbAlphaM wbBetaM (-80)) ^ 3 * wbGateInf wbAlphaH wbBetaH (-80))
        else 9 * (wbGateInf wbAlphaN wbBetaN (-80)) ^ 4 := by
      ext b
      cases b <;> simp [I_V, p]
    rw [hgc_val, hIx_eq, hIV_eq]
    exact halg
  exact ⟨hgc_val, hC_pos, hgc_pos, hr_pos, heq, hfderiv, hmc_lt,
    fun μ hμ ↦ vcJacobian_eigenvalue_re_neg hC_pos hgc_pos hr_pos hmc_lt hμ⟩

end WangBuzsakiWitness

end

end Papers.arxiv_2308_15477
