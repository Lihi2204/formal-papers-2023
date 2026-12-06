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

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2308_15477.Models

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Equilibrium Uniqueness and Linear Stability under Voltage Clamp

This module formalizes Supplementary Information Section S5 of Amakhin et al.
(`arXiv:2308.15477v3`), analyzing equilibria `(V_{\mathrm{eq}}, x_{\mathrm{eq}})` of the general
conductance-based neuron model (`ConductanceMembrane`) under the proportional voltage-clamp (VC)
protocol:

1. **Fixed-point formulation (`veq:fixedpoint`)**: `algFix` defines
   `\mathrm{alg}_{\mathrm{fix}}(V) = V_{\mathrm{h}} - I_{\mathrm{eq}}(V) / g_{\mathrm{c}}`,
   and `algFix_eq_self_iff_isVCEquilibrium` proves that fixed points of `algFix` correspond
   bijectively to equilibria of `ConductanceMembrane.vcVectorField`.
2. **Contraction derivative `\mu_{\mathrm{c}}` and `1`-norm bound `m_{\mathrm{c}}`**:
   `vcFixedPointDeriv` and `vcContractionBound` formalize
   `\mu_{\mathrm{c}} = -(I_x^\top x_\infty' + I_V^\top \mathbf{1}) / g_{\mathrm{c}}` and
   `m_{\mathrm{c}} = (\|I_x \cdot x_\infty'\|_1 + \|I_V\|_1) / g_{\mathrm{c}}`, with
   `abs_vcFixedPointDeriv_le_vcContractionBound` and the chain-rule derivative `hasDerivAt_algFix`.
3. **Uniqueness of `V_{\mathrm{eq}}`**: `existsUnique_algFix_global`, `existsUnique_algFix_Icc`,
   `algFix_eq_of_ball_contraction`, and the direct `vcContractionBound`-bridged theorems
   `existsUnique_algFix_of_contractionBound_global` and
   `existsUnique_algFix_of_contractionBound_Icc` establish global, interval-invariant, and local
   uniqueness of the VC equilibrium potential whenever `m_{\mathrm{c}} < 1`.
4. **Voltage sandwich bounds**: `algFix_dist_sub_hold_le`, `algFix_voltage_sandwich_shifted`,
   and `algFix_voltage_sandwich` bound `V_{\mathrm{eq}}` relative to `V_{\mathrm{h}}`.
5. **Jacobian `J_{\mathrm{eq}}`, similarity rescaling `J_{\mathrm{scal}}`, and sharp Gershgorin
   Hurwitz stability**: `vcJacobian`, `vcRescaledJacobian`, `vcScalingDiag`, similarity conjugation
   lemmas, the sharp Gershgorin theorems `vcJacobian_isRoot_charpoly_re_neg_of_sum_lt` and
   `vcJacobian_eigenvalue_re_neg_of_sum_lt` under `g_{\mathrm{c}} + \sum_j I_{V,j} >
   \sum_j |I_{x,j} x_{\infty,j}'|` (requiring neither `I_{V,j} \ge 0` nor `m_{\mathrm{c}} < 1`),
   and the unconditional `m_{\mathrm{c}} < 1` corollaries `vcContractionBound_lt_one_imp_sum_lt`,
   `vcJacobian_isRoot_charpoly_re_neg`, and `vcJacobian_eigenvalue_re_neg`.

## Main declarations

- `Papers.arxiv_2308_15477.algFix`,
  `Papers.arxiv_2308_15477.algFix_eq_self_iff_isVCEquilibrium`.
- `Papers.arxiv_2308_15477.vcFixedPointDeriv`, `Papers.arxiv_2308_15477.vcContractionBound`,
  `Papers.arxiv_2308_15477.abs_vcFixedPointDeriv_le_vcContractionBound`,
  `Papers.arxiv_2308_15477.hasDerivAt_algFix`,
  `Papers.arxiv_2308_15477.deriv_algFix_eq_vcFixedPointDeriv`.
- `Papers.arxiv_2308_15477.existsUnique_algFix_global`,
  `Papers.arxiv_2308_15477.existsUnique_algFix_Icc`,
  `Papers.arxiv_2308_15477.algFix_eq_of_ball_contraction`,
  `Papers.arxiv_2308_15477.existsUnique_algFix_of_contractionBound_global`,
  `Papers.arxiv_2308_15477.existsUnique_algFix_of_contractionBound_Icc`.
- `Papers.arxiv_2308_15477.algFix_dist_sub_hold_le`,
  `Papers.arxiv_2308_15477.algFix_voltage_sandwich_shifted`,
  `Papers.arxiv_2308_15477.algFix_voltage_sandwich`,
  `Papers.arxiv_2308_15477.algFix_voltage_sandwich_unshifted_counterexample`.
- `Papers.arxiv_2308_15477.vcJacobian`, `Papers.arxiv_2308_15477.vcRescaledJacobian`,
  `Papers.arxiv_2308_15477.hasFDerivAt_vcVectorField_eqState`,
  `Papers.arxiv_2308_15477.vcScalingDiag`, `Papers.arxiv_2308_15477.vcScalingDiag_isUnit_det`,
  `Papers.arxiv_2308_15477.vcScalingDiag_inv_mul_vcJacobian_mul`,
  `Papers.arxiv_2308_15477.vcScalingDiag_inv_mul_vcJacobian_mul_eq_vcRescaledJacobian`.
- `Papers.arxiv_2308_15477.vcJacobian_isRoot_charpoly_re_neg_of_sum_lt`,
  `Papers.arxiv_2308_15477.vcJacobian_eigenvalue_re_neg_of_sum_lt`,
  `Papers.arxiv_2308_15477.vcContractionBound_lt_one_imp_sum_lt`,
  `Papers.arxiv_2308_15477.vcJacobian_isRoot_charpoly_re_neg`,
  `Papers.arxiv_2308_15477.vcJacobian_eigenvalue_re_neg`,
  `Papers.arxiv_2308_15477.gershgorin_criterion_not_equiv_contractionBound`.

## Source correspondence

- `ACGDSR_main_and_SI.tex`, SI Section S5 (lines 537–603):
  - Eq. `\eqref{veq:fixedpoint}` (line 547): `algFix`, `algFix_eq_self_iff_eqCurrent`,
    `algFix_eq_self_iff_isVCEquilibrium`.
  - Lines 559–568: `vcFixedPointDeriv`, `vcContractionBound`, `vcContractionBound_nonneg`,
    `abs_vcFixedPointDeriv_le_vcContractionBound`, `hasDerivAt_eqCurrent_of_hasFDerivAt`,
    `hasDerivAt_algFix`, `deriv_algFix_eq_vcFixedPointDeriv`, `existsUnique_algFix_global`,
    `existsUnique_algFix_Icc`, `algFix_eq_of_ball_contraction`,
    `existsUnique_algFix_of_contractionBound_global`, `existsUnique_algFix_of_contractionBound_Icc`.
  - Lines 570–598: `vcJacobian`, `vcRescaledJacobian`, `hasFDerivAt_vcVectorField_eqState`,
    `vcScalingDiag`, `vcScalingDiag_isUnit_det`, `vcScalingDiag_isUnit`,
    `vcScalingDiag_inv_mul_vcJacobian_mul`,
    `vcScalingDiag_inv_mul_vcJacobian_mul_eq_vcRescaledJacobian`,
    `vcJacobian_isRoot_charpoly_re_neg_of_sum_lt`, `vcJacobian_eigenvalue_re_neg_of_sum_lt`,
    `vcContractionBound_lt_one_imp_sum_lt`, `vcJacobian_isRoot_charpoly_re_neg`,
    `vcJacobian_eigenvalue_re_neg`, `gershgorin_criterion_not_equiv_contractionBound`.
  - Lines 598–602: `algFix_dist_sub_hold_le`, `algFix_voltage_sandwich_shifted`,
    `algFix_voltage_sandwich`, `algFix_voltage_sandwich_unshifted_counterexample`.
-/

public section

namespace Papers.arxiv_2308_15477

noncomputable section

/-! ### Voltage-Clamp Equilibrium Fixed-Point Map -/

section FixedPoint

variable {ι : Type*} [Fintype ι]

/-- Fixed-point iteration map
`\mathrm{alg}_{\mathrm{fix}}(V) = V_{\mathrm{h}} - I_{\mathrm{eq}}(V) / g_{\mathrm{c}}`
for the voltage-clamp equilibrium potential (`veq:fixedpoint`). -/
def algFix (M : ConductanceMembrane ι) (g_c V_h V : ℝ) : ℝ :=
  V_h - M.eqCurrent V / g_c

/-- Definitional expansion of `algFix`. -/
@[simp] theorem algFix_def (M : ConductanceMembrane ι) (g_c V_h V : ℝ) :
    algFix M g_c V_h V = V_h - M.eqCurrent V / g_c := by
  unfold algFix; rfl

/-- For `g_{\mathrm{c}} \ne 0`, `V` is a fixed point of `algFix` if and only if
`I_{\mathrm{eq}}(V) = g_{\mathrm{c}}(V_{\mathrm{h}} - V)`. -/
theorem algFix_eq_self_iff_eqCurrent (M : ConductanceMembrane ι) {g_c : ℝ} (hg : g_c ≠ 0)
    (V_h V : ℝ) :
    algFix M g_c V_h V = V ↔ M.eqCurrent V = g_c * (V_h - V) := by
  rw [algFix_def]
  constructor
  · intro h
    have hdiv : M.eqCurrent V / g_c = V_h - V := by linarith
    rw [div_eq_iff hg] at hdiv
    linarith
  · intro h
    have hdiv : M.eqCurrent V / g_c = V_h - V := (div_eq_iff hg).mpr (by linarith)
    linarith

/-- Fixed points of `algFix` correspond bijectively to equilibria `(V, x_\infty(V))` of the
voltage-clamp fast subsystem when `g_{\mathrm{c}} \ne 0`. -/
theorem algFix_eq_self_iff_isVCEquilibrium (M : ConductanceMembrane ι) {g_c : ℝ} (hg : g_c ≠ 0)
    (V_h V : ℝ) :
    algFix M g_c V_h V = V ↔ M.vcVectorField g_c V_h (M.eqState V) = 0 := by
  rw [algFix_eq_self_iff_eqCurrent M hg V_h V, M.isVCEquilibrium_iff]
  simp [vcCurrent_def]

/-! ### Contraction Derivative and `1`-Norm Bound -/

/-- Derivative `\mu_{\mathrm{c}} = -(I_x^\top x_\infty' + I_V^\top \mathbf{1}) / g_{\mathrm{c}}`
of the fixed-point map `algFix`. -/
def vcFixedPointDeriv (g_c : ℝ) (I_x x_inf' I_V : ι → ℝ) : ℝ :=
  -((∑ j, I_x j * x_inf' j + ∑ j, I_V j) / g_c)

/-- Definitional expansion of `vcFixedPointDeriv`. -/
theorem vcFixedPointDeriv_def (g_c : ℝ) (I_x x_inf' I_V : ι → ℝ) :
    vcFixedPointDeriv g_c I_x x_inf' I_V =
      -((∑ j, I_x j * x_inf' j + ∑ j, I_V j) / g_c) := by
  unfold vcFixedPointDeriv; rfl

/-- Dimensionless `1`-norm contraction bound
`m_{\mathrm{c}} = (\|I_x \cdot x_\infty'\|_1 + \|I_V\|_1) / g_{\mathrm{c}}`. -/
def vcContractionBound (g_c : ℝ) (I_x x_inf' I_V : ι → ℝ) : ℝ :=
  ((∑ j, |I_x j * x_inf' j|) + ∑ j, |I_V j|) / g_c

/-- Definitional expansion of `vcContractionBound`. -/
theorem vcContractionBound_def (g_c : ℝ) (I_x x_inf' I_V : ι → ℝ) :
    vcContractionBound g_c I_x x_inf' I_V =
      ((∑ j, |I_x j * x_inf' j|) + ∑ j, |I_V j|) / g_c := by
  unfold vcContractionBound; rfl

/-- Nonnegativity of `vcContractionBound` for `0 \le g_{\mathrm{c}}`. -/
theorem vcContractionBound_nonneg {g_c : ℝ} (hg : 0 ≤ g_c) (I_x x_inf' I_V : ι → ℝ) :
    0 ≤ vcContractionBound g_c I_x x_inf' I_V := by
  rw [vcContractionBound_def]
  positivity

/-- The magnitude of the fixed-point derivative `\mu_{\mathrm{c}}` is bounded by the `1`-norm
contraction constant `m_{\mathrm{c}}` whenever `0 < g_{\mathrm{c}}`. -/
theorem abs_vcFixedPointDeriv_le_vcContractionBound {g_c : ℝ} (hg : 0 < g_c)
    (I_x x_inf' I_V : ι → ℝ) :
    |vcFixedPointDeriv g_c I_x x_inf' I_V| ≤ vcContractionBound g_c I_x x_inf' I_V := by
  rw [vcFixedPointDeriv_def, vcContractionBound_def, abs_neg, abs_div, abs_of_pos hg]
  refine div_le_div_of_nonneg_right ?_ hg.le
  calc
    |∑ j, I_x j * x_inf' j + ∑ j, I_V j|
        ≤ |∑ j, I_x j * x_inf' j| + |∑ j, I_V j| := abs_add_le _ _
    _ ≤ (∑ j, |I_x j * x_inf' j|) + ∑ j, |I_V j| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

/-- Chain-rule derivative of the equilibrium ionic current `I_{\mathrm{eq}}(V)` at `V_0` from
the steady-state gating derivatives `x_{\infty,j}'(V_0)` and channel current partial derivatives
`(I_{x,j}, I_{V,j})`. -/
theorem hasDerivAt_eqCurrent_of_hasFDerivAt (M : ConductanceMembrane ι) {V₀ : ℝ}
    {I_x x_inf' I_V : ι → ℝ}
    (hx : ∀ j, HasDerivAt (fun V ↦ M.steadyStateGate j V) (x_inf' j) V₀)
    (hI : ∀ j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j V₀, V₀)) :
    HasDerivAt M.eqCurrent (∑ j, I_x j * x_inf' j + ∑ j, I_V j) V₀ := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun V ↦ M.channelCurrent j (M.steadyStateGate j V) V)
        (I_x j * x_inf' j + I_V j) V₀ := by
    intro j _
    have hpair : HasDerivAt (fun V ↦ (M.steadyStateGate j V, V)) (x_inf' j, 1) V₀ :=
      (hx j).prodMk (hasDerivAt_id' V₀)
    simpa [Function.comp_def, smul_eq_mul] using
      (hI j).comp_hasDerivAt (f := fun V ↦ (M.steadyStateGate j V, V)) V₀ hpair
  have hsum := HasDerivAt.sum hterm
  have heq : M.eqCurrent = ∑ j : ι, fun V ↦ M.channelCurrent j (M.steadyStateGate j V) V := by
    ext V
    rw [ConductanceMembrane.eqCurrent_def, Finset.sum_apply]
  rw [heq]
  simpa only [Finset.sum_add_distrib] using hsum

/-- Chain-rule derivative `\mathrm{alg}_{\mathrm{fix}}'(V_0) = \mu_{\mathrm{c}}` of the
voltage-clamp fixed-point map. -/
theorem hasDerivAt_algFix (M : ConductanceMembrane ι) (g_c V_h : ℝ) {V₀ : ℝ}
    {I_x x_inf' I_V : ι → ℝ}
    (hx : ∀ j, HasDerivAt (fun V ↦ M.steadyStateGate j V) (x_inf' j) V₀)
    (hI : ∀ j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j V₀, V₀)) :
    HasDerivAt (algFix M g_c V_h) (vcFixedPointDeriv g_c I_x x_inf' I_V) V₀ := by
  have halg : algFix M g_c V_h = (fun _ ↦ V_h) - fun V ↦ M.eqCurrent V / g_c := by
    ext V
    rw [algFix_def]
    rfl
  rw [halg, vcFixedPointDeriv_def]
  simpa using
    (hasDerivAt_const V₀ V_h).sub ((hasDerivAt_eqCurrent_of_hasFDerivAt M hx hI).div_const g_c)

/-- Evaluation of `deriv (algFix M g_c V_h) V₀` as `vcFixedPointDeriv`. -/
theorem deriv_algFix_eq_vcFixedPointDeriv (M : ConductanceMembrane ι) (g_c V_h : ℝ) {V₀ : ℝ}
    {I_x x_inf' I_V : ι → ℝ}
    (hx : ∀ j, HasDerivAt (fun V ↦ M.steadyStateGate j V) (x_inf' j) V₀)
    (hI : ∀ j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j V₀, V₀)) :
    deriv (algFix M g_c V_h) V₀ = vcFixedPointDeriv g_c I_x x_inf' I_V :=
  (hasDerivAt_algFix M g_c V_h hx hI).deriv

/-! ### Global, Interval-Invariant, and Local Fixed-Point Uniqueness -/

/-- Global existence and uniqueness of the voltage-clamp equilibrium potential `V_{\mathrm{eq}}`
when `|\mathrm{alg}_{\mathrm{fix}}'(V)| \le m_{\mathrm{c}} < 1` everywhere on `ℝ`. -/
theorem existsUnique_algFix_global (M : ConductanceMembrane ι) (g_c V_h m_c : ℝ)
    (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hdiff : Differentiable ℝ (algFix M g_c V_h))
    (hderiv : ∀ V, |deriv (algFix M g_c V_h) V| ≤ m_c) :
    ∃! V_eq, algFix M g_c V_h V_eq = V_eq := by
  let K : NNReal := ⟨m_c, hm0⟩
  have hK : K < 1 := hm1
  have hlip : LipschitzWith K (algFix M g_c V_h) := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun V ↦ ?_
    change (‖deriv (algFix M g_c V_h) V‖₊ : ℝ) ≤ m_c
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact hderiv V
  have hcontr : ContractingWith K (algFix M g_c V_h) := ⟨hK, hlip⟩
  obtain ⟨V_eq, hfix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨V_eq, hfix, fun V hV ↦ ?_⟩
  exact (hcontr.fixedPoint_unique hV).trans (hcontr.fixedPoint_unique hfix).symm

/-- Existence and uniqueness of a fixed point
`V_{\mathrm{eq}} \in [V_{\mathrm{lo}}, V_{\mathrm{hi}}]` on a closed invariant interval mapped
into itself by `algFix` with contraction factor `m_{\mathrm{c}} < 1`. -/
theorem existsUnique_algFix_Icc (M : ConductanceMembrane ι) (g_c V_h V_lo V_hi m_c : ℝ)
    (hlo_hi : V_lo ≤ V_hi) (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hmaps : Set.MapsTo (algFix M g_c V_h) (Set.Icc V_lo V_hi) (Set.Icc V_lo V_hi))
    (hdiff : ∀ V ∈ Set.Icc V_lo V_hi, DifferentiableAt ℝ (algFix M g_c V_h) V)
    (hderiv : ∀ V ∈ Set.Icc V_lo V_hi, |deriv (algFix M g_c V_h) V| ≤ m_c) :
    ∃! V_eq, V_eq ∈ Set.Icc V_lo V_hi ∧ algFix M g_c V_h V_eq = V_eq := by
  let K : NNReal := ⟨m_c, hm0⟩
  have hK : K < 1 := hm1
  have hlipOn : LipschitzOnWith K (algFix M g_c V_h) (Set.Icc V_lo V_hi) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le hdiff (fun V hV ↦ ?_) (convex_Icc V_lo V_hi)
    change (‖deriv (algFix M g_c V_h) V‖₊ : ℝ) ≤ m_c
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact hderiv V hV
  have hcontr : ContractingWith K (hmaps.restrict (algFix M g_c V_h) _ _) :=
    ⟨hK, lipschitzOnWith_iff_restrict.mp hlipOn⟩
  obtain ⟨V_eq, hV_eq_mem, hfix, _, _⟩ :=
    hcontr.exists_fixedPoint' isClosed_Icc.isComplete hmaps (Set.left_mem_Icc.mpr hlo_hi)
      (edist_ne_top _ _)
  refine ⟨V_eq, ⟨hV_eq_mem, hfix⟩, fun V ⟨hV_mem, hV_fix⟩ ↦ ?_⟩
  have hdist : dist (algFix M g_c V_h V) (algFix M g_c V_h V_eq) ≤ (K : ℝ) * dist V V_eq := by
    simpa only [NNReal.smul_def] using hlipOn.dist_le_mul V hV_mem V_eq hV_eq_mem
  change dist (algFix M g_c V_h V) (algFix M g_c V_h V_eq) ≤ m_c * dist V V_eq at hdist
  rw [hV_fix, hfix] at hdist
  have h0 : (1 - m_c) * dist V V_eq ≤ 0 := by linarith
  have hle : dist V V_eq ≤ 0 := nonpos_of_mul_nonpos_right h0 (sub_pos.mpr hm1)
  exact dist_le_zero.mp hle

/-- Local uniqueness of fixed points of `algFix` on any convex set `s` (in particular, any metric
ball) on which `|\mathrm{alg}_{\mathrm{fix}}'(V)| \le m_{\mathrm{c}} < 1`. -/
theorem algFix_eq_of_ball_contraction (M : ConductanceMembrane ι) (g_c V_h m_c : ℝ)
    {s : Set ℝ} (hs : Convex ℝ s) (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hdiff : ∀ V ∈ s, DifferentiableAt ℝ (algFix M g_c V_h) V)
    (hderiv : ∀ V ∈ s, |deriv (algFix M g_c V_h) V| ≤ m_c)
    {V₁ V₂ : ℝ} (hV₁ : V₁ ∈ s) (hV₂ : V₂ ∈ s)
    (hfix₁ : algFix M g_c V_h V₁ = V₁) (hfix₂ : algFix M g_c V_h V₂ = V₂) :
    V₁ = V₂ := by
  let K : NNReal := ⟨m_c, hm0⟩
  have hlipOn : LipschitzOnWith K (algFix M g_c V_h) s := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le hdiff (fun V hV ↦ ?_) hs
    change (‖deriv (algFix M g_c V_h) V‖₊ : ℝ) ≤ m_c
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact hderiv V hV
  have hdist : dist (algFix M g_c V_h V₁) (algFix M g_c V_h V₂) ≤ (K : ℝ) * dist V₁ V₂ := by
    simpa only [NNReal.smul_def] using hlipOn.dist_le_mul V₁ hV₁ V₂ hV₂
  change dist (algFix M g_c V_h V₁) (algFix M g_c V_h V₂) ≤ m_c * dist V₁ V₂ at hdist
  rw [hfix₁, hfix₂] at hdist
  have h0 : (1 - m_c) * dist V₁ V₂ ≤ 0 := by linarith
  have hle : dist V₁ V₂ ≤ 0 := nonpos_of_mul_nonpos_right h0 (sub_pos.mpr hm1)
  exact dist_le_zero.mp hle

/-- Global existence and uniqueness of the voltage-clamp equilibrium potential `V_{\mathrm{eq}}`
directly from per-voltage steady-state gate and channel-current partial derivatives satisfying
`vcContractionBound g_c (I_x V) (x_inf' V) (I_V V) ≤ m_c < 1` (`SI Section S5`, lines 564–568). -/
theorem existsUnique_algFix_of_contractionBound_global (M : ConductanceMembrane ι)
    {g_c V_h m_c : ℝ} (hg : 0 < g_c) (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    {x_inf' I_x I_V : ℝ → ι → ℝ}
    (hx : ∀ V j, HasDerivAt (fun u ↦ M.steadyStateGate j u) (x_inf' V j) V)
    (hI : ∀ V j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x V j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j V, V))
    (hm : ∀ V, vcContractionBound g_c (I_x V) (x_inf' V) (I_V V) ≤ m_c) :
    ∃! V_eq, algFix M g_c V_h V_eq = V_eq := by
  have hd : ∀ V, HasDerivAt (algFix M g_c V_h)
      (vcFixedPointDeriv g_c (I_x V) (x_inf' V) (I_V V)) V :=
    fun V ↦ hasDerivAt_algFix M g_c V_h (hx V) (hI V)
  refine existsUnique_algFix_global M g_c V_h m_c hm0 hm1 (fun V ↦ (hd V).differentiableAt)
    fun V ↦ ?_
  rw [(hd V).deriv]
  exact (abs_vcFixedPointDeriv_le_vcContractionBound hg (I_x V) (x_inf' V) (I_V V)).trans (hm V)

/-- Interval-invariant existence and uniqueness of the voltage-clamp equilibrium potential
`V_{\mathrm{eq}} \in [V_{\mathrm{lo}}, V_{\mathrm{hi}}]` directly from partial derivatives on
`[V_{\mathrm{lo}}, V_{\mathrm{hi}}]` satisfying `vcContractionBound ≤ m_c < 1`. -/
theorem existsUnique_algFix_of_contractionBound_Icc (M : ConductanceMembrane ι)
    {g_c V_h V_lo V_hi m_c : ℝ} (hlo_hi : V_lo ≤ V_hi) (hg : 0 < g_c)
    (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hmaps : Set.MapsTo (algFix M g_c V_h) (Set.Icc V_lo V_hi) (Set.Icc V_lo V_hi))
    {x_inf' I_x I_V : ℝ → ι → ℝ}
    (hx : ∀ V ∈ Set.Icc V_lo V_hi, ∀ j,
      HasDerivAt (fun u ↦ M.steadyStateGate j u) (x_inf' V j) V)
    (hI : ∀ V ∈ Set.Icc V_lo V_hi, ∀ j,
      HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
        (I_x V j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (M.steadyStateGate j V, V))
    (hm : ∀ V ∈ Set.Icc V_lo V_hi, vcContractionBound g_c (I_x V) (x_inf' V) (I_V V) ≤ m_c) :
    ∃! V_eq, V_eq ∈ Set.Icc V_lo V_hi ∧ algFix M g_c V_h V_eq = V_eq := by
  have hd : ∀ V ∈ Set.Icc V_lo V_hi, HasDerivAt (algFix M g_c V_h)
      (vcFixedPointDeriv g_c (I_x V) (x_inf' V) (I_V V)) V :=
    fun V hV ↦ hasDerivAt_algFix M g_c V_h (hx V hV) (hI V hV)
  refine existsUnique_algFix_Icc M g_c V_h V_lo V_hi m_c hlo_hi hm0 hm1 hmaps
    (fun V hV ↦ (hd V hV).differentiableAt) fun V hV ↦ ?_
  rw [(hd V hV).deriv]
  exact (abs_vcFixedPointDeriv_le_vcContractionBound hg (I_x V) (x_inf' V) (I_V V)).trans
    (hm V hV)

/-! ### Voltage Clamp Equilibrium Sandwich Bounds -/

/-- Universal separation bound between the equilibrium potential `V_{\mathrm{eq}}` and the hold
potential `V_{\mathrm{h}}`: `|V_{\mathrm{eq}} - V_{\mathrm{h}}| \le
|I_{\mathrm{eq}}(V_{\mathrm{h}})| / (g_{\mathrm{c}}(1 - m_{\mathrm{c}}))`. -/
theorem algFix_dist_sub_hold_le (M : ConductanceMembrane ι) (g_c V_h V_eq m_c : ℝ)
    (hfix : algFix M g_c V_h V_eq = V_eq) (hg : 0 < g_c) (hm1 : m_c < 1)
    (hlip : |M.eqCurrent V_eq - M.eqCurrent V_h| ≤ g_c * m_c * |V_eq - V_h|) :
    |V_eq - V_h| ≤ |M.eqCurrent V_h| / (g_c * (1 - m_c)) := by
  have hcur : M.eqCurrent V_eq = g_c * (V_h - V_eq) :=
    (algFix_eq_self_iff_eqCurrent M hg.ne' V_h V_eq).mp hfix
  have habs_cur : |M.eqCurrent V_eq| = g_c * |V_eq - V_h| := by
    rw [hcur, abs_mul, abs_of_pos hg, abs_sub_comm]
  have htri1 : g_c * |V_eq - V_h| ≤ |M.eqCurrent V_eq - M.eqCurrent V_h| + |M.eqCurrent V_h| := by
    calc
      g_c * |V_eq - V_h| = |M.eqCurrent V_eq| := habs_cur.symm
      _ = |(M.eqCurrent V_eq - M.eqCurrent V_h) + M.eqCurrent V_h| := by ring_nf
      _ ≤ |M.eqCurrent V_eq - M.eqCurrent V_h| + |M.eqCurrent V_h| := abs_add_le _ _
  have _htri : g_c * |V_eq - V_h| ≤ g_c * m_c * |V_eq - V_h| + |M.eqCurrent V_h| := by linarith
  have hden : 0 < g_c * (1 - m_c) := mul_pos hg (sub_pos.mpr hm1)
  have hmul : |V_eq - V_h| * (g_c * (1 - m_c)) ≤ |M.eqCurrent V_h| := by linarith
  exact (le_div_iff₀ hden).mpr hmul

/-- Shifted voltage sandwich bound around a resting potential `V_0` where `I_{\mathrm{eq}}(V_0) = 0`
and `V_0 \le V_{\mathrm{h}}`:
`(V_{\mathrm{h}} - V_0)(1 - m_{\mathrm{c}}) \le V_{\mathrm{eq}} - V_0 \le
(V_{\mathrm{h}} - V_0) / (1 - m_{\mathrm{c}})`. -/
theorem algFix_voltage_sandwich_shifted (M : ConductanceMembrane ι) (g_c V_h V_eq V_0 m_c : ℝ)
    (hfix : algFix M g_c V_h V_eq = V_eq) (hI0 : M.eqCurrent V_0 = 0) (hVh : V_0 ≤ V_h)
    (hg : 0 < g_c) (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hlip : |M.eqCurrent V_eq - M.eqCurrent V_0| ≤ g_c * m_c * |V_eq - V_0|) :
    (V_h - V_0) * (1 - m_c) ≤ V_eq - V_0 ∧ V_eq - V_0 ≤ (V_h - V_0) / (1 - m_c) := by
  have hcur : M.eqCurrent V_eq = g_c * (V_h - V_eq) :=
    (algFix_eq_self_iff_eqCurrent M hg.ne' V_h V_eq).mp hfix
  rw [hI0, sub_zero, hcur, abs_mul, abs_of_pos hg] at hlip
  have hstep : |V_h - V_eq| ≤ m_c * |V_eq - V_0| := by
    nlinarith
  have hnonneg : 0 ≤ V_eq - V_0 := by
    by_contra hlt
    push Not at hlt
    have habs1 : |V_eq - V_0| = V_0 - V_eq := by rw [abs_of_neg hlt]; ring
    have habs2 : |V_h - V_eq| = V_h - V_eq := abs_of_pos (by linarith)
    rw [habs1, habs2] at hstep
    nlinarith
  rw [abs_of_nonneg hnonneg, abs_le] at hstep
  obtain ⟨hlo, hhi⟩ := hstep
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg m_c]
  · have hden : 0 < 1 - m_c := sub_pos.mpr hm1
    exact (le_div_iff₀ hden).mpr (by linarith)

/-- Voltage sandwich bound (`SI Section S5`, line 600) at zero resting potential
`I_{\mathrm{eq}}(0) = 0` with `0 \le V_{\mathrm{h}}`:
`V_{\mathrm{h}}(1 - m_{\mathrm{c}}) \le V_{\mathrm{eq}} \le
V_{\mathrm{h}} / (1 - m_{\mathrm{c}})`. -/
theorem algFix_voltage_sandwich (M : ConductanceMembrane ι) (g_c V_h V_eq m_c : ℝ)
    (hfix : algFix M g_c V_h V_eq = V_eq) (hI0 : M.eqCurrent 0 = 0) (hVh : 0 ≤ V_h)
    (hg : 0 < g_c) (hm0 : 0 ≤ m_c) (hm1 : m_c < 1)
    (hlip : |M.eqCurrent V_eq - M.eqCurrent 0| ≤ g_c * m_c * |V_eq - 0|) :
    V_h * (1 - m_c) ≤ V_eq ∧ V_eq ≤ V_h / (1 - m_c) := by
  simpa using algFix_voltage_sandwich_shifted M g_c V_h V_eq 0 m_c hfix hI0 hVh hg hm0 hm1 hlip

end FixedPoint

/-- Concrete passive leak `ConductanceMembrane Unit` (`C = 20`, `g_{\mathrm{L}} = 2`,
`V_{\mathrm{L}} = -60` mV, `g_{\mathrm{c}} = 4`, `m_{\mathrm{c}} = 1 / 2 < 1`) at physiological
hold potential `V_{\mathrm{h}} = -50` mV showing that without shifting by the resting potential
`V_0 = -60` mV and requiring `V_{\mathrm{h}} \ge V_0`, the unshifted line-600 inequality
`V_{\mathrm{h}}(1 - m_{\mathrm{c}}) \le V_{\mathrm{eq}} \le V_{\mathrm{h}} / (1 - m_{\mathrm{c}})`
does not hold (`V_{\mathrm{eq}} = -160 / 3 < -25 = V_{\mathrm{h}}(1 - m_{\mathrm{c}})`). -/
theorem algFix_voltage_sandwich_unshifted_counterexample :
    let M : ConductanceMembrane Unit :=
      { capacitance := 20
        channelCurrent := fun _ _ V ↦ 2 * (V - (-60))
        steadyStateGate := fun _ _ ↦ 0
        relaxationRate := fun _ _ ↦ 1
        capacitance_pos := by norm_num
        relaxationRate_pos := fun _ _ ↦ by norm_num }
    let g_c : ℝ := 4
    let V_h : ℝ := -50
    let V_eq : ℝ := -160 / 3
    let m_c : ℝ := vcContractionBound g_c (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 2)
    0 < g_c ∧ m_c < 1 ∧ algFix M g_c V_h V_eq = V_eq ∧
      (∀ V, |deriv (algFix M g_c V_h) V| ≤ m_c) ∧
      ¬(V_h * (1 - m_c) ≤ V_eq ∧ V_eq ≤ V_h / (1 - m_c)) := by
  dsimp only
  have hm : vcContractionBound 4 (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 2) =
      1 / 2 := by
    rw [vcContractionBound_def]
    norm_num
  rw [hm]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [algFix_def, ConductanceMembrane.eqCurrent_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    norm_num
  · intro V
    have halg : algFix
        { capacitance := 20
          channelCurrent := fun (_ : Unit) _ V ↦ 2 * (V - -60)
          steadyStateGate := fun _ _ ↦ 0
          relaxationRate := fun _ _ ↦ 1
          capacitance_pos := by norm_num
          relaxationRate_pos := fun _ _ ↦ by norm_num } 4 (-50) =
        fun u ↦ -50 - (2 * (u - -60)) / 4 := by
      ext u
      rw [algFix_def, ConductanceMembrane.eqCurrent_def]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [halg]
    have hd : HasDerivAt (fun u : ℝ ↦ -50 - (2 * (u - -60)) / 4) (0 - (2 * 1) / 4) V := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - -60) 1 V := (hasDerivAt_id V).sub_const (-60)
      have h2 : HasDerivAt (fun u : ℝ ↦ (2 * (u - -60)) / 4) ((2 * 1) / 4) V :=
        (h1.const_mul 2).div_const 4
      exact (hasDerivAt_const V (-50 : ℝ)).sub h2
    rw [hd.deriv]
    norm_num
  · norm_num

/-! ### Equilibrium Jacobian, Similarity Rescaling, and Gershgorin Hurwitz Stability -/

section JacobianStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equilibrium Jacobian `J_{\mathrm{eq}}` of the voltage-clamped fast subsystem in block order
`(V, (x_j)_{j \in \iota})` indexed by `Option ι`. -/
def vcJacobian (C g_c : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => -(g_c + ∑ j, I_V j) / C
  | none, some j => -(I_x j) / C
  | some j, none => r_eq j * x_inf' j
  | some i, some j => if i = j then -(r_eq i) else 0

@[simp] theorem vcJacobian_none_none (C g_c : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) :
    vcJacobian C g_c I_x x_inf' I_V r_eq none none = -(g_c + ∑ j, I_V j) / C := by
  unfold vcJacobian; rfl

@[simp] theorem vcJacobian_none_some (C g_c : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (j : ι) :
    vcJacobian C g_c I_x x_inf' I_V r_eq none (some j) = -(I_x j) / C := by
  unfold vcJacobian; rfl

@[simp] theorem vcJacobian_some_none (C g_c : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (j : ι) :
    vcJacobian C g_c I_x x_inf' I_V r_eq (some j) none = r_eq j * x_inf' j := by
  unfold vcJacobian; rfl

@[simp] theorem vcJacobian_some_some (C g_c : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (i j : ι) :
    vcJacobian C g_c I_x x_inf' I_V r_eq (some i) (some j) =
      if i = j then -(r_eq i) else 0 := by
  unfold vcJacobian; rfl

/-- `vcJacobian` is the exact Fréchet derivative of `M.vcVectorField g_c V_h` at `M.eqState V₀`,
confirming the cancellation of `r_{\mathrm{eq},j}' (x_{\infty,j}(V_0) - x_{\mathrm{eq},j}) = 0`
in the `(some j, none)` block noted at lines 581–583 of SI Section S5. -/
theorem hasFDerivAt_vcVectorField_eqState (M : ConductanceMembrane ι) (g_c V_h V₀ : ℝ)
    {I_x x_inf' I_V r_eq' : ι → ℝ}
    (hx : ∀ j, HasDerivAt (fun V ↦ M.steadyStateGate j V) (x_inf' j) V₀)
    (hr : ∀ j, HasDerivAt (fun V ↦ M.relaxationRate j V) (r_eq' j) V₀)
    (hI : ∀ j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j V₀, V₀)) :
    HasFDerivAt (M.vcVectorField g_c V_h)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin'
          (vcJacobian M.capacitance g_c I_x x_inf' I_V (fun j ↦ M.relaxationRate j V₀))))
      (M.eqState V₀) := by
  rw [hasFDerivAt_pi']
  intro u
  cases u with
  | none =>
      have heval_none : HasFDerivAt (fun y : Option ι → ℝ ↦ y none)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) none)
          (M.eqState V₀) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) none).hasFDerivAt
      have hchan : ∀ j ∈ (Finset.univ : Finset ι),
          HasFDerivAt (fun y : Option ι → ℝ ↦ M.channelCurrent j (y (some j)) (y none))
            (I_x j • ContinuousLinearMap.proj (R := ℝ) (some j) +
              I_V j • ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) := by
        intro j _
        have hpair : HasFDerivAt (fun y : Option ι → ℝ ↦ (y (some j), y none))
            ((ContinuousLinearMap.proj (R := ℝ) (some j)).prod
              (ContinuousLinearMap.proj (R := ℝ) none)) (M.eqState V₀) :=
          (ContinuousLinearMap.proj (R := ℝ) (some j)).hasFDerivAt.prodMk heval_none
        have hpt : (M.eqState V₀ (some j), M.eqState V₀ none) = (M.steadyStateGate j V₀, V₀) := by
          simp
        have hIj := hI j
        rw [← hpt] at hIj
        have hcomp := hIj.comp (M.eqState V₀) hpair
        refine hcomp.congr_fderiv ?_
        ext dy
        simp [smul_eq_mul]
      have hsum := HasFDerivAt.sum hchan
      have hvc : HasFDerivAt (fun y : Option ι → ℝ ↦ g_c * (V_h - y none))
          ((-g_c) • ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) := by
        have hsub : HasFDerivAt (fun y : Option ι → ℝ ↦ V_h - y none)
            (0 - ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) :=
          (hasFDerivAt_const V_h (M.eqState V₀)).sub heval_none
        refine (hsub.const_mul g_c).congr_fderiv ?_
        ext dy
        simp
      have hnum : HasFDerivAt
          (fun y : Option ι → ℝ ↦
            -(∑ j : ι, M.channelCurrent j (y (some j)) (y none)) + g_c * (V_h - y none))
          (-(∑ j : ι, (I_x j • ContinuousLinearMap.proj (R := ℝ) (some j) +
              I_V j • ContinuousLinearMap.proj (R := ℝ) none)) +
            (-g_c) • ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) := by
        have h1 := hsum.neg.add hvc
        have hfn_num : ((-∑ i : ι, fun y : Option ι → ℝ ↦
            M.channelCurrent i (y (some i)) (y none)) +
            fun y : Option ι → ℝ ↦ g_c * (V_h - y none)) =
          fun y : Option ι → ℝ ↦
            -(∑ j : ι, M.channelCurrent j (y (some j)) (y none)) + g_c * (V_h - y none) := by
          ext y
          simp [Finset.sum_apply]
        rwa [hfn_num] at h1
      have hdiv := hnum.const_mul M.capacitance⁻¹
      have hfn : (fun x ↦ M.vcVectorField g_c V_h x none) =
          fun y : Option ι → ℝ ↦ M.capacitance⁻¹ *
            (-(∑ j : ι, M.channelCurrent j (y (some j)) (y none)) + g_c * (V_h - y none)) := by
        ext y
        simp [div_eq_inv_mul]
      rw [hfn]
      refine hdiv.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun dy ↦ ?_
      simp only [smul_apply, add_apply, neg_apply, sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_option,
        vcJacobian_none_none, vcJacobian_none_some]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum_neg : ∑ x : ι, -(I_x x) / M.capacitance * dy (some x) =
          -(∑ x : ι, I_x x * dy (some x)) / M.capacitance := by
        have h1 : ∑ x : ι, -(I_x x) / M.capacitance * dy (some x) =
            ∑ x : ι, -(I_x x * dy (some x)) * M.capacitance⁻¹ :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h1, ← Finset.sum_mul, Finset.sum_neg_distrib]
        ring
      rw [hsum_neg]
      ring
  | some j =>
      have heval_none : HasFDerivAt (fun y : Option ι → ℝ ↦ y none)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) none)
          (M.eqState V₀) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) none).hasFDerivAt
      have heval_some : HasFDerivAt (fun y : Option ι → ℝ ↦ y (some j))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) (some j))
          (M.eqState V₀) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι ↦ ℝ) (some j)).hasFDerivAt
      have hgate : HasFDerivAt (fun y : Option ι → ℝ ↦ M.steadyStateGate j (y none))
          (x_inf' j • ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) := by
        have hx' : HasDerivAt (fun V ↦ M.steadyStateGate j V) (x_inf' j) (M.eqState V₀ none) := by
          simpa using hx j
        exact hx'.comp_hasFDerivAt (M.eqState V₀) heval_none
      have hrate : HasFDerivAt (fun y : Option ι → ℝ ↦ M.relaxationRate j (y none))
          (r_eq' j • ContinuousLinearMap.proj (R := ℝ) none) (M.eqState V₀) := by
        have hr' : HasDerivAt (fun V ↦ M.relaxationRate j V) (r_eq' j) (M.eqState V₀ none) := by
          simpa using hr j
        exact hr'.comp_hasFDerivAt (M.eqState V₀) heval_none
      have hprod : HasFDerivAt
          (fun y : Option ι → ℝ ↦
            (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none))
          ((M.steadyStateGate j (M.eqState V₀ none) - M.eqState V₀ (some j)) •
              (r_eq' j • ContinuousLinearMap.proj (R := ℝ) none) +
            M.relaxationRate j (M.eqState V₀ none) •
              (x_inf' j • ContinuousLinearMap.proj (R := ℝ) none -
                ContinuousLinearMap.proj (R := ℝ) (some j))) (M.eqState V₀) :=
        (hgate.sub heval_some).mul hrate
      have hfn : (fun x ↦ M.vcVectorField g_c V_h x (some j)) =
          fun y : Option ι → ℝ ↦
            (M.steadyStateGate j (y none) - y (some j)) * M.relaxationRate j (y none) := by
        ext y
        simp
      rw [hfn]
      refine hprod.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun dy ↦ ?_
      change (M.steadyStateGate j (M.eqState V₀ none) - M.eqState V₀ (some j)) *
          (r_eq' j * dy none) +
          M.relaxationRate j (M.eqState V₀ none) * (x_inf' j * dy none - dy (some j)) =
        (Matrix.toLin'
          (vcJacobian M.capacitance g_c I_x x_inf' I_V (fun j ↦ M.relaxationRate j V₀)) dy)
          (some j)
      simp only [ConductanceMembrane.eqState_none, ConductanceMembrane.eqState_some, sub_self,
        zero_mul, zero_add, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_option,
        vcJacobian_some_none, vcJacobian_some_some]
      have hsingle : ∑ x : ι, (if j = x then -M.relaxationRate j V₀ else 0) * dy (some x) =
          -M.relaxationRate j V₀ * dy (some j) := by
        refine Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj.symm])
          (fun h ↦ absurd (Finset.mem_univ j) h) |>.trans ?_
        simp
      rw [hsingle]
      ring

/-- Similarity-rescaled Jacobian `J_{\mathrm{scal}}` obtained by rescaling gating coordinates by
`x_{\infty,j}' (1 + \delta)`. -/
def vcRescaledJacobian (C g_c δ : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => -(g_c + ∑ j, I_V j) / C
  | none, some j => -((1 + δ) / C) * (I_x j * x_inf' j)
  | some j, none => r_eq j / (1 + δ)
  | some i, some j => if i = j then -(r_eq i) else 0

@[simp] theorem vcRescaledJacobian_none_none (C g_c δ : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) :
    vcRescaledJacobian C g_c δ I_x x_inf' I_V r_eq none none =
      -(g_c + ∑ j, I_V j) / C := by
  unfold vcRescaledJacobian; rfl

@[simp] theorem vcRescaledJacobian_none_some (C g_c δ : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (j : ι) :
    vcRescaledJacobian C g_c δ I_x x_inf' I_V r_eq none (some j) =
      -((1 + δ) / C) * (I_x j * x_inf' j) := by
  unfold vcRescaledJacobian; rfl

@[simp] theorem vcRescaledJacobian_some_none (C g_c δ : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (j : ι) :
    vcRescaledJacobian C g_c δ I_x x_inf' I_V r_eq (some j) none = r_eq j / (1 + δ) := by
  unfold vcRescaledJacobian; rfl

@[simp] theorem vcRescaledJacobian_some_some (C g_c δ : ℝ) (I_x x_inf' I_V r_eq : ι → ℝ) (i j : ι) :
    vcRescaledJacobian C g_c δ I_x x_inf' I_V r_eq (some i) (some j) =
      if i = j then -(r_eq i) else 0 := by
  unfold vcRescaledJacobian; rfl

/-- Diagonal similarity matrix scaling voltage by `1` and each channel gate `j` by
`x_{\infty,j}' (1 + \delta)` (defaulting to `1` if `x_{\infty,j}' = 0`). -/
def vcScalingDiag (δ : ℝ) (x_inf' : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.diagonal
    (fun u ↦ Option.elim u 1 (fun j ↦ if x_inf' j = 0 then 1 else x_inf' j * (1 + δ)))

private lemma vcScalingDiag_weight_ne_zero {α : Type*} {δ : ℝ} (hδ : 1 + δ ≠ 0) (x_inf' : α → ℝ)
    (u : Option α) :
    Option.elim u (1 : ℝ) (fun j ↦ if x_inf' j = 0 then 1 else x_inf' j * (1 + δ)) ≠ 0 := by
  cases u with
  | none => exact one_ne_zero
  | some j =>
      simp only [Option.elim]
      split_ifs with h0
      · exact one_ne_zero
      · exact mul_ne_zero h0 hδ

/-- Invertibility of the determinant of `vcScalingDiag` whenever `1 + \delta \ne 0`. -/
theorem vcScalingDiag_isUnit_det {δ : ℝ} (hδ : 1 + δ ≠ 0) (x_inf' : ι → ℝ) :
    IsUnit (vcScalingDiag δ x_inf').det := by
  rw [vcScalingDiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro u _
  exact vcScalingDiag_weight_ne_zero hδ x_inf' u

/-- `vcScalingDiag` is a unit in the matrix ring whenever `1 + \delta \ne 0`. -/
theorem vcScalingDiag_isUnit {δ : ℝ} (hδ : 1 + δ ≠ 0) (x_inf' : ι → ℝ) :
    IsUnit (vcScalingDiag δ x_inf') :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (vcScalingDiag_isUnit_det hδ x_inf')

private lemma diagonal_inv_mul_mul_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    {d : α → ℝ} (hd : ∀ u, d u ≠ 0) (A : Matrix α α ℝ) (u v : α) :
    ((Matrix.diagonal d)⁻¹ * A * Matrix.diagonal d) u v = (d u)⁻¹ * A u v * d v := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun w ↦ (d w)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext w z
    by_cases hwz : w = z
    · subst hwz
      simp [mul_inv_cancel₀ (hd w)]
    · simp [hwz]
  rw [hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Explicit entry-by-entry formula for the similarity conjugation
`(vcScalingDiag \delta x_\infty')⁻¹ * J_{\mathrm{eq}} * vcScalingDiag \delta x_\infty'`. -/
theorem vcScalingDiag_inv_mul_vcJacobian_mul (C g_c : ℝ) {δ : ℝ} (hδ : 1 + δ ≠ 0)
    (I_x x_inf' I_V r_eq : ι → ℝ) (u v : Option ι) :
    ((vcScalingDiag δ x_inf')⁻¹ * vcJacobian C g_c I_x x_inf' I_V r_eq *
      vcScalingDiag δ x_inf') u v =
      match u, v with
      | none, none => -(g_c + ∑ j, I_V j) / C
      | none, some j =>
          if x_inf' j = 0 then -(I_x j) / C else -((1 + δ) / C) * (I_x j * x_inf' j)
      | some j, none => if x_inf' j = 0 then 0 else r_eq j / (1 + δ)
      | some i, some j => if i = j then -(r_eq i) else 0 := by
  rw [vcScalingDiag, diagonal_inv_mul_mul_diagonal (vcScalingDiag_weight_ne_zero hδ x_inf')]
  cases u <;> cases v
  · simp
  · rename_i j
    simp only [Option.elim, vcJacobian_none_some]
    split_ifs with h0
    · ring
    · ring
  · rename_i j
    simp only [Option.elim, vcJacobian_some_none]
    split_ifs with h0
    · simp [h0]
    · field_simp [h0, hδ]
  · rename_i i j
    simp only [Option.elim, vcJacobian_some_some]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with h0
      · ring
      · have hw : x_inf' i * (1 + δ) ≠ 0 := mul_ne_zero h0 hδ
        field_simp [hw]
    · simp [hij]

/-- When every steady-state gating derivative `x_{\infty,j}'` is nonzero and `1 + \delta \ne 0`,
conjugation by `vcScalingDiag` transforms `vcJacobian` identically into `vcRescaledJacobian`. -/
theorem vcScalingDiag_inv_mul_vcJacobian_mul_eq_vcRescaledJacobian (C g_c : ℝ) {δ : ℝ}
    (hδ : 1 + δ ≠ 0) (I_x x_inf' I_V r_eq : ι → ℝ) (hx : ∀ j, x_inf' j ≠ 0) :
    (vcScalingDiag δ x_inf')⁻¹ * vcJacobian C g_c I_x x_inf' I_V r_eq *
      vcScalingDiag δ x_inf' =
      vcRescaledJacobian C g_c δ I_x x_inf' I_V r_eq := by
  ext u v
  rw [vcScalingDiag_inv_mul_vcJacobian_mul C g_c hδ I_x x_inf' I_V r_eq u v]
  cases u <;> cases v <;> simp [hx]

private lemma option_offDiagRowSum_none (B : Matrix (Option ι) (Option ι) ℝ) :
    B.offDiagRowSum none = ∑ j : ι, ‖B none (some j)‖ := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Option ι))
    (fun v ↦ ‖B none v‖) (Finset.mem_univ none)
  rw [Fintype.sum_option] at h1
  rw [Matrix.offDiagRowSum_def]
  linarith

private lemma option_offDiagRowSum_some (B : Matrix (Option ι) (Option ι) ℝ)
    (hdiag : ∀ i j : ι, i ≠ j → B (some i) (some j) = 0) (i : ι) :
    B.offDiagRowSum (some i) = ‖B (some i) none‖ := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Option ι))
    (fun v ↦ ‖B (some i) v‖) (Finset.mem_univ (some i))
  rw [Fintype.sum_option] at h1
  have hsum : ∑ j : ι, ‖B (some i) (some j)‖ = ‖B (some i) (some i)‖ := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
    rw [hdiag i j hji.symm, norm_zero]
  rw [Matrix.offDiagRowSum_def]
  linarith

private lemma diagonal_conj_charpoly_isRoot {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : ∀ u, w u ≠ 0) (J : Matrix α α ℝ) {μ : ℂ}
    (hμ : (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    (((Matrix.diagonal w)⁻¹ * J * Matrix.diagonal w).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  have huD_isUnit : IsUnit ((Matrix.diagonal w).map (algebraMap ℝ ℂ)) := by
    have hdiag : (Matrix.diagonal w).map (algebraMap ℝ ℂ) =
        Matrix.diagonal (fun u ↦ algebraMap ℝ ℂ (w u)) := by
      ext u v
      by_cases huv : u = v <;> simp [huv]
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro u _
    simp [hw u]
  let uD := huD_isUnit.unit
  have hdet_w : IsUnit (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro u _
    exact hw u
  have huD_inv : uD.val⁻¹ = (Matrix.diagonal w)⁻¹.map (algebraMap ℝ ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    change (Matrix.diagonal w).map (algebraMap ℝ ℂ) *
      (Matrix.diagonal w)⁻¹.map (algebraMap ℝ ℂ) = 1
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet_w, Matrix.map_one (algebraMap ℝ ℂ) rfl rfl]
  have hB_map : ((Matrix.diagonal w)⁻¹ * J * Matrix.diagonal w).map (algebraMap ℝ ℂ) =
      uD.val⁻¹ * J.map (algebraMap ℝ ℂ) * uD.val := by
    change ((Matrix.diagonal w)⁻¹ * J * Matrix.diagonal w).map (algebraMap ℝ ℂ) =
      uD.val⁻¹ * J.map (algebraMap ℝ ℂ) * (Matrix.diagonal w).map (algebraMap ℝ ℂ)
    rw [huD_inv, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [hB_map, Matrix.charpoly_units_conj']
  exact hμ

/-- **Sharp Gershgorin Hurwitz stability of `J_{\mathrm{eq}}` (`SI Section S5`, lines 570–596)**:
assuming `C > 0`, positive relaxation rates `r_{\mathrm{eq},j} > 0`, and
`\sum_j |I_{x,j} x_{\infty,j}'| < g_{\mathrm{c}} + \sum_j I_{V,j}` (which in particular implies
`g_{\mathrm{c}} + \sum_j I_{V,j} > 0` and requires neither `I_{V,j} \ge 0` nor
`m_{\mathrm{c}} < 1`), every complex root `μ` of the characteristic polynomial of `J_{\mathrm{eq}}`
lies in the open left half-plane `μ.re < 0`. -/
theorem vcJacobian_isRoot_charpoly_re_neg_of_sum_lt {C g_c : ℝ} (hC : 0 < C)
    {I_x x_inf' I_V r_eq : ι → ℝ}
    (hr : ∀ j, 0 < r_eq j)
    (hsum : ∑ j, |I_x j * x_inf' j| < g_c + ∑ j, I_V j)
    {μ : ℂ} (hμ : ((vcJacobian C g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re < 0 := by
  let S0 : ℝ := ∑ j, |I_x j * x_inf' j|
  let S1 : ℝ := ∑ j, |I_x j|
  let G : ℝ := g_c + ∑ j, I_V j
  have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have _hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hG_pos : 0 < G := lt_of_le_of_lt hS0_nonneg hsum
  let δ : ℝ := (G - S0) / (2 * (S0 + 1))
  let ε : ℝ := (G - S0) / (4 * (S1 + 1))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hsum) (by positivity)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hsum) (by positivity)
  let w : Option ι → ℝ :=
    fun u ↦ Option.elim u 1 (fun j ↦ if x_inf' j = 0 then ε else x_inf' j * (1 + δ))
  have hw : ∀ u, w u ≠ 0 := by
    intro u
    cases u with
    | none => exact one_ne_zero
    | some j =>
        simp only [w, Option.elim]
        split_ifs with h0
        · exact hε_pos.ne'
        · exact mul_ne_zero h0 (by linarith)
  let J := vcJacobian C g_c I_x x_inf' I_V r_eq
  let B : Matrix (Option ι) (Option ι) ℝ := (Matrix.diagonal w)⁻¹ * J * Matrix.diagonal w
  have hB_entry : ∀ u v, B u v = (w u)⁻¹ * J u v * w v :=
    diagonal_inv_mul_mul_diagonal hw J
  have hrootB : (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ :=
    diagonal_conj_charpoly_isRoot hw J hμ
  obtain ⟨u, hu⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hrootB
  rw [Matrix.mem_gershgorinDisc_iff] at hu
  have hre_le : μ.re - B u u ≤ B.offDiagRowSum u := by
    have hre1 : μ.re - B u u = (μ - (B.map (algebraMap ℝ ℂ)) u u).re := by simp
    have hre2 : (μ - (B.map (algebraMap ℝ ℂ)) u u).re ≤ ‖μ - (B.map (algebraMap ℝ ℂ)) u u‖ :=
      Complex.re_le_norm _
    have hoff : (B.map (algebraMap ℝ ℂ)).offDiagRowSum u = B.offDiagRowSum u := by
      simp [Matrix.offDiagRowSum_def]
    linarith
  have hstrict : B.offDiagRowSum u < -B u u := by
    cases u with
    | none =>
        rw [option_offDiagRowSum_none]
        have hB00 : B none none = -G / C := by rw [hB_entry]; simp [w, J, G]
        rw [hB00]
        have hterm : ∀ j : ι, ‖B none (some j)‖ ≤
            ((1 + δ) * |I_x j * x_inf' j| + ε * |I_x j|) / C := by
          intro j
          rw [hB_entry, Real.norm_eq_abs]
          simp only [w, J, Option.elim, vcJacobian_none_some, inv_one, one_mul]
          split_ifs with h0
          · rw [h0, mul_zero, abs_zero, mul_zero, zero_add, abs_mul, abs_div, abs_neg,
              abs_of_pos hC, abs_of_pos hε_pos]
            exact le_of_eq (by ring)
          · have h1δ : 0 < 1 + δ := by linarith
            rw [abs_mul, abs_div, abs_neg, abs_of_pos hC, abs_mul, abs_of_pos h1δ]
            have hle : |I_x j| / C * (|x_inf' j| * (1 + δ)) =
                (1 + δ) * |I_x j * x_inf' j| / C := by rw [abs_mul]; ring
            rw [hle, add_div]
            exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hε_pos.le (abs_nonneg _)) hC.le)
        have hsum_le : ∑ j : ι, ‖B none (some j)‖ ≤ ((1 + δ) * S0 + ε * S1) / C := by
          calc
            ∑ j : ι, ‖B none (some j)‖
                ≤ ∑ j : ι, (((1 + δ) * |I_x j * x_inf' j| + ε * |I_x j|) / C) :=
                  Finset.sum_le_sum fun j _ ↦ hterm j
            _ = ((1 + δ) * S0 + ε * S1) / C := by
                  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
                    ← Finset.mul_sum, S0, S1]
        have hδ_bound : δ * S0 ≤ (G - S0) / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        have hε_bound : ε * S1 ≤ (G - S0) / 4 := by
          dsimp only [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hdiv : ((1 + δ) * S0 + ε * S1) / C < G / C :=
          div_lt_div_of_pos_right (by linarith [hG_pos]) hC
        linarith [show -(-G / C) = G / C by ring]
    | some i =>
        have hdiag : ∀ a b : ι, a ≠ b → B (some a) (some b) = 0 := by
          intro a b hab; rw [hB_entry]; simp [J, hab]
        rw [option_offDiagRowSum_some B hdiag i]
        have hBii : B (some i) (some i) = -(r_eq i) := by
          rw [hB_entry]
          simp only [w, J, Option.elim, vcJacobian_some_some, ↓reduceIte]
          split_ifs with h0
          · field_simp [hε_pos.ne']
          · field_simp [show x_inf' i * (1 + δ) ≠ 0 from mul_ne_zero h0 (by linarith)]
        rw [hBii, neg_neg, hB_entry, Real.norm_eq_abs]
        simp only [w, J, Option.elim, vcJacobian_some_none, mul_one]
        split_ifs with h0
        · simp [h0, hr i]
        · have hsimp : (x_inf' i * (1 + δ))⁻¹ * (r_eq i * x_inf' i) = r_eq i / (1 + δ) := by
            field_simp [h0, show (1 + δ) ≠ 0 by linarith]
          rw [hsimp, abs_of_pos (div_pos (hr i) (by linarith))]
          exact div_lt_self (hr i) (by linarith)
  linarith

/-- Eigenvalue form of `vcJacobian_isRoot_charpoly_re_neg_of_sum_lt`: under `0 < C`,
`∀ j, 0 < r_eq j`, and `∑ j, |I_x j * x_inf' j| < g_c + ∑ j, I_V j`, every complex eigenvalue `μ`
of `Matrix.toLin' (J_{\mathrm{eq}} \otimes_{\mathbb{R}} \mathbb{C})` satisfies `μ.re < 0`. -/
theorem vcJacobian_eigenvalue_re_neg_of_sum_lt {C g_c : ℝ} (hC : 0 < C)
    {I_x x_inf' I_V r_eq : ι → ℝ}
    (hr : ∀ j, 0 < r_eq j)
    (hsum : ∑ j, |I_x j * x_inf' j| < g_c + ∑ j, I_V j)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((vcJacobian C g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ))) μ) :
    μ.re < 0 := by
  have hroot : ((vcJacobian C g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin']
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ
  exact vcJacobian_isRoot_charpoly_re_neg_of_sum_lt hC hr hsum hroot

end JacobianStability

/-- One-way implication from `m_{\mathrm{c}} < 1` (`vcContractionBound < 1`) and
`g_{\mathrm{c}} > 0` to the Gershgorin dominance hypotheses `0 < g_{\mathrm{c}} + \sum_j I_{V,j}`
and `\sum_j |I_{x,j} x_{\infty,j}'| < g_{\mathrm{c}} + \sum_j I_{V,j}` (without any sign
assumption on `I_{V,j}`). -/
theorem vcContractionBound_lt_one_imp_sum_lt {ι : Type*} [Fintype ι] {g_c : ℝ} (hg : 0 < g_c)
    {I_x x_inf' I_V : ι → ℝ} (hm : vcContractionBound g_c I_x x_inf' I_V < 1) :
    0 < g_c + ∑ j, I_V j ∧ ∑ j, |I_x j * x_inf' j| < g_c + ∑ j, I_V j := by
  have hlt : (∑ j, |I_x j * x_inf' j|) + ∑ j, |I_V j| < g_c := by
    simpa [vcContractionBound_def] using (div_lt_one hg).mp hm
  have hS0_nonneg : 0 ≤ ∑ j, |I_x j * x_inf' j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hneg_le : -(∑ j, |I_V j|) ≤ ∑ j, I_V j := by
    have h1 : ∀ j ∈ (Finset.univ : Finset ι), -(|I_V j|) ≤ I_V j :=
      fun j _ ↦ neg_abs_le (I_V j)
    simpa [Finset.sum_neg_distrib] using Finset.sum_le_sum h1
  constructor <;> linarith

section JacobianContractionCorollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gershgorin Hurwitz stability of `J_{\mathrm{eq}}` under `m_{\mathrm{c}} < 1`
(`SI Section S5`, lines 569–597)**: assuming `C > 0`, `g_{\mathrm{c}} > 0`, positive relaxation
rates `r_{\mathrm{eq},j} > 0`, and `m_{\mathrm{c}} < 1` (with no sign assumption on `I_{V,j}`),
every complex root `μ` of the characteristic polynomial of `J_{\mathrm{eq}}` lies in the open left
half-plane `μ.re < 0`. -/
theorem vcJacobian_isRoot_charpoly_re_neg {C g_c : ℝ} (hC : 0 < C) (hg : 0 < g_c)
    {I_x x_inf' I_V r_eq : ι → ℝ}
    (hr : ∀ j, 0 < r_eq j)
    (hm : vcContractionBound g_c I_x x_inf' I_V < 1)
    {μ : ℂ} (hμ : ((vcJacobian C g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re < 0 := by
  obtain ⟨_, hsum⟩ := vcContractionBound_lt_one_imp_sum_lt hg hm
  exact vcJacobian_isRoot_charpoly_re_neg_of_sum_lt hC hr hsum hμ

/-- Eigenvalue form of `vcJacobian_isRoot_charpoly_re_neg`: under `0 < C`, `0 < g_c`,
`∀ j, 0 < r_eq j`, and `vcContractionBound g_c I_x x_inf' I_V < 1`, every complex eigenvalue `μ`
of `Matrix.toLin' (J_{\mathrm{eq}} \otimes_{\mathbb{R}} \mathbb{C})` has `μ.re < 0`. -/
theorem vcJacobian_eigenvalue_re_neg {C g_c : ℝ} (hC : 0 < C) (hg : 0 < g_c)
    {I_x x_inf' I_V r_eq : ι → ℝ}
    (hr : ∀ j, 0 < r_eq j)
    (hm : vcContractionBound g_c I_x x_inf' I_V < 1)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((vcJacobian C g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ))) μ) :
    μ.re < 0 := by
  obtain ⟨_, hsum⟩ := vcContractionBound_lt_one_imp_sum_lt hg hm
  exact vcJacobian_eigenvalue_re_neg_of_sum_lt hC hr hsum hμ

end JacobianContractionCorollaries

/-- Concrete passive leak `ConductanceMembrane Unit` (`C = 1`, `I_1(x_1, V) = 10 V`,
`x_{\infty,1}(V) = 0`, `r_1(V) = 1`, `g_{\mathrm{c}} = 10`, `V_{\mathrm{h}} = 0`,
`V_{\mathrm{eq}} = 0`, giving `I_V = 10 \ge 0`, `I_x = 0`, `x_\infty' = 0`) refuting the converse
of SI Section S5 line 598 (`"This is equivalent to m_c < 1"`): at the exact VC equilibrium
`M.eqState 0`, the Gershgorin dominance condition
`g_{\mathrm{c}} + \sum_j I_{V,j} = 20 > 0 = \sum_j |I_{x,j} x_{\infty,j}'|` and Hurwitz stability
of `J_{\mathrm{eq}}` hold even though `m_{\mathrm{c}} = 1 \not< 1`. -/
theorem gershgorin_criterion_not_equiv_contractionBound :
    let M : ConductanceMembrane Unit :=
      { capacitance := 1
        channelCurrent := fun _ _ V ↦ 10 * V
        steadyStateGate := fun _ _ ↦ 0
        relaxationRate := fun _ _ ↦ 1
        capacitance_pos := by norm_num
        relaxationRate_pos := fun _ _ ↦ by norm_num }
    let g_c : ℝ := 10
    let I_x : Unit → ℝ := fun _ ↦ 0
    let x_inf' : Unit → ℝ := fun _ ↦ 0
    let I_V : Unit → ℝ := fun _ ↦ 10
    let r_eq : Unit → ℝ := fun j ↦ M.relaxationRate j 0
    0 < M.capacitance ∧ 0 < g_c ∧ (∀ j, 0 < r_eq j) ∧ (∀ j, 0 ≤ I_V j) ∧
      M.vcVectorField g_c 0 (M.eqState 0) = 0 ∧
      HasFDerivAt (M.vcVectorField g_c 0)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (vcJacobian M.capacitance g_c I_x x_inf' I_V r_eq)))
        (M.eqState 0) ∧
      ∑ j, |I_x j * x_inf' j| < g_c + ∑ j, I_V j ∧
      (∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin'
            ((vcJacobian M.capacitance g_c I_x x_inf' I_V r_eq).map (algebraMap ℝ ℂ))) μ →
          μ.re < 0) ∧
      vcContractionBound g_c I_x x_inf' I_V = 1 ∧
      ¬ vcContractionBound g_c I_x x_inf' I_V < 1 := by
  dsimp only
  have hsum : (∑ _j : Unit, |(0 : ℝ) * 0|) < 10 + ∑ _j : Unit, (10 : ℝ) := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have hmc : vcContractionBound 10 (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 10) =
      1 := by
    rw [vcContractionBound_def]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have heq : (ConductanceMembrane.mk 1 (fun (_ : Unit) _ V ↦ 10 * V) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (by norm_num) (fun _ _ ↦ by norm_num)).vcVectorField 10 0
      ((ConductanceMembrane.mk 1 (fun (_ : Unit) _ V ↦ 10 * V) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
        (by norm_num) (fun _ _ ↦ by norm_num)).eqState 0) = 0 := by
    rw [ConductanceMembrane.isVCEquilibrium_iff, ConductanceMembrane.eqCurrent_def, vcCurrent_def]
    simp
  have hfderiv : HasFDerivAt
      ((ConductanceMembrane.mk 1 (fun (_ : Unit) _ V ↦ 10 * V) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
        (by norm_num) (fun _ _ ↦ by norm_num)).vcVectorField 10 0)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (vcJacobian 1 10 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 10) (fun _ ↦ 1))))
      ((ConductanceMembrane.mk 1 (fun (_ : Unit) _ V ↦ 10 * V) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
        (by norm_num) (fun _ _ ↦ by norm_num)).eqState 0) := by
    refine hasFDerivAt_vcVectorField_eqState _ 10 0 0
      (fun _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℝ)) (r_eq' := fun _ ↦ 0)
      (fun _ ↦ hasDerivAt_const (0 : ℝ) (1 : ℝ)) fun _ ↦ ?_
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ)))
    refine (hsnd.const_mul (10 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
    simp
  refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, heq, hfderiv, hsum,
    ?_, hmc, ?_⟩
  · intro μ hμ
    exact vcJacobian_eigenvalue_re_neg_of_sum_lt (by norm_num) (fun _ ↦ by norm_num) hsum hμ
  · rw [hmc]
    norm_num

end

end Papers.arxiv_2308_15477
