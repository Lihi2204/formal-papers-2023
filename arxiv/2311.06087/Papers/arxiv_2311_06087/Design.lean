module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import Papers.arxiv_2311_06087.Feasibility

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Saturated Affine Pulse-Modulated Controller Design and NMB Benchmark Certification

This module formalizes the saturated piecewise-affine pulse-modulated controller synthesis
procedure from Section VI (`\section{DESIGN}`) together with certified numerical verification on
the neuromuscular blockade (NMB) *atracurium* PK/PD benchmark from Sections II and VI–VII of
Medvedev, Proskurnikov, and Zhusubaliyev, *Impulsive feedback control for dosing applications*
(`arXiv:2311.06087v1`):

1. **Saturated piecewise-affine modulation functions**: `Papers.«arxiv-2311.06087».satAffine`,
   `Papers.«arxiv-2311.06087».designPhiBar`, `Papers.«arxiv-2311.06087».designFBar`,
   `Papers.«arxiv-2311.06087».designPhi`, and `Papers.«arxiv-2311.06087».designF`,
   establishing admissibility (`Papers.«arxiv-2311.06087».isAdmissibleModulation_design`), exact
   chain-rule slopes
   $F'(\bar{y}_0) = k_4 \varphi'(\bar{y}_0)$ and $\Phi'(\bar{y}_0) = k_2 \varphi'(\bar{y}_0)$ on
   the unsaturated linear regime (`Papers.«arxiv-2311.06087».hasDerivAt_designF_of_mem_Ioo`,
   `Papers.«arxiv-2311.06087».hasDerivAt_designPhi_of_mem_Ioo`), and global non-saturation
   conditions when the
   saturation limits lie outside the $[0, 100]$ range of $\varphi$.
2. **Controller gain and offset synthesis for Control Problem 1**:
`Papers.«arxiv-2311.06087».designGainK2`,
   `Papers.«arxiv-2311.06087».designGainK4`, `Papers.«arxiv-2311.06087».designOffsetK1`,
   `Papers.«arxiv-2311.06087».designOffsetK3`, and
   `Papers.«arxiv-2311.06087».solvesControlProblem1_synthesized`, proving that whenever the target
   1-cycle
   parameters $(\lambda, T)$ lie strictly within the saturation limits and the linearized
   return-map Jacobian $Q'(X) = e^{T A} + K C$ is Schur stable, the synthesized controller solves
   Control Problem 1 (`Papers.«arxiv-2311.06087».SolvesControlProblem1`).
3. **Weighted row-sum Schur stability criterion**:
   `Papers.«arxiv-2311.06087».isSchurStable_of_weighted_row_sum_lt_one`, certifying Schur stability
   of $3 \times 3$
   real matrices from strictly sub-unit weighted $\ell_\infty$ row sums.
4. **Certified NMB *atracurium* benchmark**: `Papers.«arxiv-2311.06087».nmbMatrix`,
`Papers.«arxiv-2311.06087».nmbTargetLam`,
   `Papers.«arxiv-2311.06087».nmbTargetT`, certified rational enclosures for the fixed point $X
   \approx [269.60,
   84.58, 13.62]^\top$ (`Papers.«arxiv-2311.06087».nmb_fixedPoint_zero_bounds`,
   `Papers.«arxiv-2311.06087».nmb_fixedPoint_one_bounds`,
   `Papers.«arxiv-2311.06087».nmb_fixedPoint_two_bounds`), Schur stability of
   the closed-loop return-map Jacobian
   (`Papers.«arxiv-2311.06087».isSchurStable_nmb_returnJacobian`), and the
   joint non-vacuity theorem `Papers.«arxiv-2311.06087».nmb_benchmark_solvesControlProblem1`.

## Main declarations

- `Papers.«arxiv-2311.06087».satAffine`, `Papers.«arxiv-2311.06087».designPhiBar`,
  `Papers.«arxiv-2311.06087».designFBar`, `Papers.«arxiv-2311.06087».designPhi`,
  `Papers.«arxiv-2311.06087».designF`, `Papers.«arxiv-2311.06087».hasDerivAt_designPhi_of_mem_Ioo`,
  `Papers.«arxiv-2311.06087».hasDerivAt_designF_of_mem_Ioo`,
  `Papers.«arxiv-2311.06087».designPhi_eq_affine_of_bounds`,
  `Papers.«arxiv-2311.06087».designF_eq_affine_of_bounds`,
  `Papers.«arxiv-2311.06087».isAdmissibleModulation_design`.
- `Papers.«arxiv-2311.06087».designGainK2`, `Papers.«arxiv-2311.06087».designGainK4`,
  `Papers.«arxiv-2311.06087».designOffsetK1`,
  `Papers.«arxiv-2311.06087».designOffsetK3`,
  `Papers.«arxiv-2311.06087».designPhi_synthesized_apply`,
  `Papers.«arxiv-2311.06087».designF_synthesized_apply`,
  `Papers.«arxiv-2311.06087».hasDerivAt_designPhi_synthesized`,
  `Papers.«arxiv-2311.06087».hasDerivAt_designF_synthesized`,
  `Papers.«arxiv-2311.06087».solvesControlProblem1_synthesized`.
- `Papers.«arxiv-2311.06087».isSchurStable_of_weighted_row_sum_lt_one`.
- `Papers.«arxiv-2311.06087».nmbV₁`, `Papers.«arxiv-2311.06087».nmbV₂`,
  `Papers.«arxiv-2311.06087».nmbV₃`, `Papers.«arxiv-2311.06087».nmbC50`,
  `Papers.«arxiv-2311.06087».nmbAlpha₀`,
  `Papers.«arxiv-2311.06087».nmbGamma₀`, `Papers.«arxiv-2311.06087».nmbTargetLam`,
  `Papers.«arxiv-2311.06087».nmbTargetT`, `Papers.«arxiv-2311.06087».nmbTargetDF`,
  `Papers.«arxiv-2311.06087».nmbTargetDPhi`, `Papers.«arxiv-2311.06087».nmbMatrix`,
  `Papers.«arxiv-2311.06087».nmbMatrix_isMetzler`,
  `Papers.«arxiv-2311.06087».nmbMatrix_isHurwitzStable`,
  `Papers.«arxiv-2311.06087».nmbMatrix_sisoTransferFun_eq_pkTransferFun`,
  `Papers.«arxiv-2311.06087».nmb_fixedPoint_zero_bounds`,
  `Papers.«arxiv-2311.06087».nmb_fixedPoint_one_bounds`,
  `Papers.«arxiv-2311.06087».nmb_fixedPoint_two_bounds`,
  `Papers.«arxiv-2311.06087».isSchurStable_nmb_returnJacobian`,
  `Papers.«arxiv-2311.06087».nmb_benchmark_solvesControlProblem1`.

## Source correspondence

- Section VI (`\section{DESIGN}`, `\eqref{eq:modulation}`, `\eqref{eq:F_prime_Phi_prime}`,
  lines 345–429) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - Saturated piecewise-affine modulation functions and chain-rule design formulas:
    `Papers.«arxiv-2311.06087».satAffine`, `Papers.«arxiv-2311.06087».designPhiBar`,
    `Papers.«arxiv-2311.06087».designFBar`, `Papers.«arxiv-2311.06087».designPhi`,
    `Papers.«arxiv-2311.06087».designF`,
    `Papers.«arxiv-2311.06087».hasDerivAt_designPhi_of_mem_Ioo`,
    `Papers.«arxiv-2311.06087».hasDerivAt_designF_of_mem_Ioo`,
    `Papers.«arxiv-2311.06087».designPhi_eq_affine_of_bounds`,
    `Papers.«arxiv-2311.06087».designF_eq_affine_of_bounds`,
    `Papers.«arxiv-2311.06087».isAdmissibleModulation_design`,
    `Papers.«arxiv-2311.06087».designGainK2`, `Papers.«arxiv-2311.06087».designGainK4`,
    `Papers.«arxiv-2311.06087».designOffsetK1`,
    `Papers.«arxiv-2311.06087».designOffsetK3`,
    `Papers.«arxiv-2311.06087».solvesControlProblem1_synthesized`.
- Section II (`\label{sec:NMB}`, `\eqref{eq:lin_NMB}`, `\eqref{eq:nonlin_NMB}`, lines 94–113) and
  Section VI (`\eqref{eq:X}`, `\eqref{eq:F_Phi_fixed_point}`, lines 351–408) of `ecc24.tex`
  (`arXiv:2311.06087v1`):
  - Atracurium PK/PD parameters, fixed point, Jacobian stability, and benchmark controller:
    `Papers.«arxiv-2311.06087».nmbV₁`, `Papers.«arxiv-2311.06087».nmbV₂`,
    `Papers.«arxiv-2311.06087».nmbV₃`, `Papers.«arxiv-2311.06087».nmbC50`,
    `Papers.«arxiv-2311.06087».nmbAlpha₀`,
    `Papers.«arxiv-2311.06087».nmbGamma₀`, `Papers.«arxiv-2311.06087».nmbTargetLam`,
    `Papers.«arxiv-2311.06087».nmbTargetT`, `Papers.«arxiv-2311.06087».nmbTargetDF`,
    `Papers.«arxiv-2311.06087».nmbTargetDPhi`, `Papers.«arxiv-2311.06087».nmbMatrix`,
    `Papers.«arxiv-2311.06087».nmbMatrix_isMetzler`,
    `Papers.«arxiv-2311.06087».nmbMatrix_isHurwitzStable`,
    `Papers.«arxiv-2311.06087».nmbMatrix_sisoTransferFun_eq_pkTransferFun`,
    `Papers.«arxiv-2311.06087».nmb_fixedPoint_zero_bounds`,
    `Papers.«arxiv-2311.06087».nmb_fixedPoint_one_bounds`,
    `Papers.«arxiv-2311.06087».nmb_fixedPoint_two_bounds`,
    `Papers.«arxiv-2311.06087».isSchurStable_nmb_returnJacobian`,
    `Papers.«arxiv-2311.06087».nmb_benchmark_solvesControlProblem1`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2311_06087

open Dynamics

/-! ### 1. Saturated piecewise-affine modulation functions -/

section SaturatedAffineModulation

/-- Saturated affine map $\xi \mapsto \max(\mathrm{lo}, \min(\mathrm{hi}, \mathrm{slope} \cdot \xi
+ \mathrm{offset}))$. -/
def satAffine (lo hi slope offset ξ : ℝ) : ℝ :=
  max lo (min hi (slope * ξ + offset))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».satAffine`. -/
theorem satAffine_def (lo hi slope offset ξ : ℝ) :
    satAffine lo hi slope offset ξ = max lo (min hi (slope * ξ + offset)) := rfl

/-- On the unsaturated interval $\mathrm{slope} \cdot \xi + \mathrm{offset} \in
[\mathrm{lo}, \mathrm{hi}]$, `Papers.«arxiv-2311.06087».satAffine` reduces to the affine expression.
-/
theorem satAffine_eq_of_mem_Icc {lo hi slope offset ξ : ℝ}
    (h : slope * ξ + offset ∈ Set.Icc lo hi) :
    satAffine lo hi slope offset ξ = slope * ξ + offset := by
  rw [satAffine_def, min_eq_right h.2, max_eq_right h.1]

/-- For $\mathrm{lo} \le \mathrm{hi}$, `Papers.«arxiv-2311.06087».satAffine` always takes values in
$[\mathrm{lo}, \mathrm{hi}]$. -/
theorem satAffine_mem_Icc {lo hi slope offset : ℝ} (hle : lo ≤ hi) (ξ : ℝ) :
    satAffine lo hi slope offset ξ ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

/-- Inside the open unsaturated regime
$\mathrm{slope} \cdot \xi + \mathrm{offset} \in (\mathrm{lo}, \mathrm{hi})$,
`Papers.«arxiv-2311.06087».satAffine` is differentiable with derivative `slope`. -/
theorem hasDerivAt_satAffine_of_mem_Ioo {lo hi slope offset ξ : ℝ}
    (h : slope * ξ + offset ∈ Set.Ioo lo hi) :
    HasDerivAt (satAffine lo hi slope offset) slope ξ := by
  have hcont : Continuous (fun r : ℝ ↦ slope * r + offset) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hev : satAffine lo hi slope offset =ᶠ[𝓝 ξ] fun r ↦ slope * r + offset := by
    filter_upwards [(isOpen_Ioo.preimage hcont).mem_nhds h] with r hr
    exact satAffine_eq_of_mem_Icc ⟨hr.1.le, hr.2.le⟩
  exact (((hasDerivAt_id ξ).const_mul slope).add_const offset
    |>.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Outer saturated affine frequency-modulation law
$\bar{\Phi}(\xi) = \max(\Phi_1, \min(\Phi_2, k_2 \xi + k_1))$. -/
def designPhiBar (Φ₁ Φ₂ k₁ k₂ ξ : ℝ) : ℝ :=
  satAffine Φ₁ Φ₂ k₂ k₁ ξ

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designPhiBar`. -/
theorem designPhiBar_def (Φ₁ Φ₂ k₁ k₂ ξ : ℝ) :
    designPhiBar Φ₁ Φ₂ k₁ k₂ ξ = max Φ₁ (min Φ₂ (k₂ * ξ + k₁)) := rfl

/-- Outer saturated affine amplitude-modulation law
$\bar{F}(\xi) = \max(F_1, \min(F_2, k_4 \xi + k_3))$. -/
def designFBar (F₁ F₂ k₃ k₄ ξ : ℝ) : ℝ :=
  satAffine F₁ F₂ k₄ k₃ ξ

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designFBar`. -/
theorem designFBar_def (F₁ F₂ k₃ k₄ ξ : ℝ) :
    designFBar F₁ F₂ k₃ k₄ ξ = max F₁ (min F₂ (k₄ * ξ + k₃)) := rfl

/-- Composed frequency-modulation function $\Phi(\bar{y}) = (\bar{\Phi} \circ \varphi)(\bar{y})$
(`\eqref{eq:modulation}`). -/
noncomputable def designPhi (C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar : ℝ) : ℝ :=
  designPhiBar Φ₁ Φ₂ k₁ k₂ (hillPD C₅₀ γ yBar)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designPhi`. -/
theorem designPhi_def (C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar : ℝ) :
    designPhi C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar =
      max Φ₁ (min Φ₂ (k₂ * hillPD C₅₀ γ yBar + k₁)) := rfl

/-- Composed amplitude-modulation function $F(\bar{y}) = (\bar{F} \circ \varphi)(\bar{y})$
(`\eqref{eq:modulation}`). -/
noncomputable def designF (C₅₀ γ F₁ F₂ k₃ k₄ yBar : ℝ) : ℝ :=
  designFBar F₁ F₂ k₃ k₄ (hillPD C₅₀ γ yBar)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designF`. -/
theorem designF_def (C₅₀ γ F₁ F₂ k₃ k₄ yBar : ℝ) :
    designF C₅₀ γ F₁ F₂ k₃ k₄ yBar =
      max F₁ (min F₂ (k₄ * hillPD C₅₀ γ yBar + k₃)) := rfl

/-- Chain-rule slope formula $\Phi'(\bar{y}_0) = k_2 \varphi'(\bar{y}_0)$
(`\eqref{eq:F_prime_Phi_prime}`) in the open unsaturated regime. -/
theorem hasDerivAt_designPhi_of_mem_Ioo {C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar₀ : ℝ}
    (hC : 0 < C₅₀) (hy : 0 < yBar₀)
    (h : k₂ * hillPD C₅₀ γ yBar₀ + k₁ ∈ Set.Ioo Φ₁ Φ₂) :
    HasDerivAt (designPhi C₅₀ γ Φ₁ Φ₂ k₁ k₂)
      (k₂ * hillPDDeriv C₅₀ γ yBar₀) yBar₀ :=
  (hasDerivAt_satAffine_of_mem_Ioo h).comp yBar₀ (hasDerivAt_hillPD hC hy)

/-- Chain-rule slope formula $F'(\bar{y}_0) = k_4 \varphi'(\bar{y}_0)$
(`\eqref{eq:F_prime_Phi_prime}`) in the open unsaturated regime. -/
theorem hasDerivAt_designF_of_mem_Ioo {C₅₀ γ F₁ F₂ k₃ k₄ yBar₀ : ℝ}
    (hC : 0 < C₅₀) (hy : 0 < yBar₀)
    (h : k₄ * hillPD C₅₀ γ yBar₀ + k₃ ∈ Set.Ioo F₁ F₂) :
    HasDerivAt (designF C₅₀ γ F₁ F₂ k₃ k₄)
      (k₄ * hillPDDeriv C₅₀ γ yBar₀) yBar₀ :=
  (hasDerivAt_satAffine_of_mem_Ioo h).comp yBar₀ (hasDerivAt_hillPD hC hy)

/-- Global non-saturation of `Papers.«arxiv-2311.06087».designPhi` on $[0, \infty)$ when $k_2 \le 0$
and the
affine image of $[0, 100]$ lies inside $[\Phi_1, \Phi_2]$ (Section VI, line 425). -/
theorem designPhi_eq_affine_of_bounds {C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar : ℝ}
    (hC : 0 < C₅₀) (hy : 0 ≤ yBar) (hk₂ : k₂ ≤ 0)
    (hlo : Φ₁ ≤ k₂ * 100 + k₁) (hhi : k₁ ≤ Φ₂) :
    designPhi C₅₀ γ Φ₁ Φ₂ k₁ k₂ yBar = k₂ * hillPD C₅₀ γ yBar + k₁ := by
  have hpos := hillPD_pos (γ := γ) hC hy
  have hle := hillPD_le_hundred (γ := γ) hC hy
  refine satAffine_eq_of_mem_Icc ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Global non-saturation of `Papers.«arxiv-2311.06087».designF` on $[0, \infty)$ when $k_4 \ge 0$
and the affine
image of $[0, 100]$ lies inside $[F_1, F_2]$ (Section VI, line 425). -/
theorem designF_eq_affine_of_bounds {C₅₀ γ F₁ F₂ k₃ k₄ yBar : ℝ}
    (hC : 0 < C₅₀) (hy : 0 ≤ yBar) (hk₄ : 0 ≤ k₄)
    (hlo : F₁ ≤ k₃) (hhi : k₄ * 100 + k₃ ≤ F₂) :
    designF C₅₀ γ F₁ F₂ k₃ k₄ yBar = k₄ * hillPD C₅₀ γ yBar + k₃ := by
  have hpos := hillPD_pos (γ := γ) hC hy
  have hle := hillPD_le_hundred (γ := γ) hC hy
  refine satAffine_eq_of_mem_Icc ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Admissibility (`Papers.«arxiv-2311.06087».IsAdmissibleModulation`) of the synthesized modulation
pair
`(designPhi, designF)` whenever $k_2 \le 0 \le k_4$. -/
theorem isAdmissibleModulation_design {C₅₀ γ Φ₁ Φ₂ F₁ F₂ k₁ k₂ k₃ k₄ : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hΦ₁ : 0 < Φ₁) (hΦ : Φ₁ ≤ Φ₂)
    (hF₁ : 0 < F₁) (hF : F₁ ≤ F₂) (hk₂ : k₂ ≤ 0) (hk₄ : 0 ≤ k₄) :
    IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂
      (designPhi C₅₀ γ Φ₁ Φ₂ k₁ k₂) (designF C₅₀ γ F₁ F₂ k₃ k₄) :=
  isAdmissibleModulation_saturated_hillPD hC hγ hΦ₁ hΦ hF₁ hF hk₂ hk₄

end SaturatedAffineModulation

/-! ### 2. Controller gain and offset synthesis for Control Problem 1 -/

section ControllerSynthesis

/-- Synthesized outer frequency-modulation slope $k_2 = d_\Phi / \varphi'(\bar{y}_0)$ matching a
desired closed-loop slope $d_\Phi = \Phi'(\bar{y}_0)$. -/
noncomputable def designGainK2 (C₅₀ γ yBar₀ dPhi : ℝ) : ℝ :=
  dPhi / hillPDDeriv C₅₀ γ yBar₀

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designGainK2`. -/
theorem designGainK2_def (C₅₀ γ yBar₀ dPhi : ℝ) :
    designGainK2 C₅₀ γ yBar₀ dPhi = dPhi / hillPDDeriv C₅₀ γ yBar₀ := rfl

/-- Synthesized outer amplitude-modulation slope $k_4 = d_F / \varphi'(\bar{y}_0)$ matching a
desired closed-loop slope $d_F = F'(\bar{y}_0)$. -/
noncomputable def designGainK4 (C₅₀ γ yBar₀ dF : ℝ) : ℝ :=
  dF / hillPDDeriv C₅₀ γ yBar₀

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designGainK4`. -/
theorem designGainK4_def (C₅₀ γ yBar₀ dF : ℝ) :
    designGainK4 C₅₀ γ yBar₀ dF = dF / hillPDDeriv C₅₀ γ yBar₀ := rfl

/-- Synthesized frequency-modulation offset $k_1 = T - k_2 \varphi(\bar{y}_0)$ matching the
target 1-cycle period $\Phi(\bar{y}_0) = T$. -/
noncomputable def designOffsetK1 (C₅₀ γ T yBar₀ dPhi : ℝ) : ℝ :=
  T - designGainK2 C₅₀ γ yBar₀ dPhi * hillPD C₅₀ γ yBar₀

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designOffsetK1`. -/
theorem designOffsetK1_def (C₅₀ γ T yBar₀ dPhi : ℝ) :
    designOffsetK1 C₅₀ γ T yBar₀ dPhi =
      T - designGainK2 C₅₀ γ yBar₀ dPhi * hillPD C₅₀ γ yBar₀ := rfl

/-- Synthesized amplitude-modulation offset $k_3 = \lambda - k_4 \varphi(\bar{y}_0)$ matching the
target 1-cycle bolus dose $F(\bar{y}_0) = \lambda$. -/
noncomputable def designOffsetK3 (C₅₀ γ lam yBar₀ dF : ℝ) : ℝ :=
  lam - designGainK4 C₅₀ γ yBar₀ dF * hillPD C₅₀ γ yBar₀

/-- Definitional expansion of `Papers.«arxiv-2311.06087».designOffsetK3`. -/
theorem designOffsetK3_def (C₅₀ γ lam yBar₀ dF : ℝ) :
    designOffsetK3 C₅₀ γ lam yBar₀ dF =
      lam - designGainK4 C₅₀ γ yBar₀ dF * hillPD C₅₀ γ yBar₀ := rfl

/-- Because $\varphi'(\bar{y}_0) < 0$, any nonnegative target period sensitivity $d_\Phi \ge 0$
produces a nonpositive outer slope $k_2 \le 0$. -/
theorem designGainK2_nonpos {C₅₀ γ yBar₀ dPhi : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 < yBar₀) (hdPhi : 0 ≤ dPhi) :
    designGainK2 C₅₀ γ yBar₀ dPhi ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos hdPhi (hillPDDeriv_neg hC hγ hy).le

/-- Because $\varphi'(\bar{y}_0) < 0$, any nonpositive target dose sensitivity $d_F \le 0$
produces a nonnegative outer slope $k_4 \ge 0$. -/
theorem designGainK4_nonneg {C₅₀ γ yBar₀ dF : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 < yBar₀) (hdF : dF ≤ 0) :
    0 ≤ designGainK4 C₅₀ γ yBar₀ dF := by
  rw [designGainK4, ← neg_div_neg_eq]
  exact div_nonneg (neg_nonneg.mpr hdF) (neg_nonneg.mpr (hillPDDeriv_neg hC hγ hy).le)

/-- Evaluation identity $\Phi(\bar{y}_0) = T$ for the synthesized frequency-modulation
controller whenever $T \in [\Phi_1, \Phi_2]$. -/
theorem designPhi_synthesized_apply {C₅₀ γ Φ₁ Φ₂ T yBar₀ dPhi : ℝ}
    (hT : T ∈ Set.Icc Φ₁ Φ₂) :
    designPhi C₅₀ γ Φ₁ Φ₂ (designOffsetK1 C₅₀ γ T yBar₀ dPhi)
      (designGainK2 C₅₀ γ yBar₀ dPhi) yBar₀ = T := by
  have haff : designGainK2 C₅₀ γ yBar₀ dPhi * hillPD C₅₀ γ yBar₀ +
      designOffsetK1 C₅₀ γ T yBar₀ dPhi = T := by
    rw [designOffsetK1_def]; ring
  rw [designPhi_def, ← satAffine_def, satAffine_eq_of_mem_Icc (by rwa [haff]), haff]

/-- Evaluation identity $F(\bar{y}_0) = \lambda$ for the synthesized amplitude-modulation
controller whenever $\lambda \in [F_1, F_2]$. -/
theorem designF_synthesized_apply {C₅₀ γ F₁ F₂ lam yBar₀ dF : ℝ}
    (hlam : lam ∈ Set.Icc F₁ F₂) :
    designF C₅₀ γ F₁ F₂ (designOffsetK3 C₅₀ γ lam yBar₀ dF)
      (designGainK4 C₅₀ γ yBar₀ dF) yBar₀ = lam := by
  have haff : designGainK4 C₅₀ γ yBar₀ dF * hillPD C₅₀ γ yBar₀ +
      designOffsetK3 C₅₀ γ lam yBar₀ dF = lam := by
    rw [designOffsetK3_def]; ring
  rw [designF_def, ← satAffine_def, satAffine_eq_of_mem_Icc (by rwa [haff]), haff]

/-- Derivative identity $\Phi'(\bar{y}_0) = d_\Phi$ for the synthesized frequency-modulation
controller whenever $T \in (\Phi_1, \Phi_2)$. -/
theorem hasDerivAt_designPhi_synthesized {C₅₀ γ Φ₁ Φ₂ T yBar₀ dPhi : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 < yBar₀) (hT : T ∈ Set.Ioo Φ₁ Φ₂) :
    HasDerivAt
      (designPhi C₅₀ γ Φ₁ Φ₂ (designOffsetK1 C₅₀ γ T yBar₀ dPhi)
        (designGainK2 C₅₀ γ yBar₀ dPhi))
      dPhi yBar₀ := by
  have haff : designGainK2 C₅₀ γ yBar₀ dPhi * hillPD C₅₀ γ yBar₀ +
      designOffsetK1 C₅₀ γ T yBar₀ dPhi = T := by
    rw [designOffsetK1_def]; ring
  have hderiv : designGainK2 C₅₀ γ yBar₀ dPhi * hillPDDeriv C₅₀ γ yBar₀ = dPhi := by
    rw [designGainK2_def, div_mul_cancel₀ _ (hillPDDeriv_neg hC hγ hy).ne]
  exact (hasDerivAt_designPhi_of_mem_Ioo hC hy (by rwa [haff])).congr_deriv hderiv

/-- Derivative identity $F'(\bar{y}_0) = d_F$ for the synthesized amplitude-modulation
controller whenever $\lambda \in (F_1, F_2)$. -/
theorem hasDerivAt_designF_synthesized {C₅₀ γ F₁ F₂ lam yBar₀ dF : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 < yBar₀) (hlam : lam ∈ Set.Ioo F₁ F₂) :
    HasDerivAt
      (designF C₅₀ γ F₁ F₂ (designOffsetK3 C₅₀ γ lam yBar₀ dF)
        (designGainK4 C₅₀ γ yBar₀ dF))
      dF yBar₀ := by
  have haff : designGainK4 C₅₀ γ yBar₀ dF * hillPD C₅₀ γ yBar₀ +
      designOffsetK3 C₅₀ γ lam yBar₀ dF = lam := by
    rw [designOffsetK3_def]; ring
  have hderiv : designGainK4 C₅₀ γ yBar₀ dF * hillPDDeriv C₅₀ γ yBar₀ = dF := by
    rw [designGainK4_def, div_mul_cancel₀ _ (hillPDDeriv_neg hC hγ hy).ne]
  exact (hasDerivAt_designF_of_mem_Ioo hC hy (by rwa [haff])).congr_deriv hderiv

/-- Controller synthesis theorem (`Section VI`, Control Problem 1): for any positive cascaded
PK/PD plant, positive target cycle $(\lambda, T)$ strictly inside the actuator limits
$(F_1, F_2) \times (\Phi_1, \Phi_2)$, and stabilizing slopes $d_F \le 0 \le d_\Phi$ for which
the return-map Jacobian $Q'(X) = e^{T A} + K C$ is Schur stable, the synthesized saturated
piecewise-affine controller solves Control Problem 1
(`Papers.«arxiv-2311.06087».SolvesControlProblem1`). -/
theorem solvesControlProblem1_synthesized
    {C₅₀ γ a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ lam T dF dPhi : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hΦ₁ : 0 < Φ₁) (hT_Ioo : T ∈ Set.Ioo Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hlam_Ioo : lam ∈ Set.Ioo F₁ F₂)
    (hdF : dF ≤ 0) (hdPhi : 0 ≤ dPhi)
    (hSchur :
      (returnJacobian (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput
        (oneCycleFixedPoint (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput lam T)
        T dF dPhi).IsSchurStable) :
    let A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
    let yBar₀ := dotProduct cascadeOutput (oneCycleFixedPoint A cascadeInput lam T)
    SolvesControlProblem1 A cascadeInput cascadeOutput Φ₁ Φ₂ F₁ F₂ lam T
      (designPhi C₅₀ γ Φ₁ Φ₂ (designOffsetK1 C₅₀ γ T yBar₀ dPhi)
        (designGainK2 C₅₀ γ yBar₀ dPhi))
      (designF C₅₀ γ F₁ F₂ (designOffsetK3 C₅₀ γ lam yBar₀ dF)
        (designGainK4 C₅₀ γ yBar₀ dF)) := by
  intro A yBar₀
  have hT_pos : 0 < T := hΦ₁.trans hT_Ioo.1
  have hlam_pos : 0 < lam := hF₁.trans hlam_Ioo.1
  have hyBar₀_pos : 0 < yBar₀ := by
    dsimp only [yBar₀, A]
    rw [dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump_cascade lam ha₁ ha₂ ha₃ hT_pos,
      oneCyclePostJump_def, dotProduct_smul, smul_eq_mul]
    have hxi : 0 < xiProfile (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput T 0 :=
      xiProfile_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT_pos le_rfl
    rw [xiProfile_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hxi
    exact mul_pos hlam_pos hxi
  have hMod : IsAdmissibleModulation Φ₁ Φ₂ F₁ F₂
      (designPhi C₅₀ γ Φ₁ Φ₂ (designOffsetK1 C₅₀ γ T yBar₀ dPhi)
        (designGainK2 C₅₀ γ yBar₀ dPhi))
      (designF C₅₀ γ F₁ F₂ (designOffsetK3 C₅₀ γ lam yBar₀ dF)
        (designGainK4 C₅₀ γ yBar₀ dF)) :=
    isAdmissibleModulation_design hC hγ hΦ₁ (hT_Ioo.1.le.trans hT_Ioo.2.le)
      hF₁ (hlam_Ioo.1.le.trans hlam_Ioo.2.le)
      (designGainK2_nonpos hC hγ hyBar₀_pos hdPhi)
      (designGainK4_nonneg hC hγ hyBar₀_pos hdF)
  exact solvesControlProblem1_of_isSchurStable hMod
    (isUnit_one_sub_exp_cascadeMatrix ha₁ ha₂ ha₃ hT_pos)
    (designPhi_synthesized_apply ⟨hT_Ioo.1.le, hT_Ioo.2.le⟩)
    (designF_synthesized_apply ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩)
    (hasDerivAt_designF_synthesized hC hγ hyBar₀_pos hlam_Ioo)
    (hasDerivAt_designPhi_synthesized hC hγ hyBar₀_pos hT_Ioo)
    hSchur

end ControllerSynthesis

/-! ### 3. Weighted row-sum Schur stability criterion -/

section WeightedSchurCriterion

/-- If there exist strictly positive weights $w_0, w_1, w_2 > 0$ such that every row of a
$3 \times 3$ real matrix $M$ satisfies $\sum_{j=0}^2 |M_{i j}| w_j < w_i$, then every complex
eigenvalue of $M$ lies strictly inside the open unit disk (`Matrix.IsSchurStable`). -/
theorem isSchurStable_of_weighted_row_sum_lt_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, (∑ j : Fin 3, |M i j| * w j) < w i) :
    M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro z v hv heig
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i ↦ ‖v i‖ / w i) Finset.univ_nonempty
  have hv_ne : ∃ j : Fin 3, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨j₀, hj₀⟩ := hv_ne
  have hratio_pos : 0 < ‖v i₀‖ / w i₀ :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj₀) (hw j₀)) (hi₀ j₀ (Finset.mem_univ j₀))
  have hvi₀_pos : 0 < ‖v i₀‖ := (div_pos_iff_of_pos_right (hw i₀)).mp hratio_pos
  have heig_i₀ : ∑ j : Fin 3, ((M i₀ j : ℝ) : ℂ) * v j = z * v i₀ := by
    have h := congr_fun heig i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hv_le : ∀ j : Fin 3, ‖v j‖ ≤ w j * (‖v i₀‖ / w i₀) := fun j ↦ by
    have h := (div_le_iff₀ (hw j)).mp (hi₀ j (Finset.mem_univ j))
    linarith [show (‖v i₀‖ / w i₀) * w j = w j * (‖v i₀‖ / w i₀) by ring]
  have hnorm_sum : ‖z‖ * ‖v i₀‖ ≤ (∑ j : Fin 3, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) := by
    calc
      ‖z‖ * ‖v i₀‖ = ‖z * v i₀‖ := (norm_mul z (v i₀)).symm
      _ = ‖∑ j : Fin 3, ((M i₀ j : ℝ) : ℂ) * v j‖ := by rw [heig_i₀]
      _ ≤ ∑ j : Fin 3, ‖((M i₀ j : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, |M i₀ j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin 3, |M i₀ j| * (w j * (‖v i₀‖ / w i₀)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hstrict : (∑ j : Fin 3, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) < ‖v i₀‖ := by
    calc
      (∑ j : Fin 3, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) <
          w i₀ * (‖v i₀‖ / w i₀) := mul_lt_mul_of_pos_right (hrow i₀) hratio_pos
      _ = ‖v i₀‖ := mul_div_cancel₀ _ (hw i₀).ne'
  have hmul_lt : ‖z‖ * ‖v i₀‖ < 1 * ‖v i₀‖ := by
    rw [one_mul]
    exact lt_of_le_of_lt hnorm_sum hstrict
  exact lt_of_mul_lt_mul_right hmul_lt hvi₀_pos.le

end WeightedSchurCriterion

/-! ### 4. Neuromuscular blockade (NMB) atracurium benchmark certification -/

section NMBBenchmark

/-- First-compartment rate multiplier $v_1 = 1$ of the atracurium PK model (`Section II`). -/
def nmbV₁ : ℝ := 1
/-- Second-compartment rate multiplier $v_2 = 4$ of the atracurium PK model (`Section II`). -/
def nmbV₂ : ℝ := 4
/-- Third-compartment rate multiplier $v_3 = 10$ of the atracurium PK model (`Section II`). -/
def nmbV₃ : ℝ := 10
/-- Half-maximal effective concentration $C_{50} = 3.2425\ \mu\mathrm{g\,ml}^{-1}$ (`Section II`).
-/
def nmbC50 : ℝ := 3.2425
/-- Mean population PK parameter $\alpha_0 = 0.0374$ (`Section VI`, line 351). -/
def nmbAlpha₀ : ℝ := 0.0374
/-- Mean population PD Hill exponent $\gamma_0 = 2.6677$ (`Section VI`, line 351). -/
def nmbGamma₀ : ℝ := 2.6677
/-- Clinical lower neuromuscular response threshold $y_{\min} = 2\%$ (`Section II`, line 110). -/
def nmbYMin : ℝ := 2
/-- Clinical upper neuromuscular response threshold $y_{\max} = 10\%$ (`Section II`, line 110). -/
def nmbYMax : ℝ := 10
/-- Target maintenance bolus dose $\lambda = 300\ \mu\mathrm{g\,kg}^{-1}$ (`Section VI`, line 355).
-/
def nmbTargetLam : ℝ := 300
/-- Target inter-dose interval $T = 20\ \mathrm{min}$ (`Section VI`, line 355). -/
def nmbTargetT : ℝ := 20
/-- Target amplitude-modulation slope $F'(\bar{y}_0) = -0.15$ (`\eqref{eq:F_Phi_fixed_point}`). -/
def nmbTargetDF : ℝ := -0.15
/-- Target frequency-modulation slope $\Phi'(\bar{y}_0) = 0.29$ (`\eqref{eq:F_Phi_fixed_point}`).
-/
def nmbTargetDPhi : ℝ := 0.29

/-- State-space PK matrix $A(\alpha, g_1)$ of the three-compartment atracurium model with
$a_i = v_i \alpha$ and $g_2 = v_1 v_2 v_3 \alpha^3 / g_1$. -/
noncomputable def nmbMatrix (α g₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cascadeMatrix (nmbV₁ * α) (nmbV₂ * α) (nmbV₃ * α) g₁
    (nmbV₁ * nmbV₂ * nmbV₃ * α ^ 3 / g₁)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».nmbMatrix`. -/
theorem nmbMatrix_def (α g₁ : ℝ) :
    nmbMatrix α g₁ =
      cascadeMatrix (nmbV₁ * α) (nmbV₂ * α) (nmbV₃ * α) g₁
        (nmbV₁ * nmbV₂ * nmbV₃ * α ^ 3 / g₁) := rfl

/-- For $\alpha > 0$ and $g_1 > 0$, `Papers.«arxiv-2311.06087».nmbMatrix` is Metzler. -/
theorem nmbMatrix_isMetzler {α g₁ : ℝ} (hα : 0 < α) (hg₁ : 0 < g₁) :
    (nmbMatrix α g₁).IsMetzler :=
  isMetzler_cascadeMatrix hg₁.le (by
    rw [nmbV₁, nmbV₂, nmbV₃]
    positivity)

/-- For $\alpha > 0$, `Papers.«arxiv-2311.06087».nmbMatrix` is Hurwitz stable. -/
theorem nmbMatrix_isHurwitzStable {α g₁ : ℝ} (hα : 0 < α) :
    (nmbMatrix α g₁).IsHurwitzStable :=
  isHurwitzStable_cascadeMatrix
    (by rw [nmbV₁]; positivity)
    (by rw [nmbV₂]; positivity)
    (by rw [nmbV₃]; positivity)

/-- For $\alpha > 0$ and $g_1 \ne 0$, the SISO transfer function of
`Papers.«arxiv-2311.06087».nmbMatrix` matches
`Papers.«arxiv-2311.06087».pkTransferFun` away from its poles. -/
theorem nmbMatrix_sisoTransferFun_eq_pkTransferFun {α g₁ s : ℝ} (hg₁ : g₁ ≠ 0)
    (hs₁ : s + nmbV₁ * α ≠ 0) (hs₂ : s + nmbV₂ * α ≠ 0) (hs₃ : s + nmbV₃ * α ≠ 0) :
    Matrix.sisoTransferFun (nmbMatrix α g₁) cascadeInput cascadeOutput s =
      pkTransferFun nmbV₁ nmbV₂ nmbV₃ α s :=
  sisoTransferFun_cascadeMatrix_eq_pkTransferFun rfl rfl rfl
    (mul_div_cancel₀ _ hg₁) hs₁ hs₂ hs₃

private lemma exp_neg_nmb_a1T_bounds :
    (47331 / 100000 : ℝ) ≤ Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) ∧
      Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) ≤ (47332 / 100000 : ℝ) := by
  have harg : -(nmbV₁ * nmbAlpha₀) * nmbTargetT = -(748 / 1000 : ℝ) := by
    rw [nmbV₁, nmbAlpha₀, nmbTargetT]; norm_num
  rw [harg, Real.exp_neg]
  have hlow_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 748 / 1000) 7
  have hup_sum := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 748 / 1000)
    (by norm_num : (748 / 1000 : ℝ) ≤ 1) (n := 7) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    at hlow_sum hup_sum
  norm_num at hlow_sum hup_sum
  refine ⟨?_, ?_⟩
  · rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  · exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma exp_neg_nmb_a2T_bounds :
    (5018 / 100000 : ℝ) ≤ Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) ∧
      Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) ≤ (502 / 10000 : ℝ) := by
  have heq : -(nmbV₂ * nmbAlpha₀) * nmbTargetT =
      (4 : ℕ) * (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) := by
    rw [nmbV₁, nmbV₂, nmbAlpha₀, nmbTargetT]; norm_num
  rw [heq, Real.exp_nat_mul]
  obtain ⟨hlo, hhi⟩ := exp_neg_nmb_a1T_bounds
  have h4_lo := pow_le_pow_left₀ (by norm_num) hlo 4
  have h4_hi := pow_le_pow_left₀ (Real.exp_nonneg _) hhi 4
  rw [nmbV₁, nmbAlpha₀, nmbTargetT] at h4_lo h4_hi ⊢
  norm_num at h4_lo h4_hi ⊢
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_nmb_a3T_bounds :
    (56 / 100000 : ℝ) ≤ Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT) ∧
      Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT) ≤ (57 / 100000 : ℝ) := by
  have heq : -(nmbV₃ * nmbAlpha₀) * nmbTargetT =
      (10 : ℕ) * (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) := by
    rw [nmbV₁, nmbV₃, nmbAlpha₀, nmbTargetT]; norm_num
  rw [heq, Real.exp_nat_mul]
  obtain ⟨hlo, hhi⟩ := exp_neg_nmb_a1T_bounds
  have h10_lo := pow_le_pow_left₀ (by norm_num) hlo 10
  have h10_hi := pow_le_pow_left₀ (Real.exp_nonneg _) hhi 10
  norm_num at h10_lo h10_hi ⊢
  exact ⟨by linarith, by linarith⟩

private lemma nmb_exp_entries_bounds :
    let E := NormedSpace.exp (nmbTargetT • nmbMatrix nmbAlpha₀ nmbAlpha₀)
    ((47331 / 100000 : ℝ) ≤ E 0 0 ∧ E 0 0 ≤ (47332 / 100000 : ℝ)) ∧
    ((5018 / 100000 : ℝ) ≤ E 1 1 ∧ E 1 1 ≤ (502 / 10000 : ℝ)) ∧
    ((56 / 100000 : ℝ) ≤ E 2 2 ∧ E 2 2 ≤ (57 / 100000 : ℝ)) ∧
    ((14103 / 100000 : ℝ) ≤ E 1 0 ∧ E 1 0 ≤ (14105 / 100000 : ℝ)) ∧
    ((1236 / 100000 : ℝ) ≤ E 2 1 ∧ E 2 1 ≤ (1238 / 100000 : ℝ)) ∧
    ((2206 / 100000 : ℝ) ≤ E 2 0 ∧ E 2 0 ≤ (2208 / 100000 : ℝ)) := by
  intro E
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_nmb_a1T_bounds
  obtain ⟨he2_lo, he2_hi⟩ := exp_neg_nmb_a2T_bounds
  obtain ⟨he3_lo, he3_hi⟩ := exp_neg_nmb_a3T_bounds
  have h12 : nmbV₁ * nmbAlpha₀ ≠ nmbV₂ * nmbAlpha₀ := by rw [nmbV₁, nmbV₂, nmbAlpha₀]; norm_num
  have h23 : nmbV₂ * nmbAlpha₀ ≠ nmbV₃ * nmbAlpha₀ := by rw [nmbV₂, nmbV₃, nmbAlpha₀]; norm_num
  have h13 : nmbV₁ * nmbAlpha₀ ≠ nmbV₃ * nmbAlpha₀ := by rw [nmbV₁, nmbV₃, nmbAlpha₀]; norm_num
  have hE00 : E 0 0 = Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) := by
    dsimp only [E, nmbMatrix]; rw [exp_cascadeMatrix_zero_zero]
  have hE11 : E 1 1 = Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) := by
    dsimp only [E, nmbMatrix]; rw [exp_cascadeMatrix_one_one]
  have hE22 : E 2 2 = Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT) := by
    dsimp only [E, nmbMatrix]; rw [exp_cascadeMatrix_two_two]
  have hE10 : E 1 0 = (1 / 3 : ℝ) *
      (Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) -
        Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) := by
    dsimp only [E, nmbMatrix]
    rw [exp_cascadeMatrix_one_zero h12 nmbTargetT, nmbV₁, nmbV₂, nmbAlpha₀]
    ring
  have hE21 : E 2 1 = (187 / 750 : ℝ) *
      (Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) -
        Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) := by
    dsimp only [E, nmbMatrix]
    rw [exp_cascadeMatrix_two_one h23 nmbTargetT, nmbV₁, nmbV₂, nmbV₃, nmbAlpha₀]
    ring
  have hE20 : E 2 0 = (187 / 3375 : ℝ) *
      (Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) -
        (3 / 2 : ℝ) * Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) +
        (1 / 2 : ℝ) * Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) := by
    dsimp only [E, nmbMatrix]
    rw [exp_cascadeMatrix_two_zero h12 h23 h13 nmbTargetT, nmbV₁, nmbV₂, nmbV₃, nmbAlpha₀]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Certified rational enclosure $X_0 \in [269.59, 269.61]$ for the first compartment of the
atracurium benchmark 1-cycle fixed point (`\eqref{eq:X}`, reported as $269.5974$). -/
theorem nmb_fixedPoint_zero_bounds :
    oneCycleFixedPoint (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput nmbTargetLam nmbTargetT 0 ∈
      Set.Icc (26959 / 100 : ℝ) (26961 / 100 : ℝ) := by
  have h0 : oneCycleFixedPoint (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput
      nmbTargetLam nmbTargetT 0 =
      nmbTargetLam * Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT) /
        (1 - Real.exp (-(nmbV₁ * nmbAlpha₀) * nmbTargetT)) :=
    oneCycleFixedPoint_cascade_zero nmbTargetLam
      (by rw [nmbV₁, nmbAlpha₀]; norm_num)
      (by rw [nmbV₂, nmbAlpha₀]; norm_num)
      (by rw [nmbV₃, nmbAlpha₀]; norm_num)
      (by rw [nmbTargetT]; norm_num)
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_nmb_a1T_bounds
  rw [h0, nmbTargetLam, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- Certified rational enclosure $X_1 \in [84.57, 84.59]$ for the second compartment of the
atracurium benchmark 1-cycle fixed point (`\eqref{eq:X}`, reported as $84.5819$). -/
theorem nmb_fixedPoint_one_bounds :
    oneCycleFixedPoint (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput nmbTargetLam nmbTargetT 1 ∈
      Set.Icc (8457 / 100 : ℝ) (8459 / 100 : ℝ) := by
  set A := nmbMatrix nmbAlpha₀ nmbAlpha₀
  set E := NormedSpace.exp (nmbTargetT • A)
  set X := oneCycleFixedPoint A cascadeInput nmbTargetLam nmbTargetT
  have ha₁ : 0 < nmbV₁ * nmbAlpha₀ := by rw [nmbV₁, nmbAlpha₀]; norm_num
  have ha₂ : 0 < nmbV₂ * nmbAlpha₀ := by rw [nmbV₂, nmbAlpha₀]; norm_num
  have ha₃ : 0 < nmbV₃ * nmbAlpha₀ := by rw [nmbV₃, nmbAlpha₀]; norm_num
  have hT : 0 < nmbTargetT := by rw [nmbTargetT]; norm_num
  have hfix : X = E *ᵥ (X + nmbTargetLam • cascadeInput) :=
    (eq_oneCycleFixedPoint_cascade_iff cascadeInput nmbTargetLam ha₁ ha₂ ha₃ hT X).mpr rfl
  have h1 := congr_fun hfix 1
  simp only [E, A, nmbMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    exp_cascadeMatrix_one_one, exp_cascadeMatrix_one_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cascadeInput_zero, cascadeInput_one, cascadeInput_two, mul_one, mul_zero,
    add_zero, zero_mul] at h1
  obtain ⟨_, ⟨he2_lo, he2_hi⟩, _, ⟨hE10_lo, hE10_hi⟩, _, _⟩ := nmb_exp_entries_bounds
  dsimp only [nmbMatrix] at he2_lo he2_hi
  rw [exp_cascadeMatrix_one_one] at he2_lo he2_hi
  obtain ⟨hX0_lo, hX0_hi⟩ := nmb_fixedPoint_zero_bounds
  have hprod : (1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) * X 1 =
      NormedSpace.exp (nmbTargetT • nmbMatrix nmbAlpha₀ nmbAlpha₀) 1 0 *
        (X 0 + nmbTargetLam) := by
    dsimp only [nmbMatrix]; linarith
  have hprod_lo : (14103 / 100000 : ℝ) * (26959 / 100 + 300) ≤
      (1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) * X 1 := by
    rw [hprod, nmbTargetLam]; nlinarith
  have hprod_hi : (1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) * X 1 ≤
      (14105 / 100000 : ℝ) * (26961 / 100 + 300) := by
    rw [hprod, nmbTargetLam]; nlinarith
  have hden_pos : 0 < 1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT) := by linarith
  have hX1_eq : X 1 = ((1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) * X 1) /
      (1 - Real.exp (-(nmbV₂ * nmbAlpha₀) * nmbTargetT)) :=
    (mul_div_cancel_left₀ _ hden_pos.ne').symm
  rw [Set.mem_Icc, hX1_eq]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_iff₀ hden_pos]; nlinarith

/-- Certified rational enclosure $X_2 \in [13.61, 13.64]$ for the third-compartment linear
output $\bar{y}_0 = C X$ of the atracurium benchmark 1-cycle fixed point (`\eqref{eq:X}`,
reported as $13.6249$). -/
theorem nmb_fixedPoint_two_bounds :
    oneCycleFixedPoint (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput nmbTargetLam nmbTargetT 2 ∈
      Set.Icc (1361 / 100 : ℝ) (1364 / 100 : ℝ) := by
  set A := nmbMatrix nmbAlpha₀ nmbAlpha₀
  set E := NormedSpace.exp (nmbTargetT • A)
  set X := oneCycleFixedPoint A cascadeInput nmbTargetLam nmbTargetT
  have ha₁ : 0 < nmbV₁ * nmbAlpha₀ := by rw [nmbV₁, nmbAlpha₀]; norm_num
  have ha₂ : 0 < nmbV₂ * nmbAlpha₀ := by rw [nmbV₂, nmbAlpha₀]; norm_num
  have ha₃ : 0 < nmbV₃ * nmbAlpha₀ := by rw [nmbV₃, nmbAlpha₀]; norm_num
  have hT : 0 < nmbTargetT := by rw [nmbTargetT]; norm_num
  have hfix : X = E *ᵥ (X + nmbTargetLam • cascadeInput) :=
    (eq_oneCycleFixedPoint_cascade_iff cascadeInput nmbTargetLam ha₁ ha₂ ha₃ hT X).mpr rfl
  have h2 := congr_fun hfix 2
  simp only [E, A, nmbMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    exp_cascadeMatrix_two_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cascadeInput_zero,
    cascadeInput_one, cascadeInput_two, mul_one, mul_zero, add_zero] at h2
  obtain ⟨_, _, ⟨he3_lo, he3_hi⟩, _, ⟨hE21_lo, hE21_hi⟩, ⟨hE20_lo, hE20_hi⟩⟩ :=
    nmb_exp_entries_bounds
  dsimp only [nmbMatrix] at he3_lo he3_hi
  rw [exp_cascadeMatrix_two_two] at he3_lo he3_hi
  obtain ⟨hX0_lo, hX0_hi⟩ := nmb_fixedPoint_zero_bounds
  obtain ⟨hX1_lo, hX1_hi⟩ := nmb_fixedPoint_one_bounds
  have hprod : (1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) * X 2 =
      NormedSpace.exp (nmbTargetT • nmbMatrix nmbAlpha₀ nmbAlpha₀) 2 0 * (X 0 + nmbTargetLam) +
        NormedSpace.exp (nmbTargetT • nmbMatrix nmbAlpha₀ nmbAlpha₀) 2 1 * X 1 := by
    dsimp only [nmbMatrix]; linarith
  have hprod_lo : (2206 / 100000 : ℝ) * (26959 / 100 + 300) +
      (1236 / 100000 : ℝ) * (8457 / 100) ≤
      (1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) * X 2 := by
    rw [hprod, nmbTargetLam]; nlinarith
  have hprod_hi : (1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) * X 2 ≤
      (2208 / 100000 : ℝ) * (26961 / 100 + 300) +
        (1238 / 100000 : ℝ) * (8459 / 100) := by
    rw [hprod, nmbTargetLam]; nlinarith
  have hden_pos : 0 < 1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT) := by linarith
  have hX2_eq : X 2 = ((1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) * X 2) /
      (1 - Real.exp (-(nmbV₃ * nmbAlpha₀) * nmbTargetT)) :=
    (mul_div_cancel_left₀ _ hden_pos.ne').symm
  rw [Set.mem_Icc, hX2_eq]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_iff₀ hden_pos]; nlinarith

/-- Certified Schur stability (`Matrix.IsSchurStable`) of the closed-loop return-map Jacobian
$Q'(X) = e^{T A} + K C$ on the atracurium NMB benchmark (`Section VI`, line 372). -/
theorem isSchurStable_nmb_returnJacobian :
    (returnJacobian (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput cascadeOutput
      (oneCycleFixedPoint (nmbMatrix nmbAlpha₀ nmbAlpha₀) cascadeInput
        nmbTargetLam nmbTargetT)
      nmbTargetT nmbTargetDF nmbTargetDPhi).IsSchurStable := by
  let A := nmbMatrix nmbAlpha₀ nmbAlpha₀
  let E := NormedSpace.exp (nmbTargetT • A)
  let X := oneCycleFixedPoint A cascadeInput nmbTargetLam nmbTargetT
  let Q := returnJacobian A cascadeInput cascadeOutput X nmbTargetT nmbTargetDF nmbTargetDPhi
  let w : Fin 3 → ℝ := ![15, 7 / 2, 1]
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  obtain ⟨⟨hE00_lo, hE00_hi⟩, ⟨hE11_lo, hE11_hi⟩, ⟨hE22_lo, hE22_hi⟩,
    ⟨hE10_lo, hE10_hi⟩, ⟨hE21_lo, hE21_hi⟩, ⟨hE20_lo, hE20_hi⟩⟩ := nmb_exp_entries_bounds
  obtain ⟨hX0_lo, hX0_hi⟩ := nmb_fixedPoint_zero_bounds
  obtain ⟨hX1_lo, hX1_hi⟩ := nmb_fixedPoint_one_bounds
  obtain ⟨hX2_lo, hX2_hi⟩ := nmb_fixedPoint_two_bounds
  have hE01 : E 0 1 = 0 := exp_cascadeMatrix_zero_one _ _ _ _ _ _
  have hE02 : E 0 2 = 0 := exp_cascadeMatrix_zero_two _ _ _ _ _ _
  have hE12 : E 1 2 = 0 := exp_cascadeMatrix_one_two _ _ _ _ _ _
  have ha₁_val : A 0 0 = -(374 / 10000 : ℝ) := by
    dsimp only [A, nmbMatrix]; rw [cascadeMatrix_zero_zero, nmbV₁, nmbAlpha₀]; norm_num
  have hg₁_val : A 1 0 = (374 / 10000 : ℝ) := by
    dsimp only [A, nmbMatrix]; rw [cascadeMatrix_one_zero, nmbAlpha₀]; norm_num
  have ha₂_val : A 1 1 = -(1496 / 10000 : ℝ) := by
    dsimp only [A, nmbMatrix]; rw [cascadeMatrix_one_one, nmbV₂, nmbAlpha₀]; norm_num
  have hg₂_val : A 2 1 = (559504 / 10000000 : ℝ) := by
    dsimp only [A, nmbMatrix]; rw [cascadeMatrix_two_one, nmbV₁, nmbV₂, nmbV₃, nmbAlpha₀]; norm_num
  have ha₃_val : A 2 2 = -(374 / 1000 : ℝ) := by
    dsimp only [A, nmbMatrix]; rw [cascadeMatrix_two_two, nmbV₃, nmbAlpha₀]; norm_num
  let K := returnGainK A cascadeInput X nmbTargetT nmbTargetDF nmbTargetDPhi
  have hK0 : K 0 = (-15 / 100 : ℝ) * E 0 0 + (29 / 100 : ℝ) * (A 0 0 * X 0) := by
    simp only [K, returnGainK_def, returnGainJ_def, returnGainD_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cascadeInput_zero,
      cascadeInput_one, cascadeInput_two, mul_one, mul_zero, add_zero, cascadeMatrix_zero_one,
      cascadeMatrix_zero_two, A, E, nmbMatrix, nmbTargetDF, nmbTargetDPhi]
    norm_num
  have hK1 : K 1 = (-15 / 100 : ℝ) * E 1 0 + (29 / 100 : ℝ) * (A 1 0 * X 0 + A 1 1 * X 1) := by
    simp only [K, returnGainK_def, returnGainJ_def, returnGainD_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cascadeInput_zero,
      cascadeInput_one, cascadeInput_two, mul_one, mul_zero, add_zero, cascadeMatrix_one_two,
      A, E, nmbMatrix, nmbTargetDF, nmbTargetDPhi]
    norm_num
  have hK2 : K 2 = (-15 / 100 : ℝ) * E 2 0 + (29 / 100 : ℝ) * (A 2 1 * X 1 + A 2 2 * X 2) := by
    simp only [K, returnGainK_def, returnGainJ_def, returnGainD_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cascadeInput_zero,
      cascadeInput_one, cascadeInput_two, mul_one, mul_zero, add_zero,
      cascadeMatrix_two_zero, A, E, nmbMatrix, nmbTargetDF, nmbTargetDPhi]
    norm_num
  rw [ha₁_val] at hK0
  rw [hg₁_val, ha₂_val] at hK1
  rw [hg₂_val, ha₃_val] at hK2
  have hK0_abs : |K 0| ≤ (301 / 100 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hK1_abs : |K 1| ≤ (78 / 100 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hK2_abs : |K 2| ≤ (12 / 100 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ : Q = E + Matrix.vecMulVec K cascadeOutput := returnJacobian_def _ _ _ _ _ _ _
  have hw0 : w 0 = 15 := rfl
  have hw1 : w 1 = 7 / 2 := rfl
  have hw2 : w 2 = 1 := rfl
  change Q.IsSchurStable
  refine isSchurStable_of_weighted_row_sum_lt_one hw fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_three, hQ, Matrix.add_apply,
      Matrix.vecMulVec_apply, cascadeOutput_zero, cascadeOutput_one, cascadeOutput_two,
      mul_zero, add_zero, mul_one, hw0, hw1, hw2]
    rw [hE01, hE02, abs_zero, zero_mul, add_zero, zero_add]
    have hE00_abs : |E 0 0| ≤ (47332 / 100000 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_three, hQ, Matrix.add_apply,
      Matrix.vecMulVec_apply, cascadeOutput_zero, cascadeOutput_one, cascadeOutput_two,
      mul_zero, add_zero, mul_one, hw0, hw1, hw2]
    rw [hE12, zero_add]
    have hE10_abs : |E 1 0| ≤ (14105 / 100000 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE11_abs : |E 1 1| ≤ (502 / 10000 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three, hQ, Matrix.add_apply,
      Matrix.vecMulVec_apply, cascadeOutput_zero, cascadeOutput_one, cascadeOutput_two,
      mul_zero, add_zero, mul_one, hw0, hw1, hw2]
    have hE20_abs : |E 2 0| ≤ (2208 / 100000 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE21_abs : |E 2 1| ≤ (1238 / 100000 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE22K2_abs : |E 2 2 + K 2| ≤ (57 / 100000 + 12 / 100 : ℝ) :=
      (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hK2_abs)
    linarith

/-- Joint non-vacuity and benchmark controller theorem (`Section VI`): on the mean-population
atracurium PK/PD plant $(\alpha_0, \gamma_0) = (0.0374, 2.6677)$ with actuator bounds
$[\Phi_1, \Phi_2] = [10, 40]$ and $[F_1, F_2] = [100, 500]$, the synthesized saturated
piecewise-affine pulse-modulated controller solves Control Problem 1
(`Papers.«arxiv-2311.06087».SolvesControlProblem1`) for $(\lambda, T) = (300, 20)$. -/
theorem nmb_benchmark_solvesControlProblem1 :
    let A := nmbMatrix nmbAlpha₀ nmbAlpha₀
    let X := oneCycleFixedPoint A cascadeInput nmbTargetLam nmbTargetT
    let yBar₀ := dotProduct cascadeOutput X
    SolvesControlProblem1 A cascadeInput cascadeOutput 10 40 100 500
      nmbTargetLam nmbTargetT
      (designPhi nmbC50 nmbGamma₀ 10 40
        (designOffsetK1 nmbC50 nmbGamma₀ nmbTargetT yBar₀ nmbTargetDPhi)
        (designGainK2 nmbC50 nmbGamma₀ yBar₀ nmbTargetDPhi))
      (designF nmbC50 nmbGamma₀ 100 500
        (designOffsetK3 nmbC50 nmbGamma₀ nmbTargetLam yBar₀ nmbTargetDF)
        (designGainK4 nmbC50 nmbGamma₀ yBar₀ nmbTargetDF)) :=
  solvesControlProblem1_synthesized
    (by rw [nmbC50]; norm_num)
    (by rw [nmbGamma₀]; norm_num)
    (by rw [nmbV₁, nmbAlpha₀]; norm_num)
    (by rw [nmbV₂, nmbAlpha₀]; norm_num)
    (by rw [nmbV₃, nmbAlpha₀]; norm_num)
    (by rw [nmbAlpha₀]; norm_num)
    (by rw [nmbV₁, nmbV₂, nmbV₃, nmbAlpha₀]; norm_num)
    (by norm_num)
    (by rw [nmbTargetT]; constructor <;> norm_num)
    (by norm_num)
    (by rw [nmbTargetLam]; constructor <;> norm_num)
    (by rw [nmbTargetDF]; norm_num)
    (by rw [nmbTargetDPhi]; norm_num)
    isSchurStable_nmb_returnJacobian

end NMBBenchmark

end Papers.arxiv_2311_06087

end
