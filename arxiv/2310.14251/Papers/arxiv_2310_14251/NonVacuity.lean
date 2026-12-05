module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14251.Asymptotics
public import Papers.arxiv_2310_14251.AverageBLER
public import Papers.arxiv_2310_14251.CorrelatedRayleighCDF
public import Papers.arxiv_2310_14251.CorrelatedRayleighSeries
public import Papers.arxiv_2310_14251.Counterexamples
public import Papers.arxiv_2310_14251.JakesModel
public import Papers.arxiv_2310_14251.LinearBLERApprox
public import Papers.arxiv_2310_14251.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Section 5 System Instantiation and Joint Non-Vacuity

This module instantiates the full FAS-assisted NOMA short-packet communication system on the
explicit simulation parameters of Section 5 and Fig. 1 of Zheng et al., *FAS-assisted NOMA
Short-Packet Communication Systems* (`arXiv:2310.14251v1`): $L = 100$, $N_c = 300$, $N_e = 100$,
$\alpha_c = 0.1$, $\alpha_e = 0.9$, $d_c = 5$, $d_e = 10$, $a = 3.9$, $\sigma = 1$, and
$(N, W) \in \{(2, 5), (3, 10)\}$. It verifies that all positive-definiteness, threshold-ordering
($0 < v_{N_e, L} < u_{N_e, L} < \alpha_e / \alpha_c$), series-convergence, quadrature-convergence,
high-SNR asymptotic, and diversity-order hypotheses hold jointly on these systems.

## Main declarations

* `sec5_blerUpperThresh_ceu_lt_div`: proof that $u_{100, 100} < 0.9 / 0.1 = 9$ and
  $0 < u_{100, 100}$ for the Section 5 cell-edge packet parameters.
* `sec5_n2_w5_system_joint_nonvacuity`: joint instantiation of Jakes positive definiteness,
  correlated Rayleigh CDF series convergence, Gauss--Chebyshev BLER convergence, high-SNR
  asymptotic scaling, and diversity order $N = 2$ for $(N, W) = (2, 5)$.
* `sec5_n3_w10_system_joint_nonvacuity`: analogous joint instantiation with diversity order
  $N = 3$ for $(N, W) = (3, 10)$.

## Source correspondence

* Section 5 and Fig. 1 caption (`CL2023-FAS-URLLC-v2.tex`, `arXiv:2310.14251v1`): concrete
  benchmark parameters $L = 100$, $N_c = 300$, $N_e = 100$, $\alpha_c = 0.1$, $\alpha_e = 0.9$,
  $d_c = 5$, $d_e = 10$, $a = 3.9$, $(N, W) = (2, 5)$ and $(3, 10)$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2310_14251

/-- For the Section 5 parameters $N_e = 100$, $L = 100$, $\alpha_c = 0.1$, $\alpha_e = 0.9$,
the linear-ramp thresholds satisfy $0 < u_{100, 100} < \alpha_e / \alpha_c = 9$. -/
theorem sec5_blerUpperThresh_ceu_lt_div :
    0 < blerUpperThresh 100 100 ∧
      blerUpperThresh 100 100 < (0.9 : ℝ) / 0.1 := by
  have hpos : 0 < blerUpperThresh 100 100 :=
    (blerBeta_pos (by omega) (by omega)).trans (blerBeta_lt_blerUpperThresh (by omega) (by omega))
  refine ⟨hpos, ?_⟩
  rw [blerUpperThresh_def, blerBeta_def, blerDelta_def]
  have hpow1 : (2 : ℝ) ^ (((100 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) - 1 = 1 := by norm_num
  have hpow2 : (2 : ℝ) ^ (2 * ((100 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) - 1 = 3 := by norm_num
  have hsqrt100 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hpow1, hpow2, hsqrt100]
  have h6pi_lt : 2 * Real.pi * 3 < 25 := by linarith [Real.pi_lt_four]
  have h6pi_pos : 0 < 2 * Real.pi * 3 := by positivity
  have hsqrt_lt : Real.sqrt (2 * Real.pi * 3) < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt h6pi_pos.le (by linarith)
  have hsqrt_ne : Real.sqrt (2 * Real.pi * 3) ≠ 0 := (Real.sqrt_pos.mpr h6pi_pos).ne'
  have hinv_inv : (2 * (Real.sqrt (2 * Real.pi * 3))⁻¹ * 10)⁻¹ =
      Real.sqrt (2 * Real.pi * 3) / 20 := by
    field_simp [hsqrt_ne]
    ring
  rw [hinv_inv, show (0.9 : ℝ) / 0.1 = 9 by norm_num]
  linarith [hsqrt_lt]

/-- For the Section 5 parameters $N_c = 300$, $L = 100$, the central-user upper ramp threshold
satisfies $0 < u_{300, 100}$. -/
theorem sec5_blerUpperThresh_cu_pos : 0 < blerUpperThresh 300 100 :=
  (blerBeta_pos (by omega) (by omega)).trans (blerBeta_lt_blerUpperThresh (by omega) (by omega))

/-- Joint non-vacuity check on the Section 5 / Fig. 1 system with $(N, W) = (2, 5)$,
$\sigma = 1$, $L = 100$, $N_c = 300$, $N_e = 100$, $\alpha_c = 0.1$, $\alpha_e = 0.9$,
$d_c = 5$, $d_e = 10$, $a = 3.9$: all main theorems (Jakes positive definiteness, correlated
Rayleigh series expansions, Gauss--Chebyshev quadrature convergence, high-SNR asymptotic limits,
and diversity order $N = 2$ for both CU and CEU) apply simultaneously. -/
theorem sec5_n2_w5_system_joint_nonvacuity {ρ : ℝ} (hρ : 0 < ρ) :
    let J := jakesCorrelationMatrix 1 5 2
    J.IsSymm ∧ J.PosDef ∧
      HasSum (cdfSeriesTerm J (fun _ ↦ Real.sqrt ((5 : ℝ) ^ (3.9 : ℝ) * 1 / (0.1 * ρ))))
        (cdfSnrCC J 0.1 ρ 5 3.9 1) ∧
      HasSum (cdfSeriesTerm J
          (fun _ ↦ Real.sqrt ((10 : ℝ) ^ (3.9 : ℝ) * 1 / ((0.9 - 0.1 * 1) * ρ))))
        (cdfSinrCE J 0.1 0.9 ρ 10 3.9 1) ∧
      Tendsto (fun Up : ℕ ↦ approxBLERCC J 0.1 ρ 5 3.9 300 100 Up) atTop
        (𝓝 (∫ g, polyanskiyBLERLinear (snrCC 0.1 ρ 5 3.9 g) 300 100
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))) ∧
      Tendsto (fun Up : ℕ ↦ approxBLERCE J 0.1 0.9 ρ 5 3.9 100 100 Up) atTop
        (𝓝 (∫ g, polyanskiyBLERLinear (sinrCE 0.1 0.9 ρ 5 3.9 g) 100 100
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))) ∧
      diversityOrder
        (fun r : ℝ ↦
          ∫ g : Fin 2 → ℂ, polyanskiyBLERLinear (snrCC 0.1 r 5 3.9 g) 300 100
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) 2 ∧
      diversityOrder
        (fun r : ℝ ↦
          ∫ g : Fin 2 → ℂ, polyanskiyBLERLinear (sinrCE 0.1 0.9 r 10 3.9 g) 100 100
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) 2 := by
  intro J
  have hsym : J.IsSymm := jakesCorrelationMatrix_isSymm 1 5 2
  have hpd : J.PosDef := jakesCorrelationMatrix_posDef one_ne_zero (by norm_num) (by omega)
  obtain ⟨hu_pos, hu_lt⟩ := sec5_blerUpperThresh_ceu_lt_div
  refine ⟨hsym, hpd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasSum_cdfSnrCC J hsym hpd (by norm_num) hρ (by norm_num) zero_le_one
  · exact hasSum_cdfSinrCE J hsym hpd (by norm_num) (by norm_num) hρ (by norm_num)
      zero_le_one (by norm_num)
  · exact tendsto_approxBLERCC_atTop J hsym hpd (by norm_num) hρ (by norm_num) 3.9
      (by omega) (by omega)
  · exact tendsto_approxBLERCE_atTop J hsym hpd (by norm_num) (by norm_num) hρ (by norm_num) 3.9
      (by omega) (by omega)
  · simpa using diversityOrder_avgBLERLinearCC hsym hpd (by norm_num) (by norm_num)
      (by omega) (by omega) sec5_blerUpperThresh_cu_pos
  · simpa using diversityOrder_avgBLERLinearCE hsym hpd (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) hu_pos hu_lt

/-- Joint non-vacuity check on the Section 5 / Fig. 1 system with $(N, W) = (3, 10)$ and
diversity order $N = 3$ for both the central user and cell-edge user. -/
theorem sec5_n3_w10_system_joint_nonvacuity {ρ : ℝ} (hρ : 0 < ρ) :
    let J := jakesCorrelationMatrix 1 10 3
    J.IsSymm ∧ J.PosDef ∧
      HasSum (cdfSeriesTerm J (fun _ ↦ Real.sqrt ((5 : ℝ) ^ (3.9 : ℝ) * 1 / (0.1 * ρ))))
        (cdfSnrCC J 0.1 ρ 5 3.9 1) ∧
      HasSum (cdfSeriesTerm J
          (fun _ ↦ Real.sqrt ((10 : ℝ) ^ (3.9 : ℝ) * 1 / ((0.9 - 0.1 * 1) * ρ))))
        (cdfSinrCE J 0.1 0.9 ρ 10 3.9 1) ∧
      diversityOrder
        (fun r : ℝ ↦
          ∫ g : Fin 3 → ℂ, polyanskiyBLERLinear (snrCC 0.1 r 5 3.9 g) 300 100
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) 3 ∧
      diversityOrder
        (fun r : ℝ ↦
          ∫ g : Fin 3 → ℂ, polyanskiyBLERLinear (sinrCE 0.1 0.9 r 10 3.9 g) 100 100
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)) 3 := by
  intro J
  have hsym : J.IsSymm := jakesCorrelationMatrix_isSymm 1 10 3
  have hpd : J.PosDef := jakesCorrelationMatrix_posDef one_ne_zero (by norm_num) (by omega)
  obtain ⟨hu_pos, hu_lt⟩ := sec5_blerUpperThresh_ceu_lt_div
  refine ⟨hsym, hpd, ?_, ?_, ?_, ?_⟩
  · exact hasSum_cdfSnrCC J hsym hpd (by norm_num) hρ (by norm_num) zero_le_one
  · exact hasSum_cdfSinrCE J hsym hpd (by norm_num) (by norm_num) hρ (by norm_num)
      zero_le_one (by norm_num)
  · simpa using diversityOrder_avgBLERLinearCC hsym hpd (by norm_num) (by norm_num)
      (by omega) (by omega) sec5_blerUpperThresh_cu_pos
  · simpa using diversityOrder_avgBLERLinearCE hsym hpd (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) hu_pos hu_lt

end Papers.arxiv_2310_14251

end

end
