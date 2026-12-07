module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2312_17705.HarmonicMeasureLimit
public import Papers.arxiv_2312_17705.LargeBetaSpike
public import Papers.arxiv_2312_17705.ReflectedPullback
public import Papers.arxiv_2312_17705.SchwarzChristoffel
public import Papers.arxiv_2312_17705.WalkStrip

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2312_17705.SearchMethods

/-!
# Counterexamples for Source Discrepancies in `arXiv:2312.17705`

This module provides compiling counterexamples on genuine carriers under the standing assumptions
of Starr and Wu (2023) for every discrepancy documented in `README.md#formalization-notes`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary 4.2 (`mainNew.tex:613-627`, Eq. (20))**: omitting the prefactor `2 / π` yields total
   edge mass `π / 2 ≠ 1` on the flat `n = 1` bridge walk.
2. **Strip reflection map (`mainNew.tex:483-485`, Eq. (12))**: multiplying `cos(Re B_t)` by `π`
   inside `arccos` places `π * cos 0 = π ∉ [-1, 1]` outside `[-1, 1]`.
3. **Historical v1/v2 Cauchy bridge kernel (`mainNew.tex:325-327` uses `f_1(u - v)`)**: writing
   `f_2(u - v)` instead of `f_1(u - v)` fails to integrate to `1` over `ℝ`
   (`erratum_cauchy_bridge_kernel_typo`, witnessed at `u = 0`).
4. **Appendix A derivative and `ξ_ℓ` formulas (`mainNew.tex:1156-1270`, Eqs. (37), (43)-(46))**:
   on an `n = 2` bridge walk with interior node `t_1 = 1 / 4`, `π √(t_1(1 - t_1)) = π √3 / 4`
   differs from the true inverse derivative `(π / 2) sin(π t_1) = π √2 / 4`, and the printed
   formula for `ξ_ℓ` uses shifted node index `t_ℓ` instead of `t_{ℓ-1}` and inverted signs.
5. **Appendix A.1 spike map and swapped edge weights (`mainNew.tex:1284, 1305-1306`)**:
   omitting the factor `i` in `φ(a + u)` gives a real point outside `spikeSet a` at `a = 1 / 2`,
   `u = -1 / 4`, and at `a = 1 / 4` the true left/right arcsine edge measures `1 / 3` and `2 / 3`
   disagree with the swapped formula.
-/

public section

namespace Papers.arxiv_2312_17705

open Complex Filter MeasureTheory ProbabilityTheory Real Set

/-! ## 1. Corollary 4.2: Missing `2 / π` Prefactor (`mainNew.tex:613-627`) -/

/-- Explicit `n = 1` flat bridge walk (`0 = t₀ < t₁ = 1`, `W₀ = W₁ = 0`). -/
def flatUnitWalk : BridgeWalk where
  n := 1
  hn := one_pos
  t := ![0, 1]
  ht := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  ht0 := rfl
  htn := rfl
  W := ![0, 0]
  hW0 := rfl
  hWn := rfl

/-- For the `n = 1` flat bridge walk (`0 = t₀ < t₁ = 1`, `W₀ = W₁ = 0`) with prevertices
`z₀ = 0, z₁ = 1`, the unscaled difference `arcsin √1 - arcsin √0 = π / 2` disagrees with the
exact arcsine edge-limit measure `1` of the single edge `E₀`. -/
theorem erratum_cor_arcsine_missing_factor :
    Real.arcsin (Real.sqrt 1) - Real.arcsin (Real.sqrt 0) ≠
      (arcsineEdgeLimitMeasure flatUnitWalk).real
        (polygonalEdge flatUnitWalk ⟨0, flatUnitWalk.hn⟩) := by
  have h1 : Real.arcsin (Real.sqrt 1) - Real.arcsin (Real.sqrt 0) = Real.pi / 2 := by
    simp [Real.arcsin_one, Real.arcsin_zero]
  have h2 :
      (arcsineEdgeLimitMeasure flatUnitWalk).real
        (polygonalEdge flatUnitWalk ⟨0, flatUnitWalk.hn⟩) = 1 := by
    let z : Fin 2 → ℝ := ![0, 1]
    have hz : StrictMono z := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij
      norm_num [z]
    obtain ⟨φm, hφm⟩ := exists_isLowerStripConformalMap flatUnitWalk
    have hφz : ∀ k : Fin 2, φm (z k : ℂ) =
        (flatUnitWalk.t k : ℂ) + (flatUnitWalk.W k : ℂ) * Complex.I := by
      intro k
      fin_cases k
      · simp [z, flatUnitWalk, hφm.boundary_endpoints.1]
      · simp [z, flatUnitWalk, hφm.boundary_endpoints.2.1]
    have he := arcsineEdgeLimitMeasure_real_polygonalEdge hφm hz rfl rfl hφz ⟨0, flatUnitWalk.hn⟩
    have hz1 : z (⟨0, flatUnitWalk.hn⟩ : Fin flatUnitWalk.n).succ = 1 := rfl
    rw [hz1] at he
    simpa [z, Real.arcsin_one, Real.arcsin_zero] using he
  rw [h1, h2]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith

/-! ## 2. Strip Reflection Formula (`mainNew.tex:483-485`) -/

/-- At `x = 0`, `π * cos 0 = π` lies strictly outside `[-1, 1]`, so no `y ∈ [0, π]` satisfies
`cos y = π * cos 0`, whereas `foldStrip 0 = 0` maps `[0, 1]` onto `[0, 1]`. -/
theorem erratum_reflection_pi_cos_out_of_domain :
    (∀ y : ℝ, Real.cos y ≠ Real.pi * Real.cos 0) ∧
      foldStrip 0 = 0 := by
  refine ⟨fun y hy => ?_, foldStrip_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩⟩
  have hle : Real.cos y ≤ 1 := Real.cos_le_one y
  have hpi : 3 < Real.pi := Real.pi_gt_three
  simp only [Real.cos_zero, mul_one] at hy
  linarith

/-! ## 3. Historical v1/v2 Cauchy Bridge Kernel (`mainNew.tex:325-327` uses `f_1(u - v)`) -/

/-- With `f_2(u - v)` instead of `f_1(u - v)`, the kernel at `u = 0` does not integrate to `1`. -/
theorem erratum_cauchy_bridge_kernel_typo :
    (∫ v : ℝ,
      cauchyPDFReal 0 1 (0 + v) * cauchyPDFReal 0 2 (0 - v) / cauchyPDFReal 0 2 (2 * 0)) ≠ 1 := by
  simpa using cauchyBridgeKernel_typo_integral_ne_one

/-! ## 4. Appendix A Derivative and Prevertex Shift Formulas (`mainNew.tex:1156-1270`) -/

/-- Non-symmetric `n = 2` bridge walk with interior node `t_1 = 1 / 4` and height `W_1 = 1`. -/
noncomputable def quarterTentWalk : BridgeWalk where
  n := 2
  hn := two_pos
  t := ![0, 1 / 4, 1]
  ht := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  ht0 := rfl
  htn := rfl
  W := ![0, 1, 0]
  hW0 := rfl
  hWn := rfl

/-- At `t_1 = 1 / 4`, the denominator `π √(t_1(1 - t_1)) = π √3 / 4` in `mainNew.tex:1159` differs
from the inverse derivative `(π / 2) sin(π t_1) = π √2 / 4` of `flatStripMap` at `z_2^{(0)}`. -/
theorem erratum_appendix_a_jacobian_factor :
    Real.pi * Real.sqrt (quarterTentWalk.t 1 * (1 - quarterTentWalk.t 1)) ≠
      Real.pi *
        Real.sqrt
          (zerothPrevertex quarterTentWalk 1 * (1 - zerothPrevertex quarterTentWalk 1)) := by
  rw [deriv_flatStripMap_zerothPrevertex_inv quarterTentWalk 1
    (by simp [quarterTentWalk]) (by simp [quarterTentWalk]; norm_num)]
  have ht1 : quarterTentWalk.t 1 = 1 / 4 := rfl
  rw [ht1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  intro heq
  have hcancel : Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) =
      (1 / 2 : ℝ) * Real.sin (Real.pi * (1 / 4)) := by
    apply mul_left_cancel₀ hpi
    linarith
  have hsin : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsq : (Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4))) ^ 2 =
      ((1 / 2 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 := by
    rw [hcancel, hsin]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- On `quarterTentWalk` (`t_2 = 1`, `t_1 = 1 / 4`), both upper integration limits `t_ℓ = t_2 = 1`
and `1 - t_ℓ = 0` in `mainNew.tex:1262, 1267` differ from `t_{ℓ-1} = t_1 = 1 / 4` and
`1 - t_{ℓ-1} = 3 / 4`. -/
theorem erratum_appendix_a_node_index_shift :
    quarterTentWalk.t 2 ≠ quarterTentWalk.t 1 ∧
      1 - quarterTentWalk.t 2 ≠ 1 - quarterTentWalk.t 1 := by
  simp only [quarterTentWalk, ne_eq]
  constructor <;> norm_num

/-! ## 5. Appendix A.1 Spike Map and Swapped Edge Measures (`mainNew.tex:1284, 1305-1306`) -/

/-- At `a = 1 / 2` and `z = a + u = 1 / 4 ∈ (0, a)` (`u = -1 / 4`), omitting `i` in
`mainNew.tex:1284` produces a point whose real part differs from `a` (so it does not lie on the
spike `Σ(a)`), whereas the repaired `spikeMap (1 / 2) (1 / 4)` lies strictly on the spike
`spikeSet (1 / 2)`. -/
theorem erratum_appendix_a1_missing_i :
    let a : ℝ := 1 / 2
    let u : ℝ := -1 / 4
    let z : ℂ := ((a + u : ℝ) : ℂ)
    let rawNoI : ℂ :=
      (a : ℂ) + (1 / Real.pi : ℂ) *
        (((1 - a : ℝ) : ℂ) * Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)) -
          (a : ℂ) * Complex.log (z / (a : ℂ)))
    rawNoI ∉ spikeSet a ∧ spikeMap a z ∈ spikeSet a := by
  dsimp only
  have hzu : ((1 / 2 : ℝ) + (-1 / 4 : ℝ) : ℝ) = 1 / 4 := by norm_num
  have hq1 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) / (1 - ((1 / 4 : ℝ) : ℂ)) = ((2 / 3 : ℝ) : ℂ) := by
    push_cast; norm_num
  have hq2 : ((1 / 4 : ℝ) : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; norm_num
  have hlog1 : Complex.log ((2 / 3 : ℝ) : ℂ) = (Real.log (2 / 3) : ℂ) := by
    simpa using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2 / 3)).symm
  have hlog2 : Complex.log ((1 / 2 : ℝ) : ℂ) = (Real.log (1 / 2) : ℂ) := by
    simpa using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
  let r : ℝ := (1 - (1 / 2 : ℝ)) * Real.log (2 / 3) - (1 / 2 : ℝ) * Real.log (1 / 2)
  have hr_pos : 0 < r := by
    have : Real.log (1 / 2) < Real.log (2 / 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    dsimp [r]; linarith
  have hterm : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.log (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) /
        (1 - ((1 / 2 + -1 / 4 : ℝ) : ℂ))) -
      ((1 / 2 : ℝ) : ℂ) * Complex.log (((1 / 2 + -1 / 4 : ℝ) : ℂ) / ((1 / 2 : ℝ) : ℂ)) =
      (r : ℂ) := by
    rw [hzu, hq1, hq2, hlog1, hlog2]
    dsimp [r]; push_cast; ring
  refine ⟨?_, ?_⟩
  · intro hmem
    rw [mem_spikeSet_iff] at hmem
    have hm := hmem.1
    rw [hterm] at hm
    have hre : ((1 / 2 : ℝ) + (1 / Real.pi) * r : ℝ) = 1 / 2 := by
      simpa [one_div] using hm
    have hpos : 0 < (1 / Real.pi) * r := mul_pos (one_div_pos.mpr Real.pi_pos) hr_pos
    linarith
  · rw [mem_spikeSet_iff, spikeMap_def, hterm]
    have hpi : ((Complex.I / (Real.pi : ℂ)) * (r : ℂ)) =
        (((r / Real.pi : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hpi]
    refine ⟨?_, ?_⟩
    · simp
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add]
      exact (div_pos hr_pos Real.pi_pos).le

/-- At `a = 1 / 4`, the left arcsine edge measure `(2 / π) arcsin(√(1 / 4)) = 1 / 3` and right
arcsine edge measure `(2 / π) arcsin(√(3 / 4)) = 2 / 3` are unequal, witnessing the swapped edge
formulas in `mainNew.tex:1305-1306`. -/
theorem erratum_appendix_a1_swapped_edge_measures :
    let a : ℝ := 1 / 4
    ∫ x in Icc (0 : ℝ) a, arcsineDensity x = 1 / 3 ∧
      ∫ x in Icc a 1, arcsineDensity x = 2 / 3 ∧
      (2 / Real.pi) * Real.arcsin (Real.sqrt (1 - a)) ≠
        ∫ x in Icc (0 : ℝ) a, arcsineDensity x := by
  dsimp only
  have ha : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hleft : ∫ x in Icc (0 : ℝ) (1 / 4 : ℝ), arcsineDensity x = 1 / 3 := by
    rw [integral_arcsineDensity_Icc_zero ha]
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ha12 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [hs, ha12]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hright : ∫ x in Icc (1 / 4 : ℝ) 1, arcsineDensity x = 2 / 3 := by
    rw [integral_arcsineDensity_Icc_one ha]
    have hs : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
      rw [show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ha32 : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [hs, ha32]
    field_simp [Real.pi_ne_zero]
  refine ⟨hleft, hright, ?_⟩
  rw [← integral_arcsineDensity_Icc_one ha, hleft, hright]
  norm_num

end Papers.arxiv_2312_17705
