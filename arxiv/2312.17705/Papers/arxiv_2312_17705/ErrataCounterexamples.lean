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

public import Papers.arxiv_2312_17705.HarmonicMeasureLimit
public import Papers.arxiv_2312_17705.ReflectedPullback
public import Papers.arxiv_2312_17705.SchwarzChristoffel
public import Papers.arxiv_2312_17705.SearchMethods
public import Papers.arxiv_2312_17705.WalkStrip

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Source Discrepancies in `arXiv:2312.17705`

This module provides compiling counterexamples on genuine carriers under the standing assumptions
of Starr and Wu (2023) for every discrepancy documented in `README.md#formalization-notes`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Corollary `cor:arcsine` (`main.tex:596`)**: omitting the prefactor `2 / π` yields total edge
   mass `π / 2 ≠ 1` on the flat `n = 1` bridge walk.
2. **Strip reflection map (`main.tex:471`)**: multiplying `cos(Re B_t)` by `π` inside `arccos`
   places `π * cos 0 = π ∉ [-1, 1]` outside `[-1, 1]`.
3. **Cauchy bridge kernel (`main.tex:317`)**: writing `f_2(u - v)` instead of `f_1(u - v)` fails
   to integrate to `1` over `ℝ` (`erratum_cauchy_bridge_kernel_typo`, witnessed at `u = 0`).
4. **Appendix A derivative and `ξ_ℓ` formulas (`main.tex:1041, 1053, 1131, 1141, 1162-1173`)**:
   on an `n = 2` bridge walk with interior node `t_1 = 1 / 4`, `π √(t_1(1 - t_1)) = π √3 / 4`
   differs from the true inverse derivative `(π / 2) sin(π t_1) = π √2 / 4`, and the printed
   formula for `ξ_ℓ` uses shifted node index `t_ℓ` instead of `t_{ℓ-1}` and inverted signs.
-/

public section

namespace Papers.arxiv_2312_17705

open Complex Filter MeasureTheory ProbabilityTheory Real Set

/-! ## 1. Corollary `cor:arcsine`: Missing `2 / π` Prefactor (`main.tex:596`) -/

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

/-! ## 2. Strip Reflection Formula (`main.tex:471`) -/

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

/-! ## 3. Cauchy Bridge Kernel (`main.tex:317`) -/

/-- With `f_2(u - v)` instead of `f_1(u - v)`, the kernel at `u = 0` does not integrate to `1`. -/
theorem erratum_cauchy_bridge_kernel_typo :
    (∫ v : ℝ,
      cauchyPDFReal 0 1 (0 + v) * cauchyPDFReal 0 2 (0 - v) / cauchyPDFReal 0 2 (2 * 0)) ≠ 1 := by
  simpa using cauchyBridgeKernel_typo_integral_ne_one

/-! ## 4. Appendix A Derivative and Prevertex Shift Formulas (`main.tex:1041, 1162-1173`) -/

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

/-- At `t_1 = 1 / 4`, the denominator `π √(t_1(1 - t_1)) = π √3 / 4` in `main.tex:1041` differs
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
and `1 - t_ℓ = 0` in `main.tex:1166, 1171` differ from `t_{ℓ-1} = t_1 = 1 / 4` and
`1 - t_{ℓ-1} = 3 / 4`. -/
theorem erratum_appendix_a_node_index_shift :
    quarterTentWalk.t 2 ≠ quarterTentWalk.t 1 ∧
      1 - quarterTentWalk.t 2 ≠ 1 - quarterTentWalk.t 1 := by
  simp only [quarterTentWalk, ne_eq]
  constructor <;> norm_num

end Papers.arxiv_2312_17705
