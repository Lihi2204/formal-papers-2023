module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Pellhammer, "Oscillating Shock
   Profiles in Relativistic Fluid Dynamics", arXiv:2301.11743, https://arxiv.org/abs/2301.11743v1,
   DOI: https://doi.org/10.1007/978-3-031-55260-1_26. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2301_11743.RelativisticModel

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lax-Shock Equilibria, Reflection/Scaling Symmetries, and Linear/Nonlinear Stability

This module formalizes the shock-equilibrium existence, uniqueness, symmetry, hyperbolicity, and
stability theory from Section 2 of Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic
Fluid Dynamics* (`arXiv:2301.11743v1`, `OscillatingShocks.tex`):

1. **Normalized Lax-shock equilibria (`\eqref{VSquared}`, `\eqref{intervallsVsquare}`)**:
   Subsonic downstream velocity $v_+^2(\tilde{q}) \in (1/8, 1/2)$ (`vPlusSq`), supersonic upstream
   velocity $v_-^2(\tilde{q}) > 1/2$ (`vMinusSq`), equilibrium pair `psiMinus qtilde` and
   `psiPlus qtilde`, and exact characterization `fluxVec_eq_zero_iff_normalized`.
2. **Reflection & scaling symmetries, unnormalized Lemma 1, Erratum #2
   counterexample, and standing Euler Lax-shock verification**:
   - Reflection `reflectPlanar` and positive scaling `c • ψ` symmetries on $\Psi$.
   - Sharp unnormalized characterization `restPointSet_nontrivial_iff` of multiple rest points:
     $q^1 > 0$ and $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$.
   - Explicit counterexample `lemmaRestPoints_bound_counterexample` to the printed upper bound
     $(q^0)^2 < \frac{2}{\sqrt{3}}(q^1)^2$ at $(q^0, q^1) = (\sqrt{5}/2, 1)$
     (`README.md#formalization-notes`).
   - Full `lemmaRestPoints_full` giving the exact two-element equilibrium set `{ψ_sup, ψ_sub}`
     and the standing Lax-shock characteristic inequalities for right-moving ($q^0 > 0$,
     1-shock) and left-moving ($q^0 < 0$, 2-shock) flows.
3. **Explicit planar vector field and full nonlinear & eigenvalue Lemma 2**:
   - Explicit local vector field `planarVectorField`, its $C^1$ regularity
     `contDiffAt_planarVectorField`, and Fréchet derivatives at `psiPlus` and `psiMinus`.
   - Dissipation determinant signs `det_bSharpMat_psiPlus_neg` and `det_bSharpMat_psiMinus_neg`,
     linearization determinant/trace `psiPlus_attractor_det_and_trace` and `psiMinus_saddle_det`,
     nonlinear local asymptotic stability `psiPlus_isLocallyAsymptoticallyStable`, and nonlinear
     Lyapunov instability with real eigenvalues `lam1 < 0 < lam2` in `psiMinus_hyperbolic_saddle`.

## Main declarations

* `vPlusSq`, `vMinusSq`, `psiPlus`, `psiMinus`, `vPlusSq_mem_Ioo`, `half_lt_vMinusSq`,
  `fluxVec_eq_zero_iff_normalized`.
* `reflectPlanar`, `restPointSet`, `restPointSet_nontrivial_iff`,
  `lemmaRestPoints_bound_counterexample`, `lemmaRestPoints_full`.
* `planarVectorField`, `contDiffAt_planarVectorField`, `hasFDerivAt_planarVectorField_psiPlus`,
  `hasFDerivAt_planarVectorField_psiMinus`, `det_bSharpMat_psiPlus_neg`,
  `det_bSharpMat_psiMinus_neg`, `psiPlus_attractor_det_and_trace`, `psiMinus_saddle_det`,
  `psiPlus_isLocallyAsymptoticallyStable`, `psiMinus_hyperbolic_saddle`.

## Source correspondence

* `OscillatingShocks.tex`:
  - Section 2, Lemma 1 (, `\eqref{VSquared}`, `\eqref{intervallsVsquare}`,
    lines 163–199): `vPlusSq`, `vMinusSq`, `psiPlus`, `psiMinus`, `fluxVec_eq_zero_iff_normalized`,
    `reflectPlanar`, `restPointSet`, `restPointSet_nontrivial_iff`, `lemmaRestPoints_full`.
  - Section 2, Lemma 2 (, lines 248–275): `planarVectorField`,
    `det_bSharpMat_psiPlus_neg`, `det_bSharpMat_psiMinus_neg`, `psiPlus_attractor_det_and_trace`,
    `psiMinus_saddle_det`, `psiPlus_isLocallyAsymptoticallyStable`, `psiMinus_hyperbolic_saddle`.

## Formalization Notes

* In `OscillatingShocks.tex` (Lemma 1 ,
  line 166), the upper bound for multiple rest points is printed as
  $(q^1)^2 < (q^0)^2 < \frac{2}{\sqrt{3}}(q^1)^2$ instead of
  $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$. See `lemmaRestPoints_bound_counterexample`,
  `restPointSet_nontrivial_iff`, and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2301_11743

/-! ### 1. Normalized Lax-Shock Equilibria (`\eqref{VSquared}`, `\eqref{intervallsVsquare}`) -/

section NormalizedEquilibria

/-- Squared subsonic downstream velocity $v_+^2(\tilde{q}) =
\frac{(2\tilde{q} - 1) - \sqrt{\tilde{q}(4\tilde{q} - 3)}}{4(1 - \tilde{q})}$
(`\eqref{VSquared}`). -/
def vPlusSq (qtilde : ℝ) : ℝ :=
  ((2 * qtilde - 1) - Real.sqrt (qtilde * (4 * qtilde - 3))) / (4 * (1 - qtilde))

/-- Squared supersonic upstream velocity $v_-^2(\tilde{q}) =
\frac{(2\tilde{q} - 1) + \sqrt{\tilde{q}(4\tilde{q} - 3)}}{4(1 - \tilde{q})}$
(`\eqref{VSquared}`). -/
def vMinusSq (qtilde : ℝ) : ℝ :=
  ((2 * qtilde - 1) + Real.sqrt (qtilde * (4 * qtilde - 3))) / (4 * (1 - qtilde))

/-- Definitional formula for `vPlusSq`. -/
theorem vPlusSq_def (qtilde : ℝ) :
    vPlusSq qtilde =
      ((2 * qtilde - 1) - Real.sqrt (qtilde * (4 * qtilde - 3))) / (4 * (1 - qtilde)) := rfl

/-- Definitional formula for `vMinusSq`. -/
theorem vMinusSq_def (qtilde : ℝ) :
    vMinusSq qtilde =
      ((2 * qtilde - 1) + Real.sqrt (qtilde * (4 * qtilde - 3))) / (4 * (1 - qtilde)) := rfl

/-- Subsonic velocity bound $v_+^2(\tilde{q}) \in (\frac{1}{8}, \frac{1}{2})$ for
$\tilde{q} \in (\frac{3}{4}, 1)$ (`\eqref{intervallsVsquare}`). -/
theorem vPlusSq_mem_Ioo {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    vPlusSq qtilde ∈ Set.Ioo (1 / 8 : ℝ) (1 / 2 : ℝ) := by
  rcases hq with ⟨hq_lo, hq_hi⟩
  have hdisc_pos : 0 < qtilde * (4 * qtilde - 3) := by nlinarith
  have hs_pos : 0 < Real.sqrt (qtilde * (4 * qtilde - 3)) := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : Real.sqrt (qtilde * (4 * qtilde - 3)) ^ 2 = qtilde * (4 * qtilde - 3) :=
    Real.sq_sqrt hdisc_pos.le
  have hs_lt_sub : Real.sqrt (qtilde * (4 * qtilde - 3)) < 2 * qtilde - 1 := by
    nlinarith
  have hs_lt_one : Real.sqrt (qtilde * (4 * qtilde - 3)) < 1 := by
    nlinarith
  rw [vPlusSq_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

theorem vPlusSq_pos {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    0 < vPlusSq qtilde :=
  lt_trans (by norm_num) (vPlusSq_mem_Ioo hq).1

/-- Supersonic velocity bound $v_-^2(\tilde{q}) > \frac{1}{2}$ for
$\tilde{q} \in (\frac{3}{4}, 1)$. -/
theorem half_lt_vMinusSq {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    (1 / 2 : ℝ) < vMinusSq qtilde := by
  rcases hq with ⟨hq_lo, hq_hi⟩
  have hdisc_pos : 0 < qtilde * (4 * qtilde - 3) := by nlinarith
  have hs_pos : 0 < Real.sqrt (qtilde * (4 * qtilde - 3)) := Real.sqrt_pos.mpr hdisc_pos
  rw [vMinusSq_def, lt_div_iff₀ (by linarith)]
  nlinarith

theorem vMinusSq_pos {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    0 < vMinusSq qtilde :=
  lt_trans (by norm_num) (half_lt_vMinusSq hq)

/-- Quadratic characteristic equation $16(1 - \tilde{q}) z^2 + 8(1 - 2\tilde{q}) z + 1 = 0$
satisfied by $z = v_+^2(\tilde{q})$. -/
theorem vPlusSq_quad_eq {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    16 * (1 - qtilde) * vPlusSq qtilde ^ 2 + 8 * (1 - 2 * qtilde) * vPlusSq qtilde + 1 = 0 := by
  rcases hq with ⟨hq_lo, hq_hi⟩
  have hdisc_pos : 0 < qtilde * (4 * qtilde - 3) := by nlinarith
  rw [vPlusSq_def]
  have h1q : 1 - qtilde ≠ 0 := by linarith
  field_simp [h1q]
  set s := Real.sqrt (qtilde * (qtilde * 4 - 3))
  have hs : s ^ 2 = qtilde * (4 * qtilde - 3) := by
    dsimp [s]; rw [show qtilde * 4 = 4 * qtilde by ring]; exact Real.sq_sqrt hdisc_pos.le
  ring_nf
  rw [hs]
  ring

/-- Quadratic characteristic equation $16(1 - \tilde{q}) z^2 + 8(1 - 2\tilde{q}) z + 1 = 0$
satisfied by $z = v_-^2(\tilde{q})$. -/
theorem vMinusSq_quad_eq {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    16 * (1 - qtilde) * vMinusSq qtilde ^ 2 + 8 * (1 - 2 * qtilde) * vMinusSq qtilde + 1 = 0 := by
  rcases hq with ⟨hq_lo, hq_hi⟩
  have hdisc_pos : 0 < qtilde * (4 * qtilde - 3) := by nlinarith
  rw [vMinusSq_def]
  have h1q : 1 - qtilde ≠ 0 := by linarith
  field_simp [h1q]
  set s := Real.sqrt (qtilde * (qtilde * 4 - 3))
  have hs : s ^ 2 = qtilde * (4 * qtilde - 3) := by
    dsimp [s]; rw [show qtilde * 4 = 4 * qtilde by ring]; exact Real.sq_sqrt hdisc_pos.le
  ring_nf
  rw [hs]
  ring

/-- Downstream equilibrium $\psi_+(\tilde{q})$ in normalized coordinates
$q^1 = 1, q^0 = \tilde{q}^{-1/2}$ (`\eqref{VSquared}`). -/
def psiPlus (qtilde : ℝ) : Fin 2 → ℝ :=
  let v2 := vPlusSq qtilde
  let c := Real.sqrt (Real.sqrt ((4 / 3 : ℝ) * v2 + (1 / 3 : ℝ)))
  ![c * Real.sqrt (1 + v2), c * Real.sqrt v2]

/-- Upstream equilibrium $\psi_-(\tilde{q})$ in normalized coordinates
$q^1 = 1, q^0 = \tilde{q}^{-1/2}$ (`\eqref{VSquared}`). -/
def psiMinus (qtilde : ℝ) : Fin 2 → ℝ :=
  let v2 := vMinusSq qtilde
  let c := Real.sqrt (Real.sqrt ((4 / 3 : ℝ) * v2 + (1 / 3 : ℝ)))
  ![c * Real.sqrt (1 + v2), c * Real.sqrt v2]

private lemma equilibrium_of_vSq_pos {z qtilde : ℝ} (hz : 0 < z) (hq_pos : 0 < qtilde)
    (hquad : 16 * (1 - qtilde) * z ^ 2 + 8 * (1 - 2 * qtilde) * z + 1 = 0) :
    let c := Real.sqrt (Real.sqrt ((4 / 3 : ℝ) * z + (1 / 3 : ℝ)))
    let ψ : Fin 2 → ℝ := ![c * Real.sqrt (1 + z), c * Real.sqrt z]
    isTimelikeGodunov2 ψ ∧
      velV2 ψ ^ 2 = z ∧
      0 < velV2 ψ ∧
      fluxVec ψ (Real.sqrt qtilde)⁻¹ 1 = 0 := by
  intro c ψ
  have hrad_pos : 0 < (4 / 3 : ℝ) * z + (1 / 3 : ℝ) := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hrad_pos)
  have hc_sq : c ^ 2 = Real.sqrt ((4 / 3 : ℝ) * z + (1 / 3 : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hc_fourth : c ^ 4 = (4 / 3 : ℝ) * z + (1 / 3 : ℝ) := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = Real.sqrt ((4 / 3 : ℝ) * z + (1 / 3 : ℝ)) ^ 2 := by rw [hc_sq]
      _ = (4 / 3 : ℝ) * z + (1 / 3 : ℝ) := Real.sq_sqrt hrad_pos.le
  have htimelike : isTimelikeGodunov2 ψ := by
    rw [isTimelikeGodunov2_iff]
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_pos (mul_pos hc_pos (Real.sqrt_pos.mpr hz))]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hz.le (by linarith)) hc_pos
  have hdiff : ψ 0 ^ 2 - ψ 1 ^ 2 = c ^ 2 := by
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : Real.sqrt (1 + z) ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    calc (c * Real.sqrt (1 + z)) ^ 2 - (c * Real.sqrt z) ^ 2
      _ = c ^ 2 * (Real.sqrt (1 + z) ^ 2 - Real.sqrt z ^ 2) := by ring
      _ = c ^ 2 := by rw [h1, h2]; ring
  have htemp_sq : temp2 ψ ^ 2 = c⁻¹ ^ 2 := by
    rw [temp2_def, hdiff, Real.sqrt_sq hc_pos.le]
  have htemp_fourth : temp2 ψ ^ 4 = ((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹ := by
    calc temp2 ψ ^ 4 = (temp2 ψ ^ 2) ^ 2 := by ring
      _ = (c⁻¹ ^ 2) ^ 2 := by rw [htemp_sq]
      _ = (c ^ 4)⁻¹ := by field_simp [hc_pos.ne']
      _ = ((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹ := by rw [hc_fourth]
  have hv_sq : velV2 ψ ^ 2 = z := by
    rw [velV2_def]
    simp only [ψ, Matrix.cons_val_one]
    have h2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    calc (temp2 ψ * (c * Real.sqrt z)) ^ 2
      _ = temp2 ψ ^ 2 * c ^ 2 * Real.sqrt z ^ 2 := by ring
      _ = z := by rw [htemp_sq, h2]; field_simp [hc_pos.ne']
  have hv_pos : 0 < velV2 ψ := by
    rw [velV2_def]
    simp only [ψ, Matrix.cons_val_one]
    exact mul_pos (temp2_pos htimelike) (mul_pos hc_pos (Real.sqrt_pos.mpr hz))
  have hu_pos : 0 < velU2 ψ := velU2_pos htimelike
  have hu_sq : velU2 ψ ^ 2 = 1 + z := by
    linarith [velU2_sq_eq_one_add_velV2_sq htimelike, hv_sq]
  have hf1 : fluxVec ψ (Real.sqrt qtilde)⁻¹ 1 1 = 0 := by
    rw [fluxVec_one, htemp_fourth, hv_sq]
    have hne : (4 / 3 : ℝ) * z + (1 / 3 : ℝ) ≠ 0 := hrad_pos.ne'
    field_simp [hne]
    ring
  have hf0 : fluxVec ψ (Real.sqrt qtilde)⁻¹ 1 0 = 0 := by
    rw [fluxVec_zero, htemp_fourth]
    have hprod_pos :
        0 < (4 / 3 : ℝ) * ((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹ * velV2 ψ * velU2 ψ := by
      positivity
    have hq_inv_pos : 0 < (Real.sqrt qtilde)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)
    have hsq_eq :
        ((4 / 3 : ℝ) * ((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹ * velV2 ψ * velU2 ψ) ^ 2 =
          ((Real.sqrt qtilde)⁻¹) ^ 2 := by
      have hsq_q : Real.sqrt qtilde ^ 2 = qtilde := Real.sq_sqrt hq_pos.le
      calc ((4 / 3 : ℝ) * ((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹ * velV2 ψ * velU2 ψ) ^ 2
        _ = (16 / 9 : ℝ) * (((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹) ^ 2 *
              velV2 ψ ^ 2 * velU2 ψ ^ 2 := by ring
        _ = (16 / 9 : ℝ) * (((4 / 3 : ℝ) * z + (1 / 3 : ℝ))⁻¹) ^ 2 * z * (1 + z) := by
            rw [hv_sq, hu_sq]
        _ = qtilde⁻¹ := by
            have hne1 : (4 / 3 : ℝ) * z + (1 / 3 : ℝ) ≠ 0 := hrad_pos.ne'
            have hne2 : qtilde ≠ 0 := hq_pos.ne'
            field_simp [hne1, hne2]
            linarith
        _ = ((Real.sqrt qtilde)⁻¹) ^ 2 := by
            rw [inv_pow, hsq_q]
    have heq := (sq_eq_sq₀ hprod_pos.le hq_inv_pos.le).mp hsq_eq
    linarith
  refine ⟨htimelike, hv_sq, hv_pos, ?_⟩
  ext i
  fin_cases i
  · exact hf0
  · exact hf1

theorem isTimelikeGodunov2_psiPlus {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    isTimelikeGodunov2 (psiPlus qtilde) :=
  (equilibrium_of_vSq_pos (vPlusSq_pos hq) (lt_trans (by norm_num) hq.1) (vPlusSq_quad_eq hq)).1

theorem velV2_psiPlus_sq {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    velV2 (psiPlus qtilde) ^ 2 = vPlusSq qtilde :=
  (equilibrium_of_vSq_pos (vPlusSq_pos hq) (lt_trans (by norm_num) hq.1) (vPlusSq_quad_eq hq)).2.1

theorem velV2_psiPlus_pos {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    0 < velV2 (psiPlus qtilde) :=
  (equilibrium_of_vSq_pos (vPlusSq_pos hq) (lt_trans (by norm_num) hq.1) (vPlusSq_quad_eq hq)).2.2.1

theorem fluxVec_psiPlus_eq_zero {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    fluxVec (psiPlus qtilde) (Real.sqrt qtilde)⁻¹ 1 = 0 :=
  (equilibrium_of_vSq_pos (vPlusSq_pos hq) (lt_trans (by norm_num) hq.1)
    (vPlusSq_quad_eq hq)).2.2.2

theorem isTimelikeGodunov2_psiMinus {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    isTimelikeGodunov2 (psiMinus qtilde) :=
  (equilibrium_of_vSq_pos (vMinusSq_pos hq) (lt_trans (by norm_num) hq.1) (vMinusSq_quad_eq hq)).1

theorem velV2_psiMinus_sq {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    velV2 (psiMinus qtilde) ^ 2 = vMinusSq qtilde :=
  (equilibrium_of_vSq_pos (vMinusSq_pos hq) (lt_trans (by norm_num) hq.1) (vMinusSq_quad_eq hq)).2.1

theorem velV2_psiMinus_pos {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    0 < velV2 (psiMinus qtilde) :=
  (equilibrium_of_vSq_pos (vMinusSq_pos hq) (lt_trans (by norm_num) hq.1)
    (vMinusSq_quad_eq hq)).2.2.1

theorem fluxVec_psiMinus_eq_zero {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    fluxVec (psiMinus qtilde) (Real.sqrt qtilde)⁻¹ 1 = 0 :=
  (equilibrium_of_vSq_pos (vMinusSq_pos hq) (lt_trans (by norm_num) hq.1)
    (vMinusSq_quad_eq hq)).2.2.2

theorem psiMinus_ne_psiPlus {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    psiMinus qtilde ≠ psiPlus qtilde := by
  intro heq
  have h1 : velV2 (psiMinus qtilde) ^ 2 = velV2 (psiPlus qtilde) ^ 2 := by rw [heq]
  rw [velV2_psiMinus_sq hq, velV2_psiPlus_sq hq] at h1
  linarith [(vPlusSq_mem_Ioo hq).2, half_lt_vMinusSq hq]

private lemma recover_normalized_of_vSq {qtilde : ℝ} (hq_pos : 0 < qtilde)
    {φ : Fin 2 → ℝ} (hφ : isTimelikeGodunov2 φ) (hf : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 = 0)
    {z : ℝ} (hz : 0 < z) (hvz : velV2 φ ^ 2 = z) :
    let c := Real.sqrt (Real.sqrt ((4 / 3 : ℝ) * z + (1 / 3 : ℝ)))
    φ = ![c * Real.sqrt (1 + z), c * Real.sqrt z] := by
  intro c
  have hf0 : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 0 = 0 := congrFun hf 0
  have hf1 : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 1 = 0 := congrFun hf 1
  rw [fluxVec_zero] at hf0
  rw [fluxVec_one] at hf1
  have hθ_pos : 0 < temp2 φ := temp2_pos hφ
  have hu_pos : 0 < velU2 φ := velU2_pos hφ
  have huv : velU2 φ ^ 2 = 1 + velV2 φ ^ 2 := velU2_sq_eq_one_add_velV2_sq hφ
  have hθ4 : temp2 φ ^ 4 * ((4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ)) = 1 := by linarith
  have hv_pos : 0 < velV2 φ := by
    by_contra hle
    have hv_le : velV2 φ ≤ 0 := not_lt.mp hle
    have hc_pos : 0 < (4 / 3 : ℝ) * temp2 φ ^ 4 * velU2 φ := by positivity
    have hnonpos : (4 / 3 : ℝ) * temp2 φ ^ 4 * velV2 φ * velU2 φ ≤ 0 := by nlinarith
    linarith [inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)]
  have hrad_pos : 0 < (4 / 3 : ℝ) * z + (1 / 3 : ℝ) := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hrad_pos)
  have hc_fourth : c ^ 4 = (4 / 3 : ℝ) * z + (1 / 3 : ℝ) := by
    have hc2 : c ^ 2 = Real.sqrt ((4 / 3 : ℝ) * z + (1 / 3 : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = _ := by rw [hc2, Real.sq_sqrt hrad_pos.le]
  have hθ_eq : temp2 φ = c⁻¹ := by
    have h4 : temp2 φ ^ 4 = (c⁻¹) ^ 4 := by
      have : temp2 φ ^ 4 * c ^ 4 = 1 := by rw [hc_fourth, ← hvz]; exact hθ4
      field_simp [hc_pos.ne'] at this ⊢
      linarith
    have heq2 : (temp2 φ ^ 2) ^ 2 = (c⁻¹ ^ 2) ^ 2 := by linear_combination h4
    have hsq2 : temp2 φ ^ 2 = c⁻¹ ^ 2 := (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp heq2
    exact (sq_eq_sq₀ hθ_pos.le (inv_nonneg.mpr hc_pos.le)).mp hsq2
  have hv_eq : velV2 φ = Real.sqrt z :=
    (sq_eq_sq₀ hv_pos.le (Real.sqrt_nonneg z)).mp (hvz.trans (Real.sq_sqrt hz.le).symm)
  have hu_eq : velU2 φ = Real.sqrt (1 + z) := by
    refine (sq_eq_sq₀ hu_pos.le (Real.sqrt_nonneg (1 + z))).mp ?_
    rw [huv, hvz, Real.sq_sqrt (by linarith)]
  have hφ0 : φ 0 = c * Real.sqrt (1 + z) := by
    have : temp2 φ * φ 0 = Real.sqrt (1 + z) := hu_eq
    rw [hθ_eq] at this
    calc φ 0 = c * (c⁻¹ * φ 0) := by field_simp [hc_pos.ne']
      _ = c * Real.sqrt (1 + z) := by rw [this]
  have hφ1 : φ 1 = c * Real.sqrt z := by
    have : temp2 φ * φ 1 = Real.sqrt z := hv_eq
    rw [hθ_eq] at this
    calc φ 1 = c * (c⁻¹ * φ 1) := by field_simp [hc_pos.ne']
      _ = c * Real.sqrt z := by rw [this]
  ext i
  fin_cases i
  · exact hφ0
  · exact hφ1

private lemma normalized_vSq_quad_eq {qtilde : ℝ} (hq_pos : 0 < qtilde)
    {φ : Fin 2 → ℝ} (hφ : isTimelikeGodunov2 φ) (hf : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 = 0) :
    0 < velV2 φ ^ 2 ∧
      16 * (1 - qtilde) * (velV2 φ ^ 2) ^ 2 + 8 * (1 - 2 * qtilde) * (velV2 φ ^ 2) + 1 = 0 := by
  have hf0 : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 0 = 0 := congrFun hf 0
  have hf1 : fluxVec φ (Real.sqrt qtilde)⁻¹ 1 1 = 0 := congrFun hf 1
  rw [fluxVec_zero] at hf0
  rw [fluxVec_one] at hf1
  have hθ_pos : 0 < temp2 φ := temp2_pos hφ
  have hu_pos : 0 < velU2 φ := velU2_pos hφ
  have huv : velU2 φ ^ 2 = 1 + velV2 φ ^ 2 := velU2_sq_eq_one_add_velV2_sq hφ
  have hθ4 : temp2 φ ^ 4 * ((4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ)) = 1 := by linarith
  have hprod : (4 / 3 : ℝ) * temp2 φ ^ 4 * velV2 φ * velU2 φ = (Real.sqrt qtilde)⁻¹ := by
    linarith
  have hv_pos : 0 < velV2 φ := by
    by_contra hle
    have hv_le : velV2 φ ≤ 0 := not_lt.mp hle
    have hc_pos : 0 < (4 / 3 : ℝ) * temp2 φ ^ 4 * velU2 φ := by positivity
    have hnonpos : (4 / 3 : ℝ) * temp2 φ ^ 4 * velV2 φ * velU2 φ ≤ 0 := by nlinarith
    linarith [inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)]
  refine ⟨sq_pos_of_pos hv_pos, ?_⟩
  have hsq_q : Real.sqrt qtilde ^ 2 = qtilde := Real.sq_sqrt hq_pos.le
  have hsq_eq :
      ((4 / 3 : ℝ) * temp2 φ ^ 4 * velV2 φ * velU2 φ) ^ 2 = qtilde⁻¹ := by
    rw [hprod, inv_pow, hsq_q]
  have hden_ne : (4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ) ≠ 0 := by positivity
  have htheta_eq : temp2 φ ^ 4 = ((4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hθ4
  rw [htheta_eq] at hsq_eq
  have hsq_simp :
      (16 / 9 : ℝ) * (((4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ))⁻¹) ^ 2 *
        velV2 φ ^ 2 * (1 + velV2 φ ^ 2) = qtilde⁻¹ := by
    linear_combination hsq_eq -
      ((16 / 9 : ℝ) * (((4 / 3 : ℝ) * velV2 φ ^ 2 + (1 / 3 : ℝ))⁻¹) ^ 2 * velV2 φ ^ 2) * huv
  field_simp [hden_ne, hq_pos.ne'] at hsq_simp
  linarith

/-- Normalized equilibrium characterization for $\tilde{q} \in (3/4, 1)$ and $q^1 = 1$:
on $\Psi$, $F(\psi, (\tilde{q}^{-1/2}, 1)) = 0$ if and only if $\psi = \psi_-(\tilde{q})$ or
$\psi = \psi_+(\tilde{q})$. -/
theorem fluxVec_eq_zero_iff_normalized {qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1)
    {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    fluxVec ψ (Real.sqrt qtilde)⁻¹ 1 = 0 ↔ ψ = psiMinus qtilde ∨ ψ = psiPlus qtilde := by
  have hq_pos : 0 < qtilde := lt_trans (by norm_num) hq.1
  constructor
  · intro hf
    obtain ⟨hz, hquad⟩ := normalized_vSq_quad_eq hq_pos hψ hf
    have hfactor :
        16 * (1 - qtilde) * (velV2 ψ ^ 2 - vMinusSq qtilde) *
          (velV2 ψ ^ 2 - vPlusSq qtilde) = 0 := by
      have hdisc_pos : 0 < qtilde * (4 * qtilde - 3) := by nlinarith [hq.1, hq.2]
      rw [vMinusSq_def, vPlusSq_def]
      have h1q : 1 - qtilde ≠ 0 := by linarith [hq.2]
      field_simp [h1q]
      set s := Real.sqrt (qtilde * (qtilde * 4 - 3))
      have hs : s ^ 2 = qtilde * (4 * qtilde - 3) := by
        dsimp [s]; rw [show qtilde * 4 = 4 * qtilde by ring]; exact Real.sq_sqrt hdisc_pos.le
      ring_nf
      rw [hs]
      linear_combination 16 * (1 - qtilde) * hquad
    have h16_ne : 16 * (1 - qtilde) ≠ 0 := by linarith [hq.2]
    have hv_cases : velV2 ψ ^ 2 = vMinusSq qtilde ∨ velV2 ψ ^ 2 = vPlusSq qtilde := by
      rcases mul_eq_zero.mp hfactor with hleft | hright
      · left
        rcases mul_eq_zero.mp hleft with h0 | hm
        · exact absurd h0 h16_ne
        · linarith
      · right
        linarith
    rcases hv_cases with hm | hp
    · exact Or.inl (recover_normalized_of_vSq hq_pos hψ hf (vMinusSq_pos hq) hm)
    · exact Or.inr (recover_normalized_of_vSq hq_pos hψ hf (vPlusSq_pos hq) hp)
  · rintro (rfl | rfl)
    · exact fluxVec_psiMinus_eq_zero hq
    · exact fluxVec_psiPlus_eq_zero hq

end NormalizedEquilibria

/-! ### 2. Reflection & Scaling Symmetries, Unnormalized Lemma 1, Erratum #2, and Euler Lax Shock -/

section UnnormalizedRestPoints

/-- Spatial velocity reflection $(\psi^0, \psi^1) \mapsto (\psi^0, -\psi^1)$ on $\mathbb{R}^2$. -/
def reflectPlanar (ψ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![ψ 0, -ψ 1]

@[simp, grind =]
theorem reflectPlanar_zero (ψ : Fin 2 → ℝ) : reflectPlanar ψ 0 = ψ 0 := rfl

@[simp, grind =]
theorem reflectPlanar_one (ψ : Fin 2 → ℝ) : reflectPlanar ψ 1 = -ψ 1 := rfl

@[simp]
theorem reflectPlanar_involutive (ψ : Fin 2 → ℝ) : reflectPlanar (reflectPlanar ψ) = ψ := by
  ext i
  fin_cases i <;> simp

theorem reflectPlanar_injective : Function.Injective reflectPlanar := by
  intro ψ₁ ψ₂ h
  have := congrArg reflectPlanar h
  simpa using this

theorem isTimelikeGodunov2_reflectPlanar_iff (ψ : Fin 2 → ℝ) :
    isTimelikeGodunov2 (reflectPlanar ψ) ↔ isTimelikeGodunov2 ψ := by
  simp [isTimelikeGodunov2_iff]

theorem temp2_reflectPlanar (ψ : Fin 2 → ℝ) : temp2 (reflectPlanar ψ) = temp2 ψ := by
  simp [temp2_def]

theorem velU2_reflectPlanar (ψ : Fin 2 → ℝ) : velU2 (reflectPlanar ψ) = velU2 ψ := by
  simp [velU2_def, temp2_reflectPlanar]

theorem velV2_reflectPlanar (ψ : Fin 2 → ℝ) : velV2 (reflectPlanar ψ) = -velV2 ψ := by
  simp [velV2_def, temp2_reflectPlanar]

theorem fluxVec_reflectPlanar_eq_zero_iff (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) :
    fluxVec (reflectPlanar ψ) (-q0) q1 = 0 ↔ fluxVec ψ q0 q1 = 0 := by
  have h0 : fluxVec (reflectPlanar ψ) (-q0) q1 0 = -fluxVec ψ q0 q1 0 := by
    simp only [fluxVec_zero, temp2_reflectPlanar, velV2_reflectPlanar, velU2_reflectPlanar]
    ring
  have h1 : fluxVec (reflectPlanar ψ) (-q0) q1 1 = fluxVec ψ q0 q1 1 := by
    simp only [fluxVec_one, temp2_reflectPlanar, velV2_reflectPlanar]
    ring
  constructor
  · intro h
    ext i
    fin_cases i
    · change fluxVec ψ q0 q1 0 = 0
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      rw [h0] at this
      linarith
    · change fluxVec ψ q0 q1 1 = 0
      have := congrFun h 1
      simp only [Pi.zero_apply] at this
      rwa [h1] at this
  · intro h
    ext i
    fin_cases i
    · change fluxVec (reflectPlanar ψ) (-q0) q1 0 = 0
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      rw [h0, this, neg_zero]
    · change fluxVec (reflectPlanar ψ) (-q0) q1 1 = 0
      have := congrFun h 1
      simp only [Pi.zero_apply] at this
      rw [h1, this]

theorem eulerCharSpeedMinus_reflectPlanar (ψ : Fin 2 → ℝ) :
    eulerCharSpeedMinus (reflectPlanar ψ) = -eulerCharSpeedPlus ψ := by
  simp only [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def, velU2_reflectPlanar,
    velV2_reflectPlanar]
  ring

theorem eulerCharSpeedPlus_reflectPlanar (ψ : Fin 2 → ℝ) :
    eulerCharSpeedPlus (reflectPlanar ψ) = -eulerCharSpeedMinus ψ := by
  simp only [eulerCharSpeedPlus_def, eulerCharSpeedMinus_def, velU2_reflectPlanar,
    velV2_reflectPlanar]
  ring

theorem isTimelikeGodunov2_smul_iff {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    isTimelikeGodunov2 (c • ψ) ↔ isTimelikeGodunov2 ψ := by
  simp only [isTimelikeGodunov2_iff, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
  exact mul_lt_mul_iff_right₀ hc

theorem temp2_smul {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    temp2 (c • ψ) = c⁻¹ * temp2 ψ := by
  rw [temp2_def, temp2_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsq : (c * ψ 0) ^ 2 - (c * ψ 1) ^ 2 = c ^ 2 * (ψ 0 ^ 2 - ψ 1 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv]

theorem velU2_smul {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    velU2 (c • ψ) = velU2 ψ := by
  simp only [velU2_def, temp2_smul hc, Pi.smul_apply, smul_eq_mul]
  have h : c⁻¹ * temp2 ψ * (c * ψ 0) = (c⁻¹ * c) * (temp2 ψ * ψ 0) := by ring
  rw [h, inv_mul_cancel₀ hc.ne', one_mul]

theorem velV2_smul {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    velV2 (c • ψ) = velV2 ψ := by
  simp only [velV2_def, temp2_smul hc, Pi.smul_apply, smul_eq_mul]
  have h : c⁻¹ * temp2 ψ * (c * ψ 1) = (c⁻¹ * c) * (temp2 ψ * ψ 1) := by ring
  rw [h, inv_mul_cancel₀ hc.ne', one_mul]

theorem fluxVec_smul_eq_zero_iff {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) :
    fluxVec (c • ψ) (c ^ (-4 : ℤ) * q0) (c ^ (-4 : ℤ) * q1) = 0 ↔ fluxVec ψ q0 q1 = 0 := by
  have hc4 : c ^ (-4 : ℤ) = (c⁻¹) ^ 4 := by
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hc4_pos : 0 < c ^ (-4 : ℤ) := by positivity
  have h0 : fluxVec (c • ψ) (c ^ (-4 : ℤ) * q0) (c ^ (-4 : ℤ) * q1) 0 =
      c ^ (-4 : ℤ) * fluxVec ψ q0 q1 0 := by
    simp only [fluxVec_zero, temp2_smul hc, velV2_smul hc, velU2_smul hc, hc4]
    ring
  have h1 : fluxVec (c • ψ) (c ^ (-4 : ℤ) * q0) (c ^ (-4 : ℤ) * q1) 1 =
      c ^ (-4 : ℤ) * fluxVec ψ q0 q1 1 := by
    simp only [fluxVec_one, temp2_smul hc, velV2_smul hc, hc4]
    ring
  constructor
  · intro h
    ext i
    fin_cases i
    · change fluxVec ψ q0 q1 0 = 0
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      rw [h0] at this
      exact (mul_eq_zero.mp this).resolve_left hc4_pos.ne'
    · change fluxVec ψ q0 q1 1 = 0
      have := congrFun h 1
      simp only [Pi.zero_apply] at this
      rw [h1] at this
      exact (mul_eq_zero.mp this).resolve_left hc4_pos.ne'
  · intro h
    ext i
    fin_cases i
    · change fluxVec (c • ψ) (c ^ (-4 : ℤ) * q0) (c ^ (-4 : ℤ) * q1) 0 = 0
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      rw [h0, this, mul_zero]
    · change fluxVec (c • ψ) (c ^ (-4 : ℤ) * q0) (c ^ (-4 : ℤ) * q1) 1 = 0
      have := congrFun h 1
      simp only [Pi.zero_apply] at this
      rw [h1, this, mul_zero]

theorem eulerCharSpeedMinus_smul {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    eulerCharSpeedMinus (c • ψ) = eulerCharSpeedMinus ψ := by
  simp [eulerCharSpeedMinus_def, velU2_smul hc, velV2_smul hc]

theorem eulerCharSpeedPlus_smul {c : ℝ} (hc : 0 < c) (ψ : Fin 2 → ℝ) :
    eulerCharSpeedPlus (c • ψ) = eulerCharSpeedPlus ψ := by
  simp [eulerCharSpeedPlus_def, velU2_smul hc, velV2_smul hc]

/-- Set of planar Godunov rest points $\{\psi \in \Psi : F(\psi, q) = 0\}$ for arbitrary flux
parameters $(q^0, q^1) \in \mathbb{R}^2$. -/
def restPointSet (q0 q1 : ℝ) : Set (Fin 2 → ℝ) :=
  {ψ | isTimelikeGodunov2 ψ ∧ fluxVec ψ q0 q1 = 0}

theorem mem_restPointSet_iff (q0 q1 : ℝ) (ψ : Fin 2 → ℝ) :
    ψ ∈ restPointSet q0 q1 ↔ isTimelikeGodunov2 ψ ∧ fluxVec ψ q0 q1 = 0 := Iff.rfl

private lemma q1_pos_of_mem_restPointSet {q0 q1 : ℝ} {ψ : Fin 2 → ℝ}
    (hψ : ψ ∈ restPointSet q0 q1) : 0 < q1 := by
  have hθ : 0 < temp2 ψ := temp2_pos hψ.1
  have hf1 : fluxVec ψ q0 q1 1 = 0 := congrFun hψ.2 1
  rw [fluxVec_one] at hf1
  have hq1 : q1 = temp2 ψ ^ 4 * ((4 / 3 : ℝ) * velV2 ψ ^ 2 + (1 / 3 : ℝ)) := by linarith
  rw [hq1]
  positivity

private lemma normalized_subsingleton_of_not_Ioo {qtilde : ℝ} (hq_pos : 0 < qtilde)
    (hnot : ¬ qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    {φ : Fin 2 → ℝ | isTimelikeGodunov2 φ ∧ fluxVec φ (Real.sqrt qtilde)⁻¹ 1 = 0}.Subsingleton := by
  intro φ₁ h₁ φ₂ h₂
  obtain ⟨hz1, hq1⟩ := normalized_vSq_quad_eq hq_pos h₁.1 h₁.2
  obtain ⟨hz2, hq2⟩ := normalized_vSq_quad_eq hq_pos h₂.1 h₂.2
  set z₁ := velV2 φ₁ ^ 2
  set z₂ := velV2 φ₂ ^ 2
  have hz_eq : z₁ = z₂ := by
    rcases le_or_gt qtilde (3 / 4 : ℝ) with hle | hgt
    · have h1 : (4 * z₁ + 1) ^ 2 = 16 * qtilde * z₁ * (z₁ + 1) := by linarith
      have h2 : (4 * z₂ + 1) ^ 2 = 16 * qtilde * z₂ * (z₂ + 1) := by linarith
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hz1' : (2 * z₁ - 1) ^ 2 = 0 := by linarith
        have hz2' : (2 * z₂ - 1) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hz1', sq_eq_zero_iff.mp hz2']
      · exfalso
        have hpos1 : 0 < 16 * ((3 / 4 : ℝ) - qtilde) * z₁ * (z₁ + 1) := by positivity
        nlinarith [sq_nonneg (2 * z₁ - 1)]
    · have hge1 : 1 ≤ qtilde := by
        by_contra hlt1
        exact hnot ⟨hgt, not_le.mp hlt1⟩
      rcases eq_or_lt_of_le hge1 with rfl | hgt1
      · linarith
      · have hdiff : (z₁ - z₂) * (16 * (1 - qtilde) * (z₁ + z₂) + 8 * (1 - 2 * qtilde)) = 0 := by
          linear_combination hq1 - hq2
        rcases mul_eq_zero.mp hdiff with hzsub | hlin
        · exact sub_eq_zero.mp hzsub
        · exfalso
          have hneg : 16 * (1 - qtilde) * (z₁ + z₂) + 8 * (1 - 2 * qtilde) < 0 := by
            have h1 : 16 * (1 - qtilde) * (z₁ + z₂) ≤ 0 := by nlinarith
            linarith
          exact hneg.ne hlin
  exact (recover_normalized_of_vSq hq_pos h₁.1 h₁.2 hz1 rfl).trans
    (recover_normalized_of_vSq hq_pos h₂.1 h₂.2 hz1 hz_eq.symm).symm

private lemma restPointSet_zero_subsingleton {q1 : ℝ} (hq1_pos : 0 < q1) :
    (restPointSet 0 q1).Subsingleton := by
  set c : ℝ := Real.sqrt (Real.sqrt q1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq1_pos)
  have hc4 : c ^ 4 = q1 := by
    have hc2 : c ^ 2 = Real.sqrt q1 := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = Real.sqrt q1 ^ 2 := by rw [hc2]
      _ = q1 := Real.sq_sqrt hq1_pos.le
  have hq1_scale : c ^ (-4 : ℤ) * q1 = 1 := by
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, hc4,
      inv_mul_cancel₀ hq1_pos.ne']
  have huniq : ∀ x : Fin 2 → ℝ, x ∈ restPointSet 0 q1 →
      c • x = ![(Real.sqrt (Real.sqrt 3))⁻¹, 0] := by
    intro x hx
    have hfx : fluxVec (c • x) 0 1 = 0 := by
      have := (fluxVec_smul_eq_zero_iff hc_pos x 0 q1).mpr hx.2
      rwa [mul_zero, hq1_scale] at this
    have hx' := (isTimelikeGodunov2_smul_iff hc_pos x).mpr hx.1
    have hvx0 : velV2 (c • x) = 0 := by
      have h0 := congrFun hfx 0
      simp only [Pi.zero_apply] at h0
      rw [fluxVec_zero, add_zero] at h0
      have hθ := temp2_pos hx'
      have hu := velU2_pos hx'
      rcases mul_eq_zero.mp h0 with hleft | hu0
      · rcases mul_eq_zero.mp hleft with hc0 | hv0
        · exfalso
          have : -(4 / 3 : ℝ) * temp2 (c • x) ^ 4 ≠ 0 := by positivity
          exact this hc0
        · exact hv0
      · exact absurd hu0 hu.ne'
    have hx1 : (c • x) 1 = 0 := by
      have := hvx0; rw [velV2_def] at this
      exact (mul_eq_zero.mp this).resolve_left (temp2_pos hx').ne'
    have hθx : temp2 (c • x) ^ 4 = 3 := by
      have h1 := congrFun hfx 1
      simp only [Pi.zero_apply] at h1
      rw [fluxVec_one, hvx0] at h1
      linarith
    have hx0_pos : 0 < (c • x) 0 := zero_lt_first_of_isTimelikeGodunov2 hx'
    have htx : temp2 (c • x) = ((c • x) 0)⁻¹ := by
      rw [temp2_def, hx1]
      have hsub0 : (c • x) 0 ^ 2 - (0 : ℝ) ^ 2 = (c • x) 0 ^ 2 := by ring
      rw [hsub0, Real.sqrt_sq hx0_pos.le]
    have h0eq : (c • x) 0 = (Real.sqrt (Real.sqrt 3))⁻¹ := by
      have hs1 : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hs2 : Real.sqrt (Real.sqrt 3) ^ 4 = 3 := by
        calc Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 := by ring
          _ = Real.sqrt 3 ^ 2 := by rw [hs1]
          _ = 3 := Real.sq_sqrt (by norm_num)
      have h4 : ((c • x) 0) ^ 4 = ((Real.sqrt (Real.sqrt 3))⁻¹) ^ 4 := by
        rw [htx] at hθx
        field_simp [hx0_pos.ne'] at hθx
        rw [inv_pow, hs2]
        calc ((c • x) 0) ^ 4 = (1 / 3 : ℝ) * (((c • x) 0) ^ 4 * 3) := by ring
          _ = (1 / 3 : ℝ) * 1 := by rw [← hθx]
          _ = 3⁻¹ := by ring
      have h2 : (((c • x) 0) ^ 2) ^ 2 = (((Real.sqrt (Real.sqrt 3))⁻¹) ^ 2) ^ 2 := by
        linear_combination h4
      exact (sq_eq_sq₀ hx0_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
        ((sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp h2)
    ext i
    fin_cases i
    · exact h0eq
    · exact hx1
  intro x hx y hy
  exact smul_right_injective (Fin 2 → ℝ) hc_pos.ne' ((huniq x hx).trans (huniq y hy).symm)

private lemma restPointSet_reflect_eq (q0 q1 : ℝ) :
    restPointSet (-q0) q1 = reflectPlanar '' restPointSet q0 q1 := by
  ext ψ
  simp only [mem_restPointSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hψ, hf⟩
    refine ⟨reflectPlanar ψ, ⟨(isTimelikeGodunov2_reflectPlanar_iff ψ).mpr hψ, ?_⟩,
      reflectPlanar_involutive ψ⟩
    exact (fluxVec_reflectPlanar_eq_zero_iff (reflectPlanar ψ) q0 q1).mp (by simpa using hf)
  · rintro ⟨φ, ⟨hφ, hf⟩, rfl⟩
    exact ⟨(isTimelikeGodunov2_reflectPlanar_iff φ).mpr hφ,
      (fluxVec_reflectPlanar_eq_zero_iff φ q0 q1).mpr hf⟩

private lemma restPointSet_eq_pair_of_pos {q0 q1 : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hlo : q1 ^ 2 < q0 ^ 2) (hhi : q0 ^ 2 < (4 / 3 : ℝ) * q1 ^ 2) :
    let qtilde : ℝ := (q1 / q0) ^ 2
    let c : ℝ := (Real.sqrt (Real.sqrt q1))⁻¹
    qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧ 0 < c ∧
      c • psiMinus qtilde ≠ c • psiPlus qtilde ∧
      restPointSet q0 q1 = {c • psiMinus qtilde, c • psiPlus qtilde} := by
  intro qtilde c
  have hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [qtilde]; rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hq0)]; linarith
    · dsimp [qtilde]; rw [div_pow, div_lt_one (sq_pos_of_pos hq0)]; exact hlo
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq1))
  set cinv : ℝ := Real.sqrt (Real.sqrt q1)
  have hcinv_pos : 0 < cinv := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq1)
  have hcinvc : c * cinv = 1 := inv_mul_cancel₀ hcinv_pos.ne'
  have hq1_eq : cinv ^ 4 = q1 := by
    have hc2 : cinv ^ 2 = Real.sqrt q1 := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc cinv ^ 4 = (cinv ^ 2) ^ 2 := by ring
      _ = Real.sqrt q1 ^ 2 := by rw [hc2]
      _ = q1 := Real.sq_sqrt hq1.le
  have hc4 : c ^ (-4 : ℤ) = q1 := by
    change (cinv⁻¹) ^ (-4 : ℤ) = q1
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv, hq1_eq]
  have hcinv4 : cinv ^ (-4 : ℤ) = q1⁻¹ := by
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, hq1_eq]
  have hsqrt_qtilde : (Real.sqrt qtilde)⁻¹ = q0 / q1 := by
    have hdiv : Real.sqrt qtilde = |q1 / q0| := Real.sqrt_sq_eq_abs (q1 / q0)
    rw [hdiv, abs_div, abs_of_pos hq1, abs_of_pos hq0, inv_div]
  have hq0_eq : q0 = c ^ (-4 : ℤ) * (Real.sqrt qtilde)⁻¹ := by
    rw [hc4, hsqrt_qtilde]; field_simp [hq1.ne']
  have hq1_scale : q1 = c ^ (-4 : ℤ) * 1 := by rw [hc4, mul_one]
  refine ⟨hq, hc_pos,
    fun heq ↦ psiMinus_ne_psiPlus hq (smul_right_injective (Fin 2 → ℝ) hc_pos.ne' heq), ?_⟩
  ext ψ
  rw [mem_restPointSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have htim : isTimelikeGodunov2 ψ ↔ isTimelikeGodunov2 (cinv • ψ) :=
    (isTimelikeGodunov2_smul_iff hcinv_pos ψ).symm
  have hflx : fluxVec ψ q0 q1 = 0 ↔ fluxVec (cinv • ψ) (Real.sqrt qtilde)⁻¹ 1 = 0 := by
    have h1 : cinv ^ (-4 : ℤ) * q0 = (Real.sqrt qtilde)⁻¹ := by
      rw [hcinv4, hsqrt_qtilde]; ring
    have h2 : cinv ^ (-4 : ℤ) * q1 = 1 := by
      rw [hcinv4, inv_mul_cancel₀ hq1.ne']
    rw [← fluxVec_smul_eq_zero_iff hcinv_pos ψ q0 q1, h1, h2]
  constructor
  · rintro ⟨hψ, hf⟩
    rcases (fluxVec_eq_zero_iff_normalized hq (htim.mp hψ)).mp (hflx.mp hf) with hm | hp
    · left
      have h1 : c • (cinv • ψ) = c • psiMinus qtilde := congrArg (fun x ↦ c • x) hm
      rwa [smul_smul, hcinvc, one_smul] at h1
    · right
      have h1 : c • (cinv • ψ) = c • psiPlus qtilde := congrArg (fun x ↦ c • x) hp
      rwa [smul_smul, hcinvc, one_smul] at h1
  · rintro (rfl | rfl)
    · exact ⟨(isTimelikeGodunov2_smul_iff hc_pos _).mpr (isTimelikeGodunov2_psiMinus hq),
        by rw [hq0_eq, hq1_scale,
          fluxVec_smul_eq_zero_iff hc_pos]; exact fluxVec_psiMinus_eq_zero hq⟩
    · exact ⟨(isTimelikeGodunov2_smul_iff hc_pos _).mpr (isTimelikeGodunov2_psiPlus hq),
        by rw [hq0_eq, hq1_scale,
          fluxVec_smul_eq_zero_iff hc_pos]; exact fluxVec_psiPlus_eq_zero hq⟩

/-- **Sharp Unnormalized Lemma 1 (, repaired bound)**:
System $F(\psi, q) = 0$ admits more than one rest point in the planar Godunov state space $\Psi$
if and only if $q^1 > 0$ and $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$. -/
theorem restPointSet_nontrivial_iff (q0 q1 : ℝ) :
    (restPointSet q0 q1).Nontrivial ↔
      0 < q1 ∧ q1 ^ 2 < q0 ^ 2 ∧ q0 ^ 2 < (4 / 3 : ℝ) * q1 ^ 2 := by
  constructor
  · rintro ⟨ψ₁, h₁, ψ₂, h₂, hne⟩
    have hq1_pos : 0 < q1 := q1_pos_of_mem_restPointSet h₁
    by_cases hq0 : q0 = 0
    · exfalso
      rw [hq0] at h₁ h₂
      exact hne (restPointSet_zero_subsingleton hq1_pos h₁ h₂)
    · set qtilde : ℝ := (q1 / q0) ^ 2
      have hqtilde_pos : 0 < qtilde := by positivity
      have hqtilde_mem : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
        by_contra hnot
        have hsubN := normalized_subsingleton_of_not_Ioo hqtilde_pos hnot
        set c : ℝ := Real.sqrt (Real.sqrt q1)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq1_pos)
        have hq1_eq : c ^ 4 = q1 := by
          have hc2 : c ^ 2 = Real.sqrt q1 := Real.sq_sqrt (Real.sqrt_nonneg _)
          calc c ^ 4 = (c ^ 2) ^ 2 := by ring
            _ = Real.sqrt q1 ^ 2 := by rw [hc2]
            _ = q1 := Real.sq_sqrt hq1_pos.le
        have hcz : c ^ (-4 : ℤ) = q1⁻¹ := by
          rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, hq1_eq]
        have hq1_scale : c ^ (-4 : ℤ) * q1 = 1 := by
          rw [hcz, inv_mul_cancel₀ hq1_pos.ne']
        have hsqrt_qtilde : (Real.sqrt qtilde)⁻¹ = |q0| / q1 := by
          have hdiv : Real.sqrt qtilde = |q1 / q0| := Real.sqrt_sq_eq_abs (q1 / q0)
          rw [hdiv, abs_div, abs_of_pos hq1_pos, inv_div]
        rcases lt_or_gt_of_ne hq0 with hq0_neg | hq0_pos
        · have habs : |q0| = -q0 := abs_of_neg hq0_neg
          have hmem : ∀ {ψ : Fin 2 → ℝ}, ψ ∈ restPointSet q0 q1 →
              reflectPlanar (c • ψ) ∈
                {φ : Fin 2 → ℝ | isTimelikeGodunov2 φ ∧ fluxVec φ (Real.sqrt qtilde)⁻¹ 1 = 0} := by
            intro ψ hψ
            refine ⟨(isTimelikeGodunov2_reflectPlanar_iff _).mpr
              ((isTimelikeGodunov2_smul_iff hc_pos ψ).mpr hψ.1), ?_⟩
            rw [hsqrt_qtilde, habs]
            have hs := (fluxVec_smul_eq_zero_iff hc_pos ψ q0 q1).mpr hψ.2
            rw [hq1_scale, hcz, show q1⁻¹ * q0 = q0 / q1 by ring] at hs
            rw [show -q0 / q1 = -(q0 / q1) by ring]
            exact (fluxVec_reflectPlanar_eq_zero_iff _ _ _).mpr hs
          exact hne (smul_right_injective (Fin 2 → ℝ) hc_pos.ne'
            (reflectPlanar_injective (hsubN (hmem h₁) (hmem h₂))))
        · have habs : |q0| = q0 := abs_of_pos hq0_pos
          have hmem : ∀ {ψ : Fin 2 → ℝ}, ψ ∈ restPointSet q0 q1 →
              c • ψ ∈
                {φ : Fin 2 → ℝ | isTimelikeGodunov2 φ ∧ fluxVec φ (Real.sqrt qtilde)⁻¹ 1 = 0} := by
            intro ψ hψ
            refine ⟨(isTimelikeGodunov2_smul_iff hc_pos ψ).mpr hψ.1, ?_⟩
            rw [hsqrt_qtilde, habs]
            have hs := (fluxVec_smul_eq_zero_iff hc_pos ψ q0 q1).mpr hψ.2
            rwa [hq1_scale, hcz, show q1⁻¹ * q0 = q0 / q1 by ring] at hs
          exact hne (smul_right_injective (Fin 2 → ℝ) hc_pos.ne' (hsubN (hmem h₁) (hmem h₂)))
      refine ⟨hq1_pos, ?_, ?_⟩
      · have hlt := hqtilde_mem.2
        dsimp [qtilde] at hlt
        rw [div_pow, div_lt_one (sq_pos_of_ne_zero hq0)] at hlt
        exact hlt
      · have hgt := hqtilde_mem.1
        dsimp [qtilde] at hgt
        rw [div_pow, lt_div_iff₀ (sq_pos_of_ne_zero hq0)] at hgt
        linarith
  · rintro ⟨hq1_pos, hlo, hhi⟩
    have hq0_ne : q0 ≠ 0 := sq_pos_iff.mp (lt_trans (sq_pos_of_pos hq1_pos) hlo)
    rcases lt_or_gt_of_ne hq0_ne with hq0_neg | hq0_pos
    · obtain ⟨_, _, hne, hset⟩ :=
        restPointSet_eq_pair_of_pos (neg_pos.mpr hq0_neg) hq1_pos (by rw [neg_sq]; exact hlo)
          (by rw [neg_sq]; exact hhi)
      have hset' : restPointSet q0 q1 =
          {reflectPlanar ((Real.sqrt (Real.sqrt q1))⁻¹ • psiMinus ((q1 / (-q0)) ^ 2)),
           reflectPlanar ((Real.sqrt (Real.sqrt q1))⁻¹ • psiPlus ((q1 / (-q0)) ^ 2))} := by
        rw [show q0 = -(-q0) by ring, restPointSet_reflect_eq, hset]
        simp [Set.image_insert_eq, Set.image_singleton]
      have hmem1 : reflectPlanar ((Real.sqrt (Real.sqrt q1))⁻¹ • psiMinus ((q1 / (-q0)) ^ 2)) ∈
          restPointSet q0 q1 := by rw [hset']; exact Set.mem_insert _ _
      have hmem2 : reflectPlanar ((Real.sqrt (Real.sqrt q1))⁻¹ • psiPlus ((q1 / (-q0)) ^ 2)) ∈
          restPointSet q0 q1 := by rw [hset']; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact ⟨_, hmem1, _, hmem2, fun heq ↦ hne (reflectPlanar_injective heq)⟩
    · obtain ⟨_, _, hne, hset⟩ := restPointSet_eq_pair_of_pos hq0_pos hq1_pos hlo hhi
      have hmem1 : (Real.sqrt (Real.sqrt q1))⁻¹ • psiMinus ((q1 / q0) ^ 2) ∈
          restPointSet q0 q1 := by rw [hset]; exact Set.mem_insert _ _
      have hmem2 : (Real.sqrt (Real.sqrt q1))⁻¹ • psiPlus ((q1 / q0) ^ 2) ∈
          restPointSet q0 q1 := by rw [hset]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact ⟨_, hmem1, _, hmem2, hne⟩

/-- **Erratum #2 Counterexample (`OscillatingShocks.tex`, Lemma 1 ,
line 166)**: At $(q^0, q^1) = (\sqrt{5}/2, 1)$ (corresponding to $\tilde{q} = (q^1/q^0)^2 = 4/5
\in (3/4, 1)$), `restPointSet (Real.sqrt 5 / 2) 1` is nontrivial (containing both
`psiMinus (4 / 5)` and `psiPlus (4 / 5)`), while $(q^0)^2 = 5/4 > 2/\sqrt{3} = \sqrt{4/3}$,
refuting the printed upper bound $(q^0)^2 < \frac{2}{\sqrt{3}}(q^1)^2$ and confirming the sharp
upper bound $(q^0)^2 < \frac{4}{3}(q^1)^2$ (`README.md#formalization-notes`). -/
theorem lemmaRestPoints_bound_counterexample :
    (restPointSet (Real.sqrt 5 / 2) 1).Nontrivial ∧
      0 < (1 : ℝ) ∧
      (1 : ℝ) ^ 2 < (Real.sqrt 5 / 2) ^ 2 ∧
      ¬ ((Real.sqrt 5 / 2) ^ 2 < (2 / Real.sqrt 3) * (1 : ℝ) ^ 2) ∧
      (Real.sqrt 5 / 2) ^ 2 < (4 / 3 : ℝ) * (1 : ℝ) ^ 2 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by rw [div_pow, hs5]; norm_num
  have hlo : (1 : ℝ) ^ 2 < (Real.sqrt 5 / 2) ^ 2 := by rw [hsq]; norm_num
  have hhi : (Real.sqrt 5 / 2) ^ 2 < (4 / 3 : ℝ) * (1 : ℝ) ^ 2 := by rw [hsq]; norm_num
  refine ⟨(restPointSet_nontrivial_iff (Real.sqrt 5 / 2) 1).mpr ⟨one_pos, hlo, hhi⟩,
    one_pos, hlo, ?_, hhi⟩
  rw [hsq, not_lt]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [one_pow, mul_one, div_le_iff₀ hs3_pos]
  have hle_sq : (2 : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, hs3_sq]
    norm_num
  exact le_of_sq_le_sq hle_sq (by positivity)

private lemma eulerCharSpeeds_of_vSq_lt_half {ψ : Fin 2 → ℝ}
    (hψ : isTimelikeGodunov2 ψ) (hv_pos : 0 < velV2 ψ) (hv_hi : velV2 ψ ^ 2 < 1 / 2) :
    eulerCharSpeedMinus ψ < 0 ∧ 0 < eulerCharSpeedPlus ψ := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have hu_pos : 0 < velU2 ψ := velU2_pos hψ
  have hden_pos : 0 < 2 * velV2 ψ ^ 2 + 3 := by positivity
  have hsq_lt : (2 * velU2 ψ * velV2 ψ) ^ 2 < Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    calc (2 * velU2 ψ * velV2 ψ) ^ 2
      _ = 4 * velU2 ψ ^ 2 * velV2 ψ ^ 2 := by ring
      _ = 4 * (1 + velV2 ψ ^ 2) * velV2 ψ ^ 2 := by rw [huv]
      _ < 3 := by nlinarith [sq_nonneg (velV2 ψ ^ 2)]
  have hlt : 2 * velU2 ψ * velV2 ψ < Real.sqrt 3 :=
    (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg 3)).mp hsq_lt
  rw [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def]
  exact ⟨div_neg_of_neg_of_pos (by linarith) hden_pos,
    div_pos (by positivity) hden_pos⟩

private lemma eulerCharSpeeds_of_half_lt_vSq {ψ : Fin 2 → ℝ}
    (hψ : isTimelikeGodunov2 ψ) (hv_pos : 0 < velV2 ψ) (hv_lo : 1 / 2 < velV2 ψ ^ 2) :
    0 < eulerCharSpeedMinus ψ ∧ 0 < eulerCharSpeedPlus ψ := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have hu_pos : 0 < velU2 ψ := velU2_pos hψ
  have hden_pos : 0 < 2 * velV2 ψ ^ 2 + 3 := by positivity
  have hsq_gt : Real.sqrt 3 ^ 2 < (2 * velU2 ψ * velV2 ψ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    calc (3 : ℝ)
      _ < 4 * (1 + velV2 ψ ^ 2) * velV2 ψ ^ 2 := by nlinarith [sq_nonneg (velV2 ψ ^ 2 - 1 / 2)]
      _ = 4 * velU2 ψ ^ 2 * velV2 ψ ^ 2 := by rw [huv]
      _ = (2 * velU2 ψ * velV2 ψ) ^ 2 := by ring
  have hgt : Real.sqrt 3 < 2 * velU2 ψ * velV2 ψ :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by positivity)).mp hsq_gt
  rw [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def]
  exact ⟨div_pos (by linarith) hden_pos, div_pos (by positivity) hden_pos⟩

/-- **Full Lemma 1 with exact two-element equilibrium set and standing
Euler Lax-shock condition**:
Whenever $q^1 > 0$ and $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$, `restPointSet q0 q1` consists
of exactly two distinct states `ψ_sup` and `ψ_sub` forming a standing Lax shock of the 1D
pure-radiation Euler equations:
- For right-moving flow ($q^0 > 0$): $v(\psi_{\mathrm{sup}}) > 0, v(\psi_{\mathrm{sub}}) > 0$ and
  $\lambda_-(\psi_{\mathrm{sub}}) < 0 < \lambda_-(\psi_{\mathrm{sup}})$,
  $0 < \lambda_+(\psi_{\mathrm{sub}}), \lambda_+(\psi_{\mathrm{sup}})$ (standing 1-Lax shock);
- For left-moving flow ($q^0 < 0$): $v(\psi_{\mathrm{sup}}) < 0, v(\psi_{\mathrm{sub}}) < 0$ and
  $\lambda_+(\psi_{\mathrm{sup}}) < 0 < \lambda_+(\psi_{\mathrm{sub}})$,
  $\lambda_-(\psi_{\mathrm{sup}}), \lambda_-(\psi_{\mathrm{sub}}) < 0$ (standing 2-Lax shock). -/
theorem lemmaRestPoints_full {q0 q1 : ℝ} (hq1 : 0 < q1)
    (hlo : q1 ^ 2 < q0 ^ 2) (hhi : q0 ^ 2 < (4 / 3 : ℝ) * q1 ^ 2) :
    ∃ ψ_sup ψ_sub : Fin 2 → ℝ, ψ_sup ≠ ψ_sub ∧ restPointSet q0 q1 = {ψ_sup, ψ_sub} ∧
      (0 < q0 → 0 < velV2 ψ_sup ∧ 0 < velV2 ψ_sub ∧
        eulerCharSpeedMinus ψ_sub < 0 ∧ 0 < eulerCharSpeedMinus ψ_sup ∧
        0 < eulerCharSpeedPlus ψ_sub ∧ 0 < eulerCharSpeedPlus ψ_sup) ∧
      (q0 < 0 → velV2 ψ_sup < 0 ∧ velV2 ψ_sub < 0 ∧
        eulerCharSpeedPlus ψ_sup < 0 ∧ 0 < eulerCharSpeedPlus ψ_sub ∧
        eulerCharSpeedMinus ψ_sup < 0 ∧ eulerCharSpeedMinus ψ_sub < 0) := by
  have hq0_ne : q0 ≠ 0 := sq_pos_iff.mp (lt_trans (sq_pos_of_pos hq1) hlo)
  rcases lt_or_gt_of_ne hq0_ne with hq0_neg | hq0_pos
  · obtain ⟨hq, hc_pos, hne, hset⟩ :=
      restPointSet_eq_pair_of_pos (neg_pos.mpr hq0_neg) hq1 (by rw [neg_sq]; exact hlo)
        (by rw [neg_sq]; exact hhi)
    set qtilde := (q1 / (-q0)) ^ 2
    set c := (Real.sqrt (Real.sqrt q1))⁻¹
    have hsub_char := eulerCharSpeeds_of_vSq_lt_half (isTimelikeGodunov2_psiPlus hq)
      (velV2_psiPlus_pos hq) (by rw [velV2_psiPlus_sq hq]; exact (vPlusSq_mem_Ioo hq).2)
    have hsup_char := eulerCharSpeeds_of_half_lt_vSq (isTimelikeGodunov2_psiMinus hq)
      (velV2_psiMinus_pos hq) (by rw [velV2_psiMinus_sq hq]; exact half_lt_vMinusSq hq)
    refine ⟨reflectPlanar (c • psiMinus qtilde), reflectPlanar (c • psiPlus qtilde),
      fun heq ↦ hne (reflectPlanar_injective heq), ?_,
      fun hpos ↦ absurd hpos (not_lt.mpr hq0_neg.le), fun _ ↦ ?_⟩
    · rw [show q0 = -(-q0) by ring, restPointSet_reflect_eq, hset]
      simp [Set.image_insert_eq, Set.image_singleton]
    · simp only [velV2_reflectPlanar, velV2_smul hc_pos, eulerCharSpeedPlus_reflectPlanar,
        eulerCharSpeedPlus_smul hc_pos, eulerCharSpeedMinus_reflectPlanar,
        eulerCharSpeedMinus_smul hc_pos]
      exact ⟨neg_lt_zero.mpr (velV2_psiMinus_pos hq), neg_lt_zero.mpr (velV2_psiPlus_pos hq),
        neg_lt_zero.mpr hsup_char.1, neg_pos.mpr hsub_char.1,
        neg_lt_zero.mpr hsup_char.2, neg_lt_zero.mpr hsub_char.2⟩
  · obtain ⟨hq, hc_pos, hne, hset⟩ := restPointSet_eq_pair_of_pos hq0_pos hq1 hlo hhi
    set qtilde := (q1 / q0) ^ 2
    set c := (Real.sqrt (Real.sqrt q1))⁻¹
    have hsub_char := eulerCharSpeeds_of_vSq_lt_half (isTimelikeGodunov2_psiPlus hq)
      (velV2_psiPlus_pos hq) (by rw [velV2_psiPlus_sq hq]; exact (vPlusSq_mem_Ioo hq).2)
    have hsup_char := eulerCharSpeeds_of_half_lt_vSq (isTimelikeGodunov2_psiMinus hq)
      (velV2_psiMinus_pos hq) (by rw [velV2_psiMinus_sq hq]; exact half_lt_vMinusSq hq)
    refine ⟨c • psiMinus qtilde, c • psiPlus qtilde, hne, hset, fun _ ↦ ?_,
      fun hneg ↦ absurd hneg (not_lt.mpr hq0_pos.le)⟩
    simp only [velV2_smul hc_pos, eulerCharSpeedMinus_smul hc_pos,
      eulerCharSpeedPlus_smul hc_pos]
    exact ⟨velV2_psiMinus_pos hq, velV2_psiPlus_pos hq,
      hsub_char.1, hsup_char.1, hsub_char.2, hsup_char.2⟩

end UnnormalizedRestPoints

/-! ### 3. Explicit Planar Vector Field and Full Lemma 2 -/

section PlanarVectorFieldAndStability

/-- Local explicit planar vector field $B^\#(\psi, \varepsilon)^{-1} F(\psi, (\tilde{q}^{-1/2}, 1))$
for the rescaled standing-shock dynamical system `\eqref{odeSystem2}`. -/
def planarVectorField (ε qtilde : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (bSharpMat x ε)⁻¹ *ᵥ fluxVec x (Real.sqrt qtilde)⁻¹ 1

/-- Definitional unfolding of `planarVectorField`. -/
theorem planarVectorField_def (ε qtilde : ℝ) (x : Fin 2 → ℝ) :
    planarVectorField ε qtilde x = (bSharpMat x ε)⁻¹ *ᵥ fluxVec x (Real.sqrt qtilde)⁻¹ 1 := rfl

/-- Vanishing of `planarVectorField` at the downstream equilibrium $\psi_+(\tilde{q})$. -/
theorem planarVectorField_psiPlus {ε qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    planarVectorField ε qtilde (psiPlus qtilde) = 0 := by
  rw [planarVectorField_def, fluxVec_psiPlus_eq_zero hq, Matrix.mulVec_zero]

/-- Vanishing of `planarVectorField` at the upstream equilibrium $\psi_-(\tilde{q})$. -/
theorem planarVectorField_psiMinus {ε qtilde : ℝ} (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    planarVectorField ε qtilde (psiMinus qtilde) = 0 := by
  rw [planarVectorField_def, fluxVec_psiMinus_eq_zero hq, Matrix.mulVec_zero]

private lemma contDiffAt_coord {x : Fin 2 → ℝ} (i : Fin 2) :
    ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt

private lemma hasDerivAt_real_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (2 * Real.sqrt t)⁻¹ t := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hg : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * Real.sqrt t) (Real.sqrt t) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt t)
  have hev : ∀ᶠ y in 𝓝 t, Real.sqrt y ^ 2 = y := by
    filter_upwards [(isOpen_Ioi.mem_nhds ht)] with y hy
    exact Real.sq_sqrt (le_of_lt hy)
  exact HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt hg
    (by positivity) hev

private lemma contDiffAt_sqrt_of_pos {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hx : 0 < f x) :
    ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ Real.sqrt (f y)) x := by
  rw [contDiffAt_one_iff] at hf ⊢
  obtain ⟨f', U, hU, hcont, hderiv⟩ := hf
  have hf_cont : ContinuousAt f x := (hderiv x (mem_of_mem_nhds hU)).continuousAt
  let V : Set (Fin 2 → ℝ) := U ∩ {y | 0 < f y}
  have hV : V ∈ 𝓝 x :=
    Filter.inter_mem hU (tendsto_const_nhds.eventually_lt hf_cont hx)
  refine ⟨fun y ↦ (2 * Real.sqrt (f y))⁻¹ • f' y, V, hV, ?_, ?_⟩
  · intro y hy
    have hf_cont_y : ContinuousAt f y := (hderiv y hy.1).continuousAt
    have hden_y : ContinuousAt (fun z ↦ 2 * Real.sqrt (f z)) y :=
      continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hf_cont_y)
    have hpos_y : 0 < 2 * Real.sqrt (f y) := mul_pos two_pos (Real.sqrt_pos.mpr hy.2)
    exact (hden_y.inv₀ hpos_y.ne').continuousWithinAt.smul (hcont.mono inter_subset_left y hy)
  · intro y hy
    exact (hasDerivAt_real_sqrt hy.2).comp_hasFDerivAt y (hderiv y hy.1)

private lemma contDiffAt_temp2 {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x) :
    ContDiffAt ℝ 1 temp2 x := by
  have hsub_pos : 0 < x 0 ^ 2 - x 1 ^ 2 := sub_sq_pos_of_isTimelikeGodunov2 hx
  have hsub_cd : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 - y 1 ^ 2) x :=
    ((contDiffAt_coord 0).pow 2).sub ((contDiffAt_coord 1).pow 2)
  exact (contDiffAt_sqrt_of_pos hsub_cd hsub_pos).inv (Real.sqrt_ne_zero'.mpr hsub_pos)

private lemma contDiffAt_velU2 {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x) :
    ContDiffAt ℝ 1 velU2 x :=
  (contDiffAt_temp2 hx).mul (contDiffAt_coord 0)

private lemma contDiffAt_velV2 {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x) :
    ContDiffAt ℝ 1 velV2 x :=
  (contDiffAt_temp2 hx).mul (contDiffAt_coord 1)

private lemma contDiffAt_bSharpMat_entry {ε : ℝ} {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x)
    (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ bSharpMat y ε i j) x := by
  have hu := contDiffAt_velU2 hx
  have hv := contDiffAt_velV2 hx
  fin_cases i <;> fin_cases j
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 0 0) x
    simp only [bSharpMat_zero_zero]
    exact ((((contDiffAt_const (c := ε)).mul (hu.pow 2)).mul (hv.pow 2)).sub
      (((contDiffAt_const (c := 16)).mul (hu.pow 2)).mul (hv.pow 2))).sub
      ((contDiffAt_const (c := 9 * ε / (4 - ε))).mul (((hu.pow 2).add (hv.pow 2)).pow 2))
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 0 1) x
    simp only [bSharpMat_zero_one]
    exact ((((contDiffAt_const (c := -ε)).mul (hu.pow 3)).mul hv).add
      ((((contDiffAt_const (c := 4)).mul hu).mul hv).mul
        (((contDiffAt_const (c := 4)).mul (hv.pow 2)).add (contDiffAt_const (c := 1))))).add
      ((contDiffAt_const (c := 9 * ε / (4 - ε))).mul
        ((((contDiffAt_const (c := 2)).mul ((hu.pow 2).add (hv.pow 2))).mul hu).mul hv))
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 1 0) x
    simp only [bSharpMat_one_zero]
    exact contDiffAt_bSharpMat_entry hx 0 1
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ bSharpMat y ε 1 1) x
    simp only [bSharpMat_one_one]
    exact (((contDiffAt_const (c := ε)).mul (hu.pow 4)).sub
      ((((contDiffAt_const (c := 4)).mul (hv.pow 2)).add (contDiffAt_const (c := 1))).pow 2)).sub
      ((contDiffAt_const (c := 9 * ε / (4 - ε))).mul
        (((contDiffAt_const (c := 4)).mul (hu.pow 2)).mul (hv.pow 2)))

private lemma continuousAt_bSharpMat_entry {ε : ℝ} {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x)
    (i j : Fin 2) :
    ContinuousAt (fun y : Fin 2 → ℝ ↦ bSharpMat y ε i j) x :=
  (contDiffAt_bSharpMat_entry hx i j).continuousAt

private lemma contDiffAt_bSharpMat_det {ε : ℝ} {x : Fin 2 → ℝ} (hx : isTimelikeGodunov2 x) :
    ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε).det) x := by
  simp_rw [Matrix.det_fin_two]
  exact ((contDiffAt_bSharpMat_entry hx 0 0).mul (contDiffAt_bSharpMat_entry hx 1 1)).sub
    ((contDiffAt_bSharpMat_entry hx 0 1).mul (contDiffAt_bSharpMat_entry hx 1 0))

private lemma inv_bSharpMat_apply (y : Fin 2 → ℝ) (ε : ℝ) :
    (bSharpMat y ε)⁻¹ 0 0 = (bSharpMat y ε).det⁻¹ * bSharpMat y ε 1 1 ∧
    (bSharpMat y ε)⁻¹ 0 1 = (bSharpMat y ε).det⁻¹ * -bSharpMat y ε 0 1 ∧
    (bSharpMat y ε)⁻¹ 1 0 = (bSharpMat y ε).det⁻¹ * -bSharpMat y ε 1 0 ∧
    (bSharpMat y ε)⁻¹ 1 1 = (bSharpMat y ε).det⁻¹ * bSharpMat y ε 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two,
      Ring.inverse_eq_inv, smul_eq_mul] <;>
    norm_num [Matrix.of_apply]

/-- Continuous differentiability ($C^1$) of `planarVectorField ε qtilde` at any timelike state
$x \in \Psi$ where $\det B^\#(x, \varepsilon) \neq 0$. -/
theorem contDiffAt_planarVectorField {ε qtilde : ℝ} {x : Fin 2 → ℝ}
    (hx : isTimelikeGodunov2 x) (hdet : (bSharpMat x ε).det ≠ 0) :
    ContDiffAt ℝ 1 (planarVectorField ε qtilde) x := by
  have hdet_cd := contDiffAt_bSharpMat_det (ε := ε) hx
  have hdet_inv : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε).det⁻¹) x :=
    hdet_cd.inv hdet
  have hu := contDiffAt_velU2 hx
  have hv := contDiffAt_velV2 hx
  have hθ := contDiffAt_temp2 hx
  have hflux_cd : ∀ j : Fin 2,
      ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ fluxVec y (Real.sqrt qtilde)⁻¹ 1 j) x := by
    intro j
    fin_cases j
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ fluxVec y (Real.sqrt qtilde)⁻¹ 1 0) x
      simp only [fluxVec_zero]
      exact ((((contDiffAt_const (c := -(4 / 3))).mul (hθ.pow 4)).mul hv).mul hu).add
        (contDiffAt_const (c := (Real.sqrt qtilde)⁻¹))
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ fluxVec y (Real.sqrt qtilde)⁻¹ 1 1) x
      simp only [fluxVec_one]
      exact ((hθ.pow 4).mul (((contDiffAt_const (c := 4 / 3)).mul (hv.pow 2)).add
        (contDiffAt_const (c := 1 / 3)))).sub (contDiffAt_const (c := 1))
  have hinv_entry : ∀ i j : Fin 2,
      ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ i j) x := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 0 0) x
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).1]
      exact hdet_inv.mul (contDiffAt_bSharpMat_entry hx 1 1)
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 0 1) x
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.1]
      exact hdet_inv.mul (contDiffAt_bSharpMat_entry hx 0 1).neg
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 1 0) x
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.2.1]
      exact hdet_inv.mul (contDiffAt_bSharpMat_entry hx 1 0).neg
    · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 1 1) x
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.2.2]
      exact hdet_inv.mul (contDiffAt_bSharpMat_entry hx 0 0)
  rw [contDiffAt_pi]
  intro i
  simp only [planarVectorField, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hinv_entry i 0).mul (hflux_cd 0)).add ((hinv_entry i 1).mul (hflux_cd 1))

private lemma hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} {g' : E →L[ℝ] ℝ}
    (hf : ContinuousAt f x₀) (hg0 : g x₀ = 0) (hg' : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x ↦ f x * g x) (f x₀ • g') x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  have hg_bigO : (fun x : E ↦ g x) =O[𝓝 x₀] fun x : E ↦ x - x₀ := by
    simpa [hg0] using hg'.isBigO_sub
  obtain ⟨C, hC_pos, hC⟩ := hg_bigO.exists_pos
  have hf_ev : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ c / (2 * C) := by
    have ht := Metric.tendsto_nhds.mp hf.tendsto (c / (2 * C)) (by positivity)
    filter_upwards [ht] with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  have hg_ev : ∀ᶠ x in 𝓝 x₀, ‖g x - g x₀ - g' (x - x₀)‖ ≤
      (c / (2 * (‖f x₀‖ + 1))) * ‖x - x₀‖ :=
    hg'.isLittleO.bound (by positivity)
  filter_upwards [hC.bound, hf_ev, hg_ev] with x hxC hxf hxg
  have hsplit : f x * g x - f x₀ * g x₀ - (f x₀ • g') (x - x₀) =
      (f x - f x₀) * g x + f x₀ * (g x - g x₀ - g' (x - x₀)) := by
    simp only [hg0, mul_zero, sub_zero, smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  have htri : ‖(f x - f x₀) * g x + f x₀ * (g x - g x₀ - g' (x - x₀))‖ ≤
      ‖f x - f x₀‖ * ‖g x‖ + ‖f x₀‖ * ‖g x - g x₀ - g' (x - x₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have ht1 : ‖f x - f x₀‖ * ‖g x‖ ≤ (c / (2 * C)) * (C * ‖x - x₀‖) :=
    mul_le_mul hxf hxC (norm_nonneg _) (by positivity)
  have ht2 : ‖f x₀‖ * ‖g x - g x₀ - g' (x - x₀)‖ ≤
      ‖f x₀‖ * ((c / (2 * (‖f x₀‖ + 1))) * ‖x - x₀‖) :=
    mul_le_mul_of_nonneg_left hxg (norm_nonneg _)
  have h1_simp : (c / (2 * C)) * (C * ‖x - x₀‖) = (c / 2) * ‖x - x₀‖ := by
    field_simp [hC_pos.ne']
  have h2_le : ‖f x₀‖ * ((c / (2 * (‖f x₀‖ + 1))) * ‖x - x₀‖) ≤ (c / 2) * ‖x - x₀‖ := by
    have hfrac : ‖f x₀‖ * (c / (2 * (‖f x₀‖ + 1))) ≤ c / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg (f x₀)]
    calc ‖f x₀‖ * ((c / (2 * (‖f x₀‖ + 1))) * ‖x - x₀‖)
      _ = (‖f x₀‖ * (c / (2 * (‖f x₀‖ + 1)))) * ‖x - x₀‖ := by ring
      _ ≤ (c / 2) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
  linarith

private lemma hasFDerivAt_planarVectorField_of_eq_zero {ε qtilde : ℝ} {x₀ : Fin 2 → ℝ}
    (hψ : isTimelikeGodunov2 x₀) (hdet : (bSharpMat x₀ ε).det ≠ 0)
    (hF0 : fluxVec x₀ (Real.sqrt qtilde)⁻¹ 1 = 0) :
    HasFDerivAt (planarVectorField ε qtilde)
      (((bSharpMat x₀ ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 x₀ ^ 5) • linMatA x₀)).mulVecLin.toContinuousLinearMap)
      x₀ := by
  let A_scaled : Matrix (Fin 2) (Fin 2) ℝ := ((4 / 3 : ℝ) * temp2 x₀ ^ 5) • linMatA x₀
  have hdet_cd := contDiffAt_bSharpMat_det (ε := ε) hψ
  have hdet_inv_cont : ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε).det⁻¹) x₀ :=
    (hdet_cd.inv hdet).continuousAt
  have hinv_cont : ∀ i j : Fin 2, ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ i j) x₀ := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 0 0) x₀
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).1]
      exact hdet_inv_cont.mul (continuousAt_bSharpMat_entry hψ 1 1)
    · change ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 0 1) x₀
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.1]
      exact hdet_inv_cont.mul (continuousAt_bSharpMat_entry hψ 0 1).neg
    · change ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 1 0) x₀
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.2.1]
      exact hdet_inv_cont.mul (continuousAt_bSharpMat_entry hψ 1 0).neg
    · change ContinuousAt (fun y : Fin 2 → ℝ ↦ (bSharpMat y ε)⁻¹ 1 1) x₀
      simp_rw [fun y ↦ (inv_bSharpMat_apply y ε).2.2.2]
      exact hdet_inv_cont.mul (continuousAt_bSharpMat_entry hψ 0 0)
  have hF_deriv := hasFDerivAt_fluxVec hψ (Real.sqrt qtilde)⁻¹ 1
  suffices hpi : ∀ i : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ ↦ planarVectorField ε qtilde x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (((bSharpMat x₀ ε)⁻¹ * A_scaled).mulVecLin.toContinuousLinearMap)) x₀ from
    hasFDerivAt_pi.mpr hpi
  intro i
  have h0 := hasFDerivAt_mul_of_eq_zero (hinv_cont i 0) (congrFun hF0 0)
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt.comp x₀ hF_deriv)
  have h1 := hasFDerivAt_mul_of_eq_zero (hinv_cont i 1) (congrFun hF0 1)
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp x₀ hF_deriv)
  have hsum : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        (bSharpMat x ε)⁻¹ i 0 * fluxVec x (Real.sqrt qtilde)⁻¹ 1 0 +
          (bSharpMat x ε)⁻¹ i 1 * fluxVec x (Real.sqrt qtilde)⁻¹ 1 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (((bSharpMat x₀ ε)⁻¹ * A_scaled).mulVecLin.toContinuousLinearMap)) x₀ := by
    refine (h0.add h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.smul_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, smul_eq_mul, A_scaled]
    ring
  simpa only [planarVectorField, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum

/-- For all $(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$,
$\det B^\#(\psi_+(\tilde{q}), \varepsilon) < 0$. -/
theorem det_bSharpMat_psiPlus_neg {ε qtilde : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    (bSharpMat (psiPlus qtilde) ε).det < 0 := by
  rcases hε with ⟨hε_pos, hε_le⟩
  have hε_ne : ε ≠ 4 := by linarith
  rw [det_bSharpMat (isTimelikeGodunov2_psiPlus hq) hε_ne, velV2_psiPlus_sq hq]
  have hv_lo : (1 / 8 : ℝ) < vPlusSq qtilde := (vPlusSq_mem_Ioo hq).1
  have hnum_pos : 0 < 9 * ε * ((8 + ε) * vPlusSq qtilde + ε - 1) := by
    have hlin : 0 < (8 + ε) * vPlusSq qtilde + ε - 1 := by nlinarith
    positivity
  exact div_neg_of_pos_of_neg hnum_pos (by linarith)

/-- For all $(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$,
$\det B^\#(\psi_-(\tilde{q}), \varepsilon) < 0$. -/
theorem det_bSharpMat_psiMinus_neg {ε qtilde : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    (bSharpMat (psiMinus qtilde) ε).det < 0 := by
  rcases hε with ⟨hε_pos, hε_le⟩
  have hε_ne : ε ≠ 4 := by linarith
  rw [det_bSharpMat (isTimelikeGodunov2_psiMinus hq) hε_ne, velV2_psiMinus_sq hq]
  have hv_lo : (1 / 2 : ℝ) < vMinusSq qtilde := half_lt_vMinusSq hq
  have hnum_pos : 0 < 9 * ε * ((8 + ε) * vMinusSq qtilde + ε - 1) := by
    have hlin : 0 < (8 + ε) * vMinusSq qtilde + ε - 1 := by nlinarith
    positivity
  exact div_neg_of_pos_of_neg hnum_pos (by linarith)

/-- Fréchet derivative of `planarVectorField` at the downstream equilibrium $\psi_+(\tilde{q})$:
$D(B^\#(\cdot, \varepsilon)^{-1} F)(\psi_+(\tilde{q})) = B^\#(\psi_+(\tilde{q}), \varepsilon)^{-1}
(\frac{4}{3} \theta(\psi_+(\tilde{q}))^5 A(\psi_+(\tilde{q})))$ (lines 289–298). -/
theorem hasFDerivAt_planarVectorField_psiPlus {ε qtilde : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    HasFDerivAt (planarVectorField ε qtilde)
      (((bSharpMat (psiPlus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) •
          linMatA (psiPlus qtilde))).mulVecLin.toContinuousLinearMap)
      (psiPlus qtilde) :=
  hasFDerivAt_planarVectorField_of_eq_zero (isTimelikeGodunov2_psiPlus hq)
    (det_bSharpMat_psiPlus_neg hε hq).ne (fluxVec_psiPlus_eq_zero hq)

/-- Fréchet derivative of `planarVectorField` at the upstream equilibrium $\psi_-(\tilde{q})$:
$D(B^\#(\cdot, \varepsilon)^{-1} F)(\psi_-(\tilde{q})) = B^\#(\psi_-(\tilde{q}), \varepsilon)^{-1}
(\frac{4}{3} \theta(\psi_-(\tilde{q}))^5 A(\psi_-(\tilde{q})))$. -/
theorem hasFDerivAt_planarVectorField_psiMinus {ε qtilde : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    HasFDerivAt (planarVectorField ε qtilde)
      (((bSharpMat (psiMinus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiMinus qtilde) ^ 5) •
          linMatA (psiMinus qtilde))).mulVecLin.toContinuousLinearMap)
      (psiMinus qtilde) :=
  hasFDerivAt_planarVectorField_of_eq_zero (isTimelikeGodunov2_psiMinus hq)
    (det_bSharpMat_psiMinus_neg hε hq).ne (fluxVec_psiMinus_eq_zero hq)

/-- **Lemma 2 (, attractor determinant and trace)** — For all
$(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$, the linearization matrix
$M_+ = B^\#(\psi_+(\tilde{q}), \varepsilon)^{-1} \bigl(\frac{4}{3}\theta(\psi_+(\tilde{q}))^5
A(\psi_+(\tilde{q}))\bigr)$ satisfies $\det M_+ > 0$ and $\mathrm{tr}\, M_+ < 0$. -/
theorem psiPlus_attractor_det_and_trace {ε qtilde : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    let ψ := psiPlus qtilde
    let M := (bSharpMat ψ ε)⁻¹ * (((4 / 3 : ℝ) * temp2 ψ ^ 5) • linMatA ψ)
    0 < M.det ∧ M.trace < 0 := by
  intro ψ M
  rcases hε with ⟨hε_pos, hε_le⟩
  have hψ : isTimelikeGodunov2 ψ := isTimelikeGodunov2_psiPlus hq
  have hθ_pos : 0 < temp2 ψ := temp2_pos hψ
  have hc_pos : 0 < (4 / 3 : ℝ) * temp2 ψ ^ 5 := by positivity
  have hdetB_neg : (bSharpMat ψ ε).det < 0 := det_bSharpMat_psiPlus_neg ⟨hε_pos, hε_le⟩ hq
  have hv_mem := vPlusSq_mem_Ioo hq
  have hv_sq : velV2 ψ ^ 2 = vPlusSq qtilde := velV2_psiPlus_sq hq
  have hv_pos : 0 < velV2 ψ := velV2_psiPlus_pos hq
  have hM_eq : M = ((4 / 3 : ℝ) * temp2 ψ ^ 5) • ((bSharpMat ψ ε)⁻¹ * linMatA ψ) := by
    simp [M]
  refine ⟨?_, ?_⟩
  · rw [hM_eq, Matrix.det_smul, Fintype.card_fin,
      det_bSharpMat_inv_mul_linMatA hψ ε, hv_sq]
    have hnum_neg : 2 * vPlusSq qtilde - 1 < 0 := by linarith [hv_mem.2]
    exact mul_pos (pow_pos hc_pos 2) (div_pos_of_neg_of_neg hnum_neg hdetB_neg)
  · rw [hM_eq, Matrix.trace_smul, smul_eq_mul,
      trace_bSharpMat_inv_mul_linMatA hψ (by linarith) hdetB_neg.ne, hv_sq]
    have hquad_neg : (8 + ε ^ 2) * vPlusSq qtilde + ε ^ 2 - 6 * ε - 4 < 0 := by
      nlinarith [hv_mem.2]
    have hnum_pos : 0 < -3 * velV2 ψ * ((8 + ε ^ 2) * vPlusSq qtilde + ε ^ 2 - 6 * ε - 4) := by
      nlinarith
    have hden_neg : (4 - ε) * (bSharpMat ψ ε).det < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hdetB_neg
    exact mul_neg_of_pos_of_neg hc_pos (div_neg_of_pos_of_neg hnum_pos hden_neg)

/-- **Lemma 2 (, saddle determinant)** — For all
$(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$, the upstream equilibrium $\psi_-(\tilde{q})$
satisfies $\det M_- < 0$. -/
theorem psiMinus_saddle_det {ε qtilde : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    let ψ := psiMinus qtilde
    let M := (bSharpMat ψ ε)⁻¹ * (((4 / 3 : ℝ) * temp2 ψ ^ 5) • linMatA ψ)
    M.det < 0 := by
  intro ψ M
  rcases hε with ⟨hε_pos, hε_le⟩
  have hψ : isTimelikeGodunov2 ψ := isTimelikeGodunov2_psiMinus hq
  have hc_pos : 0 < (4 / 3 : ℝ) * temp2 ψ ^ 5 := by have := temp2_pos hψ; positivity
  have hdetB_neg : (bSharpMat ψ ε).det < 0 := det_bSharpMat_psiMinus_neg ⟨hε_pos, hε_le⟩ hq
  have hv_lo : (1 / 2 : ℝ) < vMinusSq qtilde := half_lt_vMinusSq hq
  have hv_sq : velV2 ψ ^ 2 = vMinusSq qtilde := velV2_psiMinus_sq hq
  have hM_eq : M = ((4 / 3 : ℝ) * temp2 ψ ^ 5) • ((bSharpMat ψ ε)⁻¹ * linMatA ψ) := by
    simp [M]
  rw [hM_eq, Matrix.det_smul, Fintype.card_fin,
    det_bSharpMat_inv_mul_linMatA hψ ε, hv_sq]
  have hnum_pos : 0 < 2 * vMinusSq qtilde - 1 := by linarith
  exact mul_neg_of_pos_of_neg (pow_pos hc_pos 2) (div_neg_of_pos_of_neg hnum_pos hdetB_neg)

/-- **Lemma 2 (, full nonlinear & spectral attractor theorem)**:
For all $(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$, the downstream equilibrium
$\psi_+(\tilde{q})$ is locally asymptotically stable for the nonlinear planar ODE
$\psi' = B^\#(\psi, \varepsilon)^{-1} F(\psi, (\tilde{q}^{-1/2}, 1))$
(`ODE.IsLocallyAsymptoticallyStable`), and both complex eigenvalues $\mu$ of the linearization
matrix $M_+$ satisfy $\mathrm{Re}(\mu) < 0$. -/
theorem psiPlus_isLocallyAsymptoticallyStable {ε qtilde : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    ODE.IsLocallyAsymptoticallyStable (planarVectorField ε qtilde) (psiPlus qtilde) ∧
      (∀ μ : ℂ, ((((bSharpMat (psiPlus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiPlus qtilde) ^ 5) •
          linMatA (psiPlus qtilde))).map Complex.ofReal).charpoly.eval μ = 0) → μ.re < 0) := by
  obtain ⟨hdet, htr⟩ := psiPlus_attractor_det_and_trace hε hq
  refine ⟨ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    (planarVectorField_psiPlus hq) (hasFDerivAt_planarVectorField_psiPlus hε hq) htr hdet, ?_⟩
  exact (ODE.forall_re_neg_of_charpoly_finTwo_iff _).mpr ⟨htr, hdet⟩

/-- **Lemma 2 (, full nonlinear & spectral saddle theorem)**:
For all $(\varepsilon, \tilde{q}) \in (0, 1] \times (3/4, 1)$, the upstream equilibrium
$\psi_-(\tilde{q})$ is Lyapunov unstable (`¬ ODE.IsLyapunovStable`) for the nonlinear planar ODE
$\psi' = B^\#(\psi, \varepsilon)^{-1} F(\psi, (\tilde{q}^{-1/2}, 1))$, and the linearization
matrix $M_-$ admits two real eigenvalues $\lambda_1 < 0 < \lambda_2$ exhausting the roots of its
characteristic polynomial. -/
theorem psiMinus_hyperbolic_saddle {ε qtilde : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) (hq : qtilde ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    ¬ ODE.IsLyapunovStable (planarVectorField ε qtilde) (psiMinus qtilde) ∧
      let M := (bSharpMat (psiMinus qtilde) ε)⁻¹ *
        (((4 / 3 : ℝ) * temp2 (psiMinus qtilde) ^ 5) • linMatA (psiMinus qtilde))
      ∃ lam1 lam2 : ℝ, lam1 < 0 ∧ 0 < lam2 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = (lam1 : ℂ) ∨ μ = (lam2 : ℂ) := by
  have hdet : ((bSharpMat (psiMinus qtilde) ε)⁻¹ *
      (((4 / 3 : ℝ) * temp2 (psiMinus qtilde) ^ 5) • linMatA (psiMinus qtilde))).det < 0 :=
    psiMinus_saddle_det hε hq
  have hinstab : ¬ ODE.IsLyapunovStable (planarVectorField ε qtilde) (psiMinus qtilde) :=
    ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg
      (planarVectorField_psiMinus hq)
      (contDiffAt_planarVectorField (isTimelikeGodunov2_psiMinus hq)
        (det_bSharpMat_psiMinus_neg hε hq).ne)
      (hasFDerivAt_planarVectorField_psiMinus hε hq)
      hdet
  refine ⟨hinstab, ?_⟩
  intro M
  have hdetM : M.det < 0 := hdet
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  set s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hdisc.le
  have hs_gt : |M.trace| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set lam1 : ℝ := (M.trace - s) / 2
  set lam2 : ℝ := (M.trace + s) / 2
  have hlam1_neg : lam1 < 0 := by
    have h1 : M.trace ≤ |M.trace| := le_abs_self M.trace
    dsimp [lam1]
    linarith
  have hlam2_pos : 0 < lam2 := by
    have h1 : -M.trace ≤ |M.trace| := neg_le_abs M.trace
    dsimp [lam2]
    linarith
  refine ⟨lam1, lam2, hlam1_neg, hlam2_pos, fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
  have hsum : (lam1 : ℂ) + (lam2 : ℂ) = (M.trace : ℂ) := by
    exact_mod_cast (show lam1 + lam2 = M.trace by dsimp [lam1, lam2]; ring)
  have hprod : (lam1 : ℂ) * (lam2 : ℂ) = (M.det : ℂ) := by
    exact_mod_cast (show lam1 * lam2 = M.det by
      dsimp [lam1, lam2]; linear_combination -(1 / 4 : ℝ) * hs_sq)
  have hpoly : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) =
      (μ - (lam1 : ℂ)) * (μ - (lam2 : ℂ)) := by
    rw [← hsum, ← hprod]
    ring
  rw [hpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end PlanarVectorFieldAndStability

end Papers.arxiv_2301_11743

end
