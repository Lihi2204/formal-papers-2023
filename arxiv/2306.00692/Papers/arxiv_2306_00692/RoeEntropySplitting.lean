module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00692.RoeAveragedMatrix
public import Papers.arxiv_2306_00692.WaveHyperbolicity

/-!
# Roe Wave Strengths, Harten–Hyman Entropy Fix, and Split Mass Conservation

Formalization of the Roe wave-strength decomposition, discrete product-jump identities,
Harten–Hyman entropy-fixed dissipation matrix, and two-step operator-splitting conservation from
Section 4 (`\label{sec:RoeDecomposition}`, lines 335–353 and 535–599) of Nanyondo Josephine and
Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities*
(`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Characteristic wave strengths and modal reconstruction**:
   `paperRoeWaveStrength`, diagonal vanishing `paperRoeWaveStrength_self`, exact jump
   reconstruction `sub_eq_sum_paperRoeWaveStrength_smul`, and left-eigenvector projection
   `paperRoeLeftEigenvector_dotProduct_sub_eq`.
2. **Discrete product-jump identities**: general algebraic identity `delta_prod_eq_mean` and
   generalized momentum jump decompositions `delta_motoMom_eq_mean` and `delta_carMom_eq_mean`.
3. **Entropy-fixed Roe matrix and numerical flux equivalence**: interface threshold
   `arHartenHymanDelta` (with nonnegativity and diagonal vanishing), `arEntropyRoeMatrix`,
   wave-strength numerical flux `arRoeWaveFlux`,
   two-sided eigenvector matrix inversions, equivalence
   `roeCenteredMatrixFlux_arEntropyRoeMatrix_zero_eq_arRoeWaveFlux` at $\delta = 0$, and diagonal
   consistency.
4. **Two-step operator-splitting scheme and discrete mass conservation**:
   `arSplitUpdate`, exact class mass conservation `sum_Icc_arSplitUpdate_zero_eq` and
   `sum_Icc_arSplitUpdate_two_eq`, periodic two-class mass conservation
   `sum_Icc_arSplitUpdate_periodic` with arbitrary relaxation sources `arSource`, and steady-state
   equilibrium preservation `arSplitUpdate_const_equilibrium`.

## Main declarations

- `Papers.arxiv_2306_00692.paperRoeWaveStrength`,
  `Papers.arxiv_2306_00692.paperRoeWaveStrength_self`,
  `Papers.arxiv_2306_00692.sub_eq_sum_paperRoeWaveStrength_smul`,
  `Papers.arxiv_2306_00692.paperRoeLeftEigenvector_dotProduct_sub_eq`.
- `Papers.arxiv_2306_00692.delta_prod_eq_mean`,
  `Papers.arxiv_2306_00692.delta_motoMom_eq_mean`,
  `Papers.arxiv_2306_00692.delta_carMom_eq_mean`.
- `Papers.arxiv_2306_00692.arHartenHymanDelta`,
  `Papers.arxiv_2306_00692.arHartenHymanDelta_nonneg`,
  `Papers.arxiv_2306_00692.arHartenHymanDelta_self`,
  `Papers.arxiv_2306_00692.arEntropyRoeMatrix`,
  `Papers.arxiv_2306_00692.arRoeWaveFlux`,
  `Papers.arxiv_2306_00692.roeLeftMatrix_paper_mul_roeEigenMatrix_eq_one`,
  `Papers.arxiv_2306_00692.roeEigenMatrix_paper_mul_roeLeftMatrix_eq_one`,
  `Papers.arxiv_2306_00692.roeCenteredMatrixFlux_arEntropyRoeMatrix_zero_eq_arRoeWaveFlux`,
  `Papers.arxiv_2306_00692.roeCenteredMatrixFlux_arEntropyRoeMatrix_self`,
  `Papers.arxiv_2306_00692.arRoeWaveFlux_self`.
- `Papers.arxiv_2306_00692.arSplitUpdate`,
  `Papers.arxiv_2306_00692.sum_Icc_arSplitUpdate_zero_eq`,
  `Papers.arxiv_2306_00692.sum_Icc_arSplitUpdate_two_eq`,
  `Papers.arxiv_2306_00692.sum_Icc_arSplitUpdate_periodic`,
  `Papers.arxiv_2306_00692.arSplitUpdate_const_equilibrium`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 4
  (`\label{DifferenceEquationwithSourceterm}`, lines 335–353 and 535–599).

## Formalization Notes

None for the algebraic identities, entropy-fixed Roe flux equivalence, and split conservation
properties proved here. (Minor notation typos in `Manu1ArXivSubmission.tex`: lines 561–564 write
$\rho_{ir} - \rho_{il}$ instead of $\rho_{ir} - \overline{\rho}_i$ in the first factor of
$O_k(\Delta^2)$, repaired in `delta_prod_eq_mean`; line 579 writes $|\overline{\delta}_k|$ instead
of $|\lambda_k|$ in the second branch of the entropy fix, handled via `hartenHymanSpeed`; lines
583–596 order $e$ and $e^{-1}$ via the $(0, 1)/(2, 3)$ convention, omit the subscript $c$ on
$\gamma_c$ in row 4 of $e^{-1}$, and write $\rho_{mr} + \rho_{mr}$ with arithmetic pressure
averaging.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open NumericalAnalysis.FiniteVolume

/-! ### 1. Characteristic Wave Strengths and Modal Reconstruction -/

/-- Characteristic wave strengths $s = (s_0, s_1, s_2, s_3)$ obtained by projecting the jump
$U_r - U_l$ onto the averaged right eigenvectors `paperRoeRightEigenvector`. -/
noncomputable def paperRoeWaveStrength (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  let pm := roeAvgMotoPressure cfg Ul Ur; let pc := roeAvgCarPressure cfg Ul Ur
  let vm := roeAvgMotoSpeed cfg Ul Ur; let vc := roeAvgCarSpeed cfg Ul Ur
  let s1 := ((Ur 1 - Ul 1) - (vm + pm) * (Ur 0 - Ul 0)) / (cfg.gammaMoto * pm)
  let s3 := ((Ur 3 - Ul 3) - (vc + pc) * (Ur 2 - Ul 2)) / (cfg.gammaCar * pc)
  ![(Ur 0 - Ul 0) - s1, s1, (Ur 2 - Ul 2) - s3, s3]

/-- Defining formula for `paperRoeWaveStrength`. -/
theorem paperRoeWaveStrength_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg Ul Ur =
      (let pm := roeAvgMotoPressure cfg Ul Ur; let pc := roeAvgCarPressure cfg Ul Ur
       let vm := roeAvgMotoSpeed cfg Ul Ur; let vc := roeAvgCarSpeed cfg Ul Ur
       let s1 := ((Ur 1 - Ul 1) - (vm + pm) * (Ur 0 - Ul 0)) / (cfg.gammaMoto * pm)
       let s3 := ((Ur 3 - Ul 3) - (vc + pc) * (Ur 2 - Ul 2)) / (cfg.gammaCar * pc)
       ![(Ur 0 - Ul 0) - s1, s1, (Ur 2 - Ul 2) - s3, s3]) := rfl

/-- Acoustic motorcycle wave strength $s_0$ across $(U_l, U_r)$. -/
@[simp, grind =]
theorem paperRoeWaveStrength_zero (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg Ul Ur 0 = (Ur 0 - Ul 0) - ((Ur 1 - Ul 1) -
      (roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur) * (Ur 0 - Ul 0)) /
      (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur) := rfl

/-- Contact motorcycle wave strength $s_1$ across $(U_l, U_r)$. -/
@[simp, grind =]
theorem paperRoeWaveStrength_one (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg Ul Ur 1 = ((Ur 1 - Ul 1) -
      (roeAvgMotoSpeed cfg Ul Ur + roeAvgMotoPressure cfg Ul Ur) * (Ur 0 - Ul 0)) /
      (cfg.gammaMoto * roeAvgMotoPressure cfg Ul Ur) := rfl

/-- Acoustic car wave strength $s_2$ across $(U_l, U_r)$. -/
@[simp, grind =]
theorem paperRoeWaveStrength_two (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg Ul Ur 2 = (Ur 2 - Ul 2) - ((Ur 3 - Ul 3) -
      (roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur) * (Ur 2 - Ul 2)) /
      (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur) := rfl

/-- Contact car wave strength $s_3$ across $(U_l, U_r)$. -/
@[simp, grind =]
theorem paperRoeWaveStrength_three (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg Ul Ur 3 = ((Ur 3 - Ul 3) -
      (roeAvgCarSpeed cfg Ul Ur + roeAvgCarPressure cfg Ul Ur) * (Ur 2 - Ul 2)) /
      (cfg.gammaCar * roeAvgCarPressure cfg Ul Ur) := rfl

/-- All characteristic wave strengths vanish along the diagonal $U_l = U_r = U$. -/
@[simp, grind =]
theorem paperRoeWaveStrength_self (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    paperRoeWaveStrength cfg U U = 0 := by
  ext i
  fin_cases i <;> simp

/-- Exact modal reconstruction $U_r - U_l = \sum_{i=0}^3 s_i \overline{r}_i$ on `arPosCone` under
`cfg.IsPhysical`. -/
theorem sub_eq_sum_paperRoeWaveStrength_smul {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    Ur - Ul =
      ∑ i : Fin 4, paperRoeWaveStrength cfg Ul Ur i • paperRoeRightEigenvector cfg Ul Ur i := by
  have hgm := hcfg.gammaMoto_pos.ne'; have hgc := hcfg.gammaCar_pos.ne'
  have hpm := (roeAvgMotoPressure_pos hcfg hl hr).ne'
  have hpc := (roeAvgCarPressure_pos hcfg hl hr).ne'
  ext k
  fin_cases k <;> simp [Finset.sum_apply, Fin.sum_univ_four] <;>
    field_simp [hgm, hpm, hgc, hpc] <;> ring

/-- Left-eigenvector projection recovers the wave strengths:
$l_i \cdot (U_r - U_l) = s_i$ on `arPosCone` under `cfg.IsPhysical`. -/
theorem paperRoeLeftEigenvector_dotProduct_sub_eq {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) (i : Fin 4) :
    paperRoeLeftEigenvector cfg Ul Ur i ⬝ᵥ (Ur - Ul) = paperRoeWaveStrength cfg Ul Ur i := by
  rw [sub_eq_sum_paperRoeWaveStrength_smul hcfg hl hr, dotProduct_sum]
  simp [dotProduct_smul, smul_eq_mul,
    paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr]

/-! ### 2. Discrete Product-Jump Identities -/

/-- General discrete product-jump identity
$\Delta(ab) = \overline{a}\Delta b + \overline{b}\Delta a +
\bigl((a_r - \overline{a})(b_r - \overline{b}) - (a_l - \overline{a})(b_l - \overline{b})\bigr)$
for arbitrary reference averages $\overline{a}, \overline{b}$. -/
theorem delta_prod_eq_mean (al ar bl br aBar bBar : ℝ) :
    ar * br - al * bl = aBar * (br - bl) + bBar * (ar - al) +
      ((ar - aBar) * (br - bBar) - (al - aBar) * (bl - bBar)) := by ring

private lemma delta_classMom_eq_mean {ρl Xl ρr Xr pl pr ρBar vBar pBar : ℝ}
    (hρl : ρl ≠ 0) (hρr : ρr ≠ 0) :
    let vl := Xl / ρl - pl; let vr := Xr / ρr - pr
    Xr - Xl =
      (ρBar * (vr - vl) + vBar * (ρr - ρl) +
          ((ρr - ρBar) * (vr - vBar) - (ρl - ρBar) * (vl - vBar))) +
        (ρBar * (pr - pl) + pBar * (ρr - ρl) +
          ((ρr - ρBar) * (pr - pBar) - (ρl - ρBar) * (pl - pBar))) := by
  dsimp only
  rw [← delta_prod_eq_mean ρl ρr _ _ ρBar vBar, ← delta_prod_eq_mean ρl ρr _ _ ρBar pBar]
  field_simp [hρl, hρr]; ring

/-- Discrete jump decomposition of motorcycle generalized momentum $\Delta X_m$ into speed and
pressure product jumps with arbitrary reference averages $\overline{\rho}, \overline{v},
\overline{p}$. -/
theorem delta_motoMom_eq_mean {cfg : TrafficGeometry} {Ul Ur : Fin 4 → ℝ}
    (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) (ρBar vBar pBar : ℝ) :
    let vl := consToPrim cfg Ul 1; let vr := consToPrim cfg Ur 1
    let pl := motoPressure cfg (Ul 0); let pr := motoPressure cfg (Ur 0)
    Ur 1 - Ul 1 = (ρBar * (vr - vl) + vBar * (Ur 0 - Ul 0) +
        ((Ur 0 - ρBar) * (vr - vBar) - (Ul 0 - ρBar) * (vl - vBar))) +
      (ρBar * (pr - pl) + pBar * (Ur 0 - Ul 0) +
        ((Ur 0 - ρBar) * (pr - pBar) - (Ul 0 - ρBar) * (pl - pBar))) := by
  simpa only [consToPrim_one] using delta_classMom_eq_mean hl.1.ne' hr.1.ne'

/-- Discrete jump decomposition of car generalized momentum $\Delta X_c$ into speed and pressure
product jumps with arbitrary reference averages $\overline{\rho}, \overline{v},
\overline{p}$. -/
theorem delta_carMom_eq_mean {cfg : TrafficGeometry} {Ul Ur : Fin 4 → ℝ}
    (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) (ρBar vBar pBar : ℝ) :
    let vl := consToPrim cfg Ul 3; let vr := consToPrim cfg Ur 3
    let pl := carPressure cfg (Ul 2); let pr := carPressure cfg (Ur 2)
    Ur 3 - Ul 3 = (ρBar * (vr - vl) + vBar * (Ur 2 - Ul 2) +
        ((Ur 2 - ρBar) * (vr - vBar) - (Ul 2 - ρBar) * (vl - vBar))) +
      (ρBar * (pr - pl) + pBar * (Ur 2 - Ul 2) +
        ((Ur 2 - ρBar) * (pr - pBar) - (Ul 2 - ρBar) * (pl - pBar))) := by
  simpa only [consToPrim_three] using delta_classMom_eq_mean hl.2.ne' hr.2.ne'

/-! ### 3. Harten–Hyman Entropy-Fixed Dissipation Matrix and Roe Wave Flux -/

/-- Interface Harten–Hyman entropy-fix threshold vector
$\overline{\delta}_k = \max(0,\, \overline{\lambda}_k - \lambda_{k,l},\,
\lambda_{k,r} - \overline{\lambda}_k)$ aligning `paperRoeEigenvalue` with `arEigenvalue` via
`arModeOrderPerm`. -/
noncomputable def arHartenHymanDelta (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ hartenHymanDelta (paperRoeEigenvalue cfg Ul Ur k)
    (arEigenvalue cfg Ul (arModeOrderPerm k)) (arEigenvalue cfg Ur (arModeOrderPerm k))

/-- Defining formula for `arHartenHymanDelta`. -/
theorem arHartenHymanDelta_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) (k : Fin 4) :
    arHartenHymanDelta cfg Ul Ur k =
      hartenHymanDelta (paperRoeEigenvalue cfg Ul Ur k)
        (arEigenvalue cfg Ul (arModeOrderPerm k))
        (arEigenvalue cfg Ur (arModeOrderPerm k)) := rfl

/-- Nonnegativity of each component of `arHartenHymanDelta`. -/
theorem arHartenHymanDelta_nonneg (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) (k : Fin 4) :
    0 ≤ arHartenHymanDelta cfg Ul Ur k :=
  hartenHymanDelta_nonneg _ _ _

/-- Diagonal vanishing `arHartenHymanDelta cfg U U = 0` on `arPosCone` under `cfg.IsPhysical`. -/
theorem arHartenHymanDelta_self {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    arHartenHymanDelta cfg U U = 0 := by
  have hpm := roeAvgMotoPressure_self hcfg hU
  have hpc := roeAvgCarPressure_self hcfg hU
  have hvm := roeAvgMotoSpeed_self hcfg hU
  have hvc := roeAvgCarSpeed_self hcfg hU
  ext k
  fin_cases k <;>
    simp [arHartenHymanDelta_def, hartenHymanDelta_def, hpm, hpc, hvm, hvc]

/-- Harten–Hyman entropy-fixed absolute Roe dissipation matrix $e |\Gamma| e^{-1}$ formed from
the averaged eigenvectors and `hartenHymanSpeed`. -/
noncomputable def arEntropyRoeMatrix (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ)
    (delta : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  roeSpectralMatrix (paperRoeRightEigenvector cfg Ul Ur) (paperRoeLeftEigenvector cfg Ul Ur)
    (fun k ↦ hartenHymanSpeed (paperRoeEigenvalue cfg Ul Ur k) (delta k))

/-- Defining formula for `arEntropyRoeMatrix`. -/
theorem arEntropyRoeMatrix_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) (delta : Fin 4 → ℝ) :
    arEntropyRoeMatrix cfg Ul Ur delta =
      roeSpectralMatrix (paperRoeRightEigenvector cfg Ul Ur) (paperRoeLeftEigenvector cfg Ul Ur)
        (fun k ↦ hartenHymanSpeed (paperRoeEigenvalue cfg Ul Ur k) (delta k)) := rfl

/-- Wave-strength Roe numerical flux $\overline{F} = \frac{1}{2}\bigl(f(U_l) + f(U_r) -
\sum_i s_i |\overline{\lambda}_i| \overline{r}_i\bigr)$ for the two-class Aw–Rascle system. -/
noncomputable def arRoeWaveFlux (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) : Fin 4 → ℝ :=
  roeWaveFlux (arFlux cfg) (paperRoeWaveStrength cfg Ul Ur) (paperRoeEigenvalue cfg Ul Ur)
    (paperRoeRightEigenvector cfg Ul Ur) Ul Ur

/-- Defining formula for `arRoeWaveFlux`. -/
theorem arRoeWaveFlux_def (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    arRoeWaveFlux cfg Ul Ur = roeWaveFlux (arFlux cfg) (paperRoeWaveStrength cfg Ul Ur)
      (paperRoeEigenvalue cfg Ul Ur) (paperRoeRightEigenvector cfg Ul Ur) Ul Ur := rfl

/-- Matrix left-inversion $e^{-1} e = I$ for `paperRoeLeftEigenvector` and
`paperRoeRightEigenvector` on `arPosCone`. -/
theorem roeLeftMatrix_paper_mul_roeEigenMatrix_eq_one {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    roeLeftMatrix (paperRoeLeftEigenvector cfg Ul Ur) *
        roeEigenMatrix (paperRoeRightEigenvector cfg Ul Ur) = 1 :=
  roeLeftMatrix_mul_roeEigenMatrix_eq_one
    (paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr)

/-- Matrix right-inversion $e e^{-1} = I$ for `paperRoeRightEigenvector` and
`paperRoeLeftEigenvector` on `arPosCone`. -/
theorem roeEigenMatrix_paper_mul_roeLeftMatrix_eq_one {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    roeEigenMatrix (paperRoeRightEigenvector cfg Ul Ur) *
        roeLeftMatrix (paperRoeLeftEigenvector cfg Ul Ur) = 1 :=
  mul_eq_one_comm.mp (roeLeftMatrix_paper_mul_roeEigenMatrix_eq_one hcfg hl hr)

/-- Equivalence between `roeCenteredMatrixFlux` using `arEntropyRoeMatrix` at $\delta = 0$ and
`arRoeWaveFlux` on `arPosCone`. -/
theorem roeCenteredMatrixFlux_arEntropyRoeMatrix_zero_eq_arRoeWaveFlux {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    roeCenteredMatrixFlux (arFlux cfg)
        (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (fun _ ↦ 0)) Ul Ur =
      arRoeWaveFlux cfg Ul Ur := by
  have heq : roeCenteredMatrixFlux (arFlux cfg)
        (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (fun _ ↦ 0)) Ul Ur =
      roeCenteredMatrixFlux (arFlux cfg) (fun _ _ ↦ roeSpectralMatrix
        (paperRoeRightEigenvector cfg Ul Ur) (paperRoeLeftEigenvector cfg Ul Ur)
        (fun i ↦ |paperRoeEigenvalue cfg Ul Ur i|)) Ul Ur := by
    simp [roeCenteredMatrixFlux_def, arEntropyRoeMatrix_def]
  rw [heq, roeCenteredMatrixFlux_roeSpectralMatrix_eq_roeWaveFlux (arFlux cfg)
    (paperRoeLeftEigenvector_dotProduct_paperRoeRightEigenvector hcfg hl hr)
    (sub_eq_sum_paperRoeWaveStrength_smul hcfg hl hr), arRoeWaveFlux_def]

/-- Diagonal flux consistency of the entropy-fixed centered Roe numerical flux. -/
theorem roeCenteredMatrixFlux_arEntropyRoeMatrix_self (cfg : TrafficGeometry)
    (delta : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ) (U : Fin 4 → ℝ) :
    roeCenteredMatrixFlux (arFlux cfg)
      (fun uL uR ↦ arEntropyRoeMatrix cfg uL uR (delta uL uR)) U U = arFlux cfg U :=
  roeCenteredMatrixFlux_self (arFlux cfg) _ U

/-- Diagonal flux consistency of `arRoeWaveFlux`. -/
@[simp, grind =]
theorem arRoeWaveFlux_self (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRoeWaveFlux cfg U U = arFlux cfg U :=
  roeWaveFlux_self (arFlux cfg) (fun i ↦ by simp) _ U

/-! ### 4. Two-Step Operator Splitting and Periodic Mass Conservation -/

/-- Two-step operator-splitting finite-volume update combining a conservative flux step with an
explicit relaxation source step `arSource`. -/
noncomputable def arSplitUpdate (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) (j : ℤ) : Fin 4 → ℝ :=
  splitConservativeUpdate dt dx (arSource cfg vEqMoto vEqCar) u F j

/-- Defining formula for `arSplitUpdate`. -/
theorem arSplitUpdate_def (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) (j : ℤ) : arSplitUpdate cfg vEqMoto vEqCar dt dx u F j =
      splitConservativeUpdate dt dx (arSource cfg vEqMoto vEqCar) u F j := rfl

/-- Motorcycle density component of `arSplitUpdate` reduces to the homogeneous conservative
update because `arSource` has zero mass-equation source. -/
@[simp, grind =]
theorem arSplitUpdate_zero (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) (j : ℤ) :
    arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 0 = conservativeUpdate dt dx u F j 0 := by
  simp [arSplitUpdate_def, splitConservativeUpdate_def]

/-- Car density component of `arSplitUpdate` reduces to the homogeneous conservative update
because `arSource` has zero mass-equation source. -/
@[simp, grind =]
theorem arSplitUpdate_two (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) (j : ℤ) :
    arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 2 = conservativeUpdate dt dx u F j 2 := by
  simp [arSplitUpdate_def, splitConservativeUpdate_def]

/-- Exact discrete motorcycle mass conservation for `arSplitUpdate` under matching boundary
numerical fluxes, independent of the relaxation source `arSource`. -/
theorem sum_Icc_arSplitUpdate_zero_eq (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hF : F jMax 0 = F (jMin - 1) 0) :
    ∑ j ∈ Finset.Icc jMin jMax, arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 0 =
      ∑ j ∈ Finset.Icc jMin jMax, u j 0 := by
  simp only [arSplitUpdate_zero]
  exact sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx (fun k ↦ u k 0) (fun k ↦ F k 0) h hF

/-- Exact discrete car mass conservation for `arSplitUpdate` under matching boundary numerical
fluxes, independent of the relaxation source `arSource`. -/
theorem sum_Icc_arSplitUpdate_two_eq (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (u F : ℤ → Fin 4 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hF : F jMax 2 = F (jMin - 1) 2) :
    ∑ j ∈ Finset.Icc jMin jMax, arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 2 =
      ∑ j ∈ Finset.Icc jMin jMax, u j 2 := by
  simp only [arSplitUpdate_two]
  exact sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx (fun k ↦ u k 2) (fun k ↦ F k 2) h hF

/-- Periodic discrete mass conservation for both vehicle classes under `arSplitUpdate` with
arbitrary relaxation sources `arSource` and any two-point numerical flux `numFlux`. -/
theorem sum_Icc_arSplitUpdate_periodic (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (numFlux : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    {u : ℤ → Fin 4 → ℝ} {P : ℤ} (hP : 1 ≤ P) (hper : ∀ k : ℤ, u (k + P) = u k) (jMin : ℤ) :
    let F : ℤ → Fin 4 → ℝ := fun k ↦ numFlux (u k) (u (k + 1))
    (∑ j ∈ Finset.Icc jMin (jMin + P - 1), arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 0 =
        ∑ j ∈ Finset.Icc jMin (jMin + P - 1), u j 0) ∧
      (∑ j ∈ Finset.Icc jMin (jMin + P - 1), arSplitUpdate cfg vEqMoto vEqCar dt dx u F j 2 =
        ∑ j ∈ Finset.Icc jMin (jMin + P - 1), u j 2) := by
  intro F; have hle : jMin ≤ jMin + P - 1 := by omega
  have hF : F (jMin + P - 1) = F (jMin - 1) := by
    have h1 : u (jMin + P - 1) = u (jMin - 1) := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hper (jMin - 1)
    have h2 : u (jMin + P - 1 + 1) = u jMin := by simpa [sub_add_cancel] using hper jMin
    dsimp only [F]; rw [h1, h2, sub_add_cancel]
  exact ⟨sum_Icc_arSplitUpdate_zero_eq cfg vEqMoto vEqCar dt dx u F hle (congrFun hF 0),
    sum_Icc_arSplitUpdate_two_eq cfg vEqMoto vEqCar dt dx u F hle (congrFun hF 2)⟩

/-- Constant equilibrium preservation for `arSplitUpdate`: a spatially constant equilibrium state
with constant numerical flux is fixed by the splitting update. -/
theorem arSplitUpdate_const_equilibrium (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (dt dx : ℝ) (U f0 : Fin 4 → ℝ) (hm : vEqMoto (psiMoto cfg * U 0) = consToPrim cfg U 1)
    (hc : vEqCar (psiCar cfg * U 2) = consToPrim cfg U 3) (j : ℤ) :
    arSplitUpdate cfg vEqMoto vEqCar dt dx (fun _ ↦ U) (fun _ ↦ f0) j = U := by
  have hs : arSource cfg vEqMoto vEqCar U = 0 := by ext i; fin_cases i <;> simp [hm, hc]
  exact splitConservativeUpdate_const_equilibrium dt dx _ U f0 hs j

end Papers.arxiv_2306_00692
