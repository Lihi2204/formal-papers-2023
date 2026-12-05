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

/-!
# Property (C) Discrepancy and Globally Conservative Roe Matrix Repair

Formalization of the Rankine–Hugoniot jump analysis, Property (C) counterexamples, and repaired
globally conservative Roe matrix for the two-class non-lane-based Aw–Rascle traffic flow model from
Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Partial jump conservation of `paperRoeMatrix`**: exact Rankine–Hugoniot jump identity
   across pure-velocity jumps with equal densities
   (`paperRoeMatrix_mulVec_sub_eq_of_densities_eq`).
2. **Counterexamples to global Property (C) for `paperRoeMatrix`**: explicit proofs that
   `paperRoeMatrix` violates `IsConservativeRoeMatrix` on `arPosCone` across density jumps for
   $\gamma_m = 1$ (`not_isConservativeRoeMatrix_paperRoeMatrix_of_gammaMoto_eq_one`) and for
   `tableOneGeometry (1 / 5)` (`not_isConservativeRoeMatrix_paperRoeMatrix_tableOne`).
3. **Repaired Roe matrix and full Toro theorem**: `repairedRoeMatrix` built from
   `repairedRoeSpeed`, `repairedRoePressureAvg`, and `repairedRoeProdSlope`, with eigenvalues
   `repairedRoeEigenvalue`, biorthogonal eigenvectors `repairedRoeRightEigenvector` and
   `repairedRoeLeftEigenvector`, strict spectral gap
   `repairedRoePressureAvg_lt_repairedRoeProdSlope`, spectral reconstruction, and all three Toro
   properties globally on `arPosCone` (`isRoeMatrix_repairedRoeMatrix`).

## Main declarations

- `Papers.arxiv_2306_00692.paperRoeMatrix_mulVec_sub_eq_of_densities_eq`,
  `Papers.arxiv_2306_00692.not_isConservativeRoeMatrix_paperRoeMatrix_of_gammaMoto_eq_one`,
  `Papers.arxiv_2306_00692.not_isConservativeRoeMatrix_paperRoeMatrix_tableOne`.
- `Papers.arxiv_2306_00692.repairedRoeSpeed`,
  `Papers.arxiv_2306_00692.repairedRoePressureAvg`,
  `Papers.arxiv_2306_00692.repairedRoeProdSlope`,
  `Papers.arxiv_2306_00692.repairedRoeBlock`, `Papers.arxiv_2306_00692.repairedRoeMatrix`,
  `Papers.arxiv_2306_00692.repairedRoeEigenvalue`,
  `Papers.arxiv_2306_00692.repairedRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.repairedRoeLeftEigenvector`.
- `Papers.arxiv_2306_00692.repairedRoePressureAvg_lt_repairedRoeProdSlope`,
  `Papers.arxiv_2306_00692.isRightEigenpair_repairedRoeMatrix`,
  `Papers.arxiv_2306_00692.repairedRoeLeftEigenvector_dotProduct_repairedRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.linearIndependent_repairedRoeRightEigenvector`,
  `Papers.arxiv_2306_00692.repairedRoeMatrix_eq_roeSpectralMatrix`,
  `Papers.arxiv_2306_00692.isHyperbolicRoeMatrix_repairedRoeMatrix`,
  `Papers.arxiv_2306_00692.repairedRoeMatrix_self`,
  `Papers.arxiv_2306_00692.isConsistentRoeMatrix_repairedRoeMatrix`,
  `Papers.arxiv_2306_00692.isConservativeRoeMatrix_repairedRoeMatrix`,
  `Papers.arxiv_2306_00692.isRoeMatrix_repairedRoeMatrix`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: lines 483–534
  (Property (C) of Theorem `RoeMatrixTheorem`, equation `PropertyCofTheorem`).

## Formalization Notes

- **Property (C) discrepancy on density jumps (`Manu1ArXivSubmission.tex`, lines 483–534)**:
  because $f(U(Z))$ has non-quadratic pressure exponents $2(1 + \gamma_i) > 2$ and
  $1 + 2\gamma_i > 1$ for $\gamma_i > 0$, evaluating the Jacobian at the arithmetic midpoint
  $\overline{Z}$ yields `paperRoeMatrix`, which satisfies Toro Properties (A) and (B) and jump
  conservation when densities match, yet fails `IsConservativeRoeMatrix` across density jumps.
  Replacing the averaged pressure and product slope with `repairedRoePressureAvg` and
  `repairedRoeProdSlope` yields `repairedRoeMatrix`, satisfying `IsRoeMatrix` globally on
  `arPosCone`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open NumericalAnalysis.FiniteVolume PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### 1. Partial Jump Conservation and Property (C) Counterexamples for `paperRoeMatrix` -/

private lemma avg_sqrt_rpow_two_mul {ψ γ ρ : ℝ} (hψ : 0 < ψ) (hρ : 0 < ρ) :
    ψ ^ γ * ((1 / 2 : ℝ) * (Real.sqrt ρ + Real.sqrt ρ)) ^ (2 * γ) = (ψ * ρ) ^ γ := by
  rw [show (1 / 2 : ℝ) * (Real.sqrt ρ + Real.sqrt ρ) = Real.sqrt ρ by ring, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hρ.le, show (1 / 2 : ℝ) * (2 * γ) = γ by ring, Real.mul_rpow hψ.le hρ.le]

private lemma ratio_same_rho {ρ Xl Xr : ℝ} (hρ : 0 < ρ) :
    (Xr / Real.sqrt ρ + Xl / Real.sqrt ρ) / (Real.sqrt ρ + Real.sqrt ρ) =
      (Xr + Xl) / (2 * ρ) := by
  have hs : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  field_simp [hs]; rw [Real.sq_sqrt hρ.le]; ring

/-- Partial Property (C) for `paperRoeMatrix`: exact Rankine–Hugoniot jump consistency holds
across pure-velocity jumps where motorcycle and car densities agree (`Ul 0 = Ur 0` and
`Ul 2 = Ur 2`). -/
theorem paperRoeMatrix_mulVec_sub_eq_of_densities_eq {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone)
    (h0 : Ul 0 = Ur 0) (h2 : Ul 2 = Ur 2) :
    (paperRoeMatrix cfg Ul Ur).mulVec (Ur - Ul) = arFlux cfg Ur - arFlux cfg Ul := by
  have hpm : roeAvgMotoPressure cfg Ul Ur = motoPressure cfg (Ur 0) := by
    rw [roeAvgMotoPressure_def, roeParamAvg_zero, ← h0, motoPressure_def]
    exact avg_sqrt_rpow_two_mul (psiMoto_pos hcfg) hl.1
  have hpc : roeAvgCarPressure cfg Ul Ur = carPressure cfg (Ur 2) := by
    rw [roeAvgCarPressure_def, roeParamAvg_two, ← h2, carPressure_def]
    exact avg_sqrt_rpow_two_mul (psiCar_pos hcfg) hl.2
  have hwm : roeAvgMotoSpeed cfg Ul Ur =
      (Ur 1 + Ul 1) / (2 * Ur 0) - motoPressure cfg (Ur 0) := by
    have hs := roeAvgMotoSpeed_add_pressure_eq cfg Ul Ur
    rw [h0, ratio_same_rho hr.1] at hs; linarith
  have hwc : roeAvgCarSpeed cfg Ul Ur =
      (Ur 3 + Ul 3) / (2 * Ur 2) - carPressure cfg (Ur 2) := by
    have hs := roeAvgCarSpeed_add_pressure_eq cfg Ul Ur
    rw [h2, ratio_same_rho hr.2] at hs; linarith
  ext i
  match i with
  | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, hpm]
  | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, hpm, hwm]
         field_simp [hr.1.ne']; ring
  | 2 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, hpc]
  | 3 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, hpc, hwc]
         field_simp [hr.2.ne']; ring

private lemma roeParamAvg_one_four_zero (a b c d : ℝ) :
    roeParamAvg ![1, a, c, d] ![4, b, c, d] 0 = 3 / 2 := by
  rw [roeParamAvg_zero]; simp only [Matrix.cons_val_zero, Real.sqrt_one]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Counterexample in the linear pressure case: for any physically admissible configuration with
`cfg.gammaMoto = 1`, `paperRoeMatrix cfg` violates `IsConservativeRoeMatrix` on `arPosCone` at the
pure-density jump from `![1, 0, 1, 0]` to `![4, 0, 1, 0]`. -/
theorem not_isConservativeRoeMatrix_paperRoeMatrix_of_gammaMoto_eq_one {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) (hgm : cfg.gammaMoto = 1) :
    ¬ IsConservativeRoeMatrix (arFlux cfg) (paperRoeMatrix cfg) arPosCone := by
  intro hcons; rw [isConservativeRoeMatrix_iff] at hcons
  let Ul : Fin 4 → ℝ := ![1, 0, 1, 0]; let Ur : Fin 4 → ℝ := ![4, 0, 1, 0]
  have hrow := congrFun (hcons Ul (by simp [Ul]) Ur (by simp [Ur])) 0
  have hpm : roeAvgMotoPressure cfg Ul Ur = (9 / 4 : ℝ) * psiMoto cfg := by
    rw [roeAvgMotoPressure_def, roeParamAvg_one_four_zero, hgm]; norm_num; ring
  have hmul : (paperRoeMatrix cfg Ul Ur).mulVec (Ur - Ul) 0 = -(27 / 2 : ℝ) * psiMoto cfg := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, paperRoeMatrix_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      hpm, hgm]
    norm_num [Ul, Ur]; ring
  have hflux : (arFlux cfg Ur - arFlux cfg Ul) 0 = -(15 : ℝ) * psiMoto cfg := by
    simp only [Pi.sub_apply, arFlux_zero, motoPressure_def, hgm, Real.rpow_one]
    norm_num [Ul, Ur]; ring
  rw [hmul, hflux] at hrow; linarith [psiMoto_pos hcfg]

private lemma tableOne_erratum_rpow_ineq :
    3 * 3.23 * (9 / 4 : ℝ) ^ (2.23 : ℝ) < (4 : ℝ) ^ (3.23 : ℝ) - 1 := by
  have h94 : (9 / 4 : ℝ) ^ (2.23 : ℝ) < (9 / 4 : ℝ) ^ (2.25 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h94_split : (9 / 4 : ℝ) ^ (2.25 : ℝ) =
      (9 / 4 : ℝ) ^ (2 : ℝ) * (9 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h94_root : (9 / 4 : ℝ) ^ (1 / 4 : ℝ) < 5 / 4 := lt_of_pow_lt_pow_left₀ 4 (by positivity)
    (by calc ((9 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 9 / 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ < (5 / 4 : ℝ) ^ (4 : ℕ) := by norm_num)
  have h4 : (4 : ℝ) ^ (3.2 : ℝ) < (4 : ℝ) ^ (3.23 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h4_split : (4 : ℝ) ^ (3.2 : ℝ) = (4 : ℝ) ^ (3 : ℝ) * (4 : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h4_root : (1.3 : ℝ) < (4 : ℝ) ^ (1 / 5 : ℝ) := lt_of_pow_lt_pow_left₀ 5 (by positivity)
    (by calc (1.3 : ℝ) ^ (5 : ℕ) < 4 := by norm_num
          _ = ((4 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  nlinarith

/-- Counterexample for the empirical parameters: `paperRoeMatrix` violates
`IsConservativeRoeMatrix` on `arPosCone` for the physical configuration `tableOneGeometry (1 / 5)`
at the state pair `![1, 1, 1, 1]` and `![4, 2, 1, 1]`. -/
theorem not_isConservativeRoeMatrix_paperRoeMatrix_tableOne :
    ¬ IsConservativeRoeMatrix (arFlux (tableOneGeometry (1 / 5)))
        (paperRoeMatrix (tableOneGeometry (1 / 5))) arPosCone := by
  intro hcons; rw [isConservativeRoeMatrix_iff] at hcons
  let cfg := tableOneGeometry (1 / 5)
  let Ul : Fin 4 → ℝ := ![1, 1, 1, 1]; let Ur : Fin 4 → ℝ := ![4, 2, 1, 1]
  have hcfg : cfg.IsPhysical := isPhysical_tableOneGeometry_fifth
  have hrow := congrFun (hcons Ul (by simp [Ul]) Ur (by simp [Ur])) 0
  have hgm : cfg.gammaMoto = 2.23 := tableOneGeometry_gammaMoto (1 / 5)
  have hpow94 : (3 / 2 : ℝ) ^ (2 * (2.23 : ℝ)) = (9 / 4 : ℝ) ^ (2.23 : ℝ) := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have hpm :
      roeAvgMotoPressure cfg Ul Ur = psiMoto cfg ^ (2.23 : ℝ) * (9 / 4 : ℝ) ^ (2.23 : ℝ) := by
    rw [roeAvgMotoPressure_def, roeParamAvg_one_four_zero, hgm, hpow94]
  have hmul : (paperRoeMatrix cfg Ul Ur).mulVec (Ur - Ul) 0 =
      1 - psiMoto cfg ^ (2.23 : ℝ) * (3 * 3.23 * (9 / 4 : ℝ) ^ (2.23 : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, paperRoeMatrix_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      hpm, hgm]
    norm_num [Ul, Ur]; ring
  have h4p : (4 : ℝ) * (4 : ℝ) ^ (223 / 100 : ℝ) = (4 : ℝ) ^ (323 / 100 : ℝ) := by
    calc (4 : ℝ) * (4 : ℝ) ^ (223 / 100 : ℝ)
        = (4 : ℝ) ^ (1 : ℝ) * (4 : ℝ) ^ (223 / 100 : ℝ) := by rw [Real.rpow_one]
      _ = (4 : ℝ) ^ (1 + 223 / 100 : ℝ) := (Real.rpow_add (by norm_num) 1 (223 / 100)).symm
      _ = (4 : ℝ) ^ (323 / 100 : ℝ) := by norm_num
  have hflux : (arFlux cfg Ur - arFlux cfg Ul) 0 =
      1 - psiMoto cfg ^ (2.23 : ℝ) * ((4 : ℝ) ^ (3.23 : ℝ) - 1) := by
    simp only [Pi.sub_apply, arFlux_zero]
    rw [motoPressure_eq_mul_rpow hcfg (by norm_num [Ur]),
      motoPressure_eq_mul_rpow hcfg (by norm_num [Ul]), hgm]
    norm_num [Ul, Ur]; linear_combination -psiMoto cfg ^ (223 / 100 : ℝ) * h4p
  rw [hmul, hflux] at hrow
  have hψp : 0 < psiMoto cfg ^ (2.23 : ℝ) := Real.rpow_pos_of_pos (psiMoto_pos hcfg) _
  have heq : 3 * 3.23 * (9 / 4 : ℝ) ^ (2.23 : ℝ) = (4 : ℝ) ^ (3.23 : ℝ) - 1 :=
    mul_left_cancel₀ hψp.ne' (by linarith)
  linarith [tableOne_erratum_rpow_ineq]

/-! ### 2. Repaired Roe Matrix, Spectral Structure, and Full Toro Theorem -/

/-- Roe-averaged generalized momentum speed
$\widetilde{w}(\rho_l, X_l, \rho_r, X_r) =
\frac{X_r / \sqrt{\rho_r} + X_l / \sqrt{\rho_l}}{\sqrt{\rho_r} + \sqrt{\rho_l}}$. -/
noncomputable def repairedRoeSpeed (ρl Xl ρr Xr : ℝ) : ℝ :=
  (Xr / Real.sqrt ρr + Xl / Real.sqrt ρl) / (Real.sqrt ρr + Real.sqrt ρl)

/-- Square-root weighted anticipation pressure average
$\widetilde{p}(p_l, p_r, \rho_l, \rho_r) =
\frac{\sqrt{\rho_r}\, p_r + \sqrt{\rho_l}\, p_l}{\sqrt{\rho_r} + \sqrt{\rho_l}}$. -/
noncomputable def repairedRoePressureAvg (pl pr ρl ρr : ℝ) : ℝ :=
  (Real.sqrt ρr * pr + Real.sqrt ρl * pl) / (Real.sqrt ρr + Real.sqrt ρl)

/-- Exact secant slope of the pressure-density product $\rho \mapsto \rho p(\rho)$, falling back
to $(1 + \gamma) p_l$ on the diagonal $\rho_l = \rho_r$. -/
noncomputable def repairedRoeProdSlope (pl pr γ ρl ρr : ℝ) : ℝ :=
  if ρl = ρr then (1 + γ) * pl else (ρr * pr - ρl * pl) / (ρr - ρl)

/-- Single-class $2 \times 2$ block of the repaired Roe matrix parameterized by speed `w`,
averaged pressure `p`, and pressure-product secant slope `a`. -/
def repairedRoeBlock (w p a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-a, 1], ![-(w ^ 2 + (a - p) * w), 2 * w - p]]

/-- Globally conservative, consistent, and hyperbolic $4 \times 4$ Roe matrix
`repairedRoeMatrix cfg Ul Ur` for the two-class Aw–Rascle system on `arPosCone`. -/
noncomputable def repairedRoeMatrix (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let bm := repairedRoeBlock (repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1))
    (repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0))
    (repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
      (Ul 0) (Ur 0))
  let bc := repairedRoeBlock (repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3))
    (repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) (Ul 2) (Ur 2))
    (repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
      (Ul 2) (Ur 2))
  Matrix.of ![![bm 0 0, bm 0 1, 0, 0], ![bm 1 0, bm 1 1, 0, 0],
    ![0, 0, bc 0 0, bc 0 1], ![0, 0, bc 1 0, bc 1 1]]

/-- Exact eigenvalues $(\widetilde{w}_m - \widetilde{a}_m,\, \widetilde{w}_m - \widetilde{p}_m,\,
\widetilde{w}_c - \widetilde{a}_c,\, \widetilde{w}_c - \widetilde{p}_c)$ of `repairedRoeMatrix`.
-/
noncomputable def repairedRoeEigenvalue (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
      repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
        (Ul 0) (Ur 0),
    repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
      repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0),
    repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
      repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
        (Ul 2) (Ur 2),
    repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
      repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) (Ul 2) (Ur 2)]

/-- Exact right eigenvectors of `repairedRoeMatrix` corresponding to `repairedRoeEigenvalue`. -/
noncomputable def repairedRoeRightEigenvector (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
  let pm := repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
    (Ul 0) (Ur 0)
  let am := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
    (Ul 0) (Ur 0)
  let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
  let pc := repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
    (Ul 2) (Ur 2)
  let ac := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
    (Ul 2) (Ur 2)
  ![![1, wm, 0, 0], ![1, wm + (am - pm), 0, 0], ![0, 0, 1, wc], ![0, 0, 1, wc + (ac - pc)]]

/-- Biorthogonal left eigenvectors dual to `repairedRoeRightEigenvector`. -/
noncomputable def repairedRoeLeftEigenvector (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
  let pm := repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
    (Ul 0) (Ur 0)
  let am := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
    (Ul 0) (Ur 0)
  let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
  let pc := repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
    (Ul 2) (Ur 2)
  let ac := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
    (Ul 2) (Ur 2)
  ![![(wm + (am - pm)) / (am - pm), -(1 / (am - pm)), 0, 0],
    ![-wm / (am - pm), 1 / (am - pm), 0, 0],
    ![0, 0, (wc + (ac - pc)) / (ac - pc), -(1 / (ac - pc))],
    ![0, 0, -wc / (ac - pc), 1 / (ac - pc)]]

section RepairedRoeAPI

/-- Defining formula for `repairedRoeSpeed`. -/
theorem repairedRoeSpeed_def (ρl Xl ρr Xr : ℝ) : repairedRoeSpeed ρl Xl ρr Xr =
    (Xr / Real.sqrt ρr + Xl / Real.sqrt ρl) / (Real.sqrt ρr + Real.sqrt ρl) := rfl

/-- Defining formula for `repairedRoePressureAvg`. -/
theorem repairedRoePressureAvg_def (pl pr ρl ρr : ℝ) : repairedRoePressureAvg pl pr ρl ρr =
    (Real.sqrt ρr * pr + Real.sqrt ρl * pl) / (Real.sqrt ρr + Real.sqrt ρl) := rfl

/-- Defining formula for `repairedRoeProdSlope`. -/
theorem repairedRoeProdSlope_def (pl pr γ ρl ρr : ℝ) : repairedRoeProdSlope pl pr γ ρl ρr =
    if ρl = ρr then (1 + γ) * pl else (ρr * pr - ρl * pl) / (ρr - ρl) := rfl

/-- Defining formula for `repairedRoeBlock`. -/
theorem repairedRoeBlock_def (w p a : ℝ) :
    repairedRoeBlock w p a = Matrix.of ![![-a, 1], ![-(w ^ 2 + (a - p) * w), 2 * w - p]] := rfl

/-- Entrywise evaluation of `repairedRoeBlock`. -/
@[simp, grind =] theorem repairedRoeBlock_apply (w p a : ℝ) (i j : Fin 2) :
    repairedRoeBlock w p a i j = ![![-a, 1], ![-(w ^ 2 + (a - p) * w), 2 * w - p]] i j := rfl

variable (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ)

/-- Defining formula for `repairedRoeMatrix`. -/
theorem repairedRoeMatrix_def : repairedRoeMatrix cfg Ul Ur =
    (let bm := repairedRoeBlock (repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1))
       (repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0))
       (repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
         (Ul 0) (Ur 0))
     let bc := repairedRoeBlock (repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3))
       (repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) (Ul 2) (Ur 2))
       (repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
         (Ul 2) (Ur 2))
     Matrix.of ![![bm 0 0, bm 0 1, 0, 0], ![bm 1 0, bm 1 1, 0, 0],
       ![0, 0, bc 0 0, bc 0 1], ![0, 0, bc 1 0, bc 1 1]]) := rfl

/-- Entrywise evaluation of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeMatrix_apply (i j : Fin 4) : repairedRoeMatrix cfg Ul Ur i j =
    (let bm := repairedRoeBlock (repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1))
       (repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0))
       (repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
         (Ul 0) (Ur 0))
     let bc := repairedRoeBlock (repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3))
       (repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) (Ul 2) (Ur 2))
       (repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
         (Ul 2) (Ur 2))
     ![![bm 0 0, bm 0 1, 0, 0], ![bm 1 0, bm 1 1, 0, 0],
       ![0, 0, bc 0 0, bc 0 1], ![0, 0, bc 1 0, bc 1 1]]) i j := rfl

/-- Defining formula for `repairedRoeEigenvalue`. -/
theorem repairedRoeEigenvalue_def : repairedRoeEigenvalue cfg Ul Ur =
    ![repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
        repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
          (Ul 0) (Ur 0),
      repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
        repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0),
      repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
        repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
          (Ul 2) (Ur 2),
      repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
        repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
          (Ul 2) (Ur 2)] := rfl

/-- Acoustic motorcycle eigenvalue $\widetilde{w}_m - \widetilde{a}_m$ of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeEigenvalue_zero :
    repairedRoeEigenvalue cfg Ul Ur 0 = repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
      repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
        (Ul 0) (Ur 0) := rfl

/-- Contact motorcycle eigenvalue $\widetilde{w}_m - \widetilde{p}_m$ of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeEigenvalue_one :
    repairedRoeEigenvalue cfg Ul Ur 1 = repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) -
      repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
        (Ul 0) (Ur 0) := rfl

/-- Acoustic car eigenvalue $\widetilde{w}_c - \widetilde{a}_c$ of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeEigenvalue_two :
    repairedRoeEigenvalue cfg Ul Ur 2 = repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
      repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
        (Ul 2) (Ur 2) := rfl

/-- Contact car eigenvalue $\widetilde{w}_c - \widetilde{p}_c$ of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeEigenvalue_three :
    repairedRoeEigenvalue cfg Ul Ur 3 = repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) -
      repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
        (Ul 2) (Ur 2) := rfl

/-- Defining formula for `repairedRoeRightEigenvector`. -/
theorem repairedRoeRightEigenvector_def : repairedRoeRightEigenvector cfg Ul Ur =
    (let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
     let pm := repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
       (Ul 0) (Ur 0)
     let am := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
       cfg.gammaMoto (Ul 0) (Ur 0)
     let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
     let pc := repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
       (Ul 2) (Ur 2)
     let ac := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
       cfg.gammaCar (Ul 2) (Ur 2)
     ![![1, wm, 0, 0], ![1, wm + (am - pm), 0, 0], ![0, 0, 1, wc],
       ![0, 0, 1, wc + (ac - pc)]]) := rfl

/-- Acoustic motorcycle right eigenvector of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeRightEigenvector_zero :
    repairedRoeRightEigenvector cfg Ul Ur 0 =
      ![1, repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1), 0, 0] := rfl

/-- Contact motorcycle right eigenvector of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeRightEigenvector_one :
    repairedRoeRightEigenvector cfg Ul Ur 1 =
      ![1, repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1) +
        (repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto
          (Ul 0) (Ur 0) - repairedRoePressureAvg (motoPressure cfg (Ul 0))
          (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0)), 0, 0] := rfl

/-- Acoustic car right eigenvector of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeRightEigenvector_two :
    repairedRoeRightEigenvector cfg Ul Ur 2 =
      ![0, 0, 1, repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)] := rfl

/-- Contact car right eigenvector of `repairedRoeMatrix`. -/
@[simp, grind =] theorem repairedRoeRightEigenvector_three :
    repairedRoeRightEigenvector cfg Ul Ur 3 =
      ![0, 0, 1, repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3) +
        (repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar
          (Ul 2) (Ur 2) - repairedRoePressureAvg (carPressure cfg (Ul 2))
          (carPressure cfg (Ur 2)) (Ul 2) (Ur 2))] := rfl

/-- Defining formula for `repairedRoeLeftEigenvector`. -/
theorem repairedRoeLeftEigenvector_def : repairedRoeLeftEigenvector cfg Ul Ur =
    (let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
     let pm := repairedRoePressureAvg (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
       (Ul 0) (Ur 0)
     let am := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
       cfg.gammaMoto (Ul 0) (Ur 0)
     let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
     let pc := repairedRoePressureAvg (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
       (Ul 2) (Ur 2)
     let ac := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
       cfg.gammaCar (Ul 2) (Ur 2)
     ![![(wm + (am - pm)) / (am - pm), -(1 / (am - pm)), 0, 0],
       ![-wm / (am - pm), 1 / (am - pm), 0, 0],
       ![0, 0, (wc + (ac - pc)) / (ac - pc), -(1 / (ac - pc))],
       ![0, 0, -wc / (ac - pc), 1 / (ac - pc)]]) := rfl

/-- Dual left eigenvector `0` biorthogonal to `repairedRoeRightEigenvector`. -/
@[simp, grind =] theorem repairedRoeLeftEigenvector_zero :
    repairedRoeLeftEigenvector cfg Ul Ur 0 =
      (let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
       let d := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
         cfg.gammaMoto (Ul 0) (Ur 0) - repairedRoePressureAvg (motoPressure cfg (Ul 0))
         (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0)
       ![(wm + d) / d, -(1 / d), 0, 0]) := rfl

/-- Dual left eigenvector `1` biorthogonal to `repairedRoeRightEigenvector`. -/
@[simp, grind =] theorem repairedRoeLeftEigenvector_one :
    repairedRoeLeftEigenvector cfg Ul Ur 1 =
      (let wm := repairedRoeSpeed (Ul 0) (Ul 1) (Ur 0) (Ur 1)
       let d := repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
         cfg.gammaMoto (Ul 0) (Ur 0) - repairedRoePressureAvg (motoPressure cfg (Ul 0))
         (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0)
       ![-wm / d, 1 / d, 0, 0]) := rfl

/-- Dual left eigenvector `2` biorthogonal to `repairedRoeRightEigenvector`. -/
@[simp, grind =] theorem repairedRoeLeftEigenvector_two :
    repairedRoeLeftEigenvector cfg Ul Ur 2 =
      (let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
       let d := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
         cfg.gammaCar (Ul 2) (Ur 2) - repairedRoePressureAvg (carPressure cfg (Ul 2))
         (carPressure cfg (Ur 2)) (Ul 2) (Ur 2)
       ![0, 0, (wc + d) / d, -(1 / d)]) := rfl

/-- Dual left eigenvector `3` biorthogonal to `repairedRoeRightEigenvector`. -/
@[simp, grind =] theorem repairedRoeLeftEigenvector_three :
    repairedRoeLeftEigenvector cfg Ul Ur 3 =
      (let wc := repairedRoeSpeed (Ul 2) (Ul 3) (Ur 2) (Ur 3)
       let d := repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
         cfg.gammaCar (Ul 2) (Ur 2) - repairedRoePressureAvg (carPressure cfg (Ul 2))
         (carPressure cfg (Ur 2)) (Ul 2) (Ur 2)
       ![0, 0, -wc / d, 1 / d]) := rfl

end RepairedRoeAPI

private lemma repairedRoePressureAvg_symm (pl pr ρl ρr : ℝ) :
    repairedRoePressureAvg pl pr ρl ρr = repairedRoePressureAvg pr pl ρr ρl := by
  rw [repairedRoePressureAvg_def, repairedRoePressureAvg_def]; ring

private lemma repairedRoeProdSlope_symm_of_ne {pl pr γ ρl ρr : ℝ} (h : ρl ≠ ρr) :
    repairedRoeProdSlope pl pr γ ρl ρr = repairedRoeProdSlope pr pl γ ρr ρl := by
  have h' : ρr ≠ ρl := h.symm
  rw [repairedRoeProdSlope_def, repairedRoeProdSlope_def]; simp only [h, h', ↓reduceIte]
  field_simp [sub_ne_zero.mpr h', sub_ne_zero.mpr h]; ring

private lemma repairedRoePressureAvg_lt_repairedRoeProdSlope_of_lt {ψ γ ρl ρr : ℝ}
    (hψ : 0 < ψ) (hγ : 0 < γ) (hl : 0 < ρl) (hlt : ρl < ρr) :
    repairedRoePressureAvg ((ψ * ρl) ^ γ) ((ψ * ρr) ^ γ) ρl ρr <
      repairedRoeProdSlope ((ψ * ρl) ^ γ) ((ψ * ρr) ^ γ) γ ρl ρr := by
  set pl := (ψ * ρl) ^ γ; set pr := (ψ * ρr) ^ γ
  have hpl_lt : pl < pr :=
    Real.rpow_lt_rpow (mul_pos hψ hl).le (mul_lt_mul_of_pos_left hlt hψ) hγ
  have hsl : 0 < Real.sqrt ρl := Real.sqrt_pos.mpr hl
  have hsr : 0 < Real.sqrt ρr := Real.sqrt_pos.mpr (hl.trans hlt)
  have hp_lt_pr : repairedRoePressureAvg pl pr ρl ρr < pr := by
    rw [repairedRoePressureAvg_def, div_lt_iff₀ (add_pos hsr hsl)]; nlinarith
  have hpr_lt_slope : pr < repairedRoeProdSlope pl pr γ ρl ρr := by
    rw [repairedRoeProdSlope_def]
    split_ifs with h1
    · exact absurd h1 hlt.ne
    · rw [lt_div_iff₀ (sub_pos.mpr hlt)]; nlinarith
  exact hp_lt_pr.trans hpr_lt_slope

/-- Strictly positive spectral gap $\widetilde{a} - \widetilde{p} > 0$ for any power-law
anticipation pressure $p(\rho) = (\psi \rho)^\gamma$ with $\psi > 0$, $\gamma > 0$, and positive
densities $\rho_l, \rho_r > 0$. -/
theorem repairedRoePressureAvg_lt_repairedRoeProdSlope {ψ γ ρl ρr : ℝ}
    (hψ : 0 < ψ) (hγ : 0 < γ) (hl : 0 < ρl) (hr : 0 < ρr) :
    repairedRoePressureAvg ((ψ * ρl) ^ γ) ((ψ * ρr) ^ γ) ρl ρr <
      repairedRoeProdSlope ((ψ * ρl) ^ γ) ((ψ * ρr) ^ γ) γ ρl ρr := by
  by_cases hρ : ρl = ρr
  · subst hρ
    have hsl : 0 < Real.sqrt ρl := Real.sqrt_pos.mpr hl
    have hp : 0 < (ψ * ρl) ^ γ := Real.rpow_pos_of_pos (mul_pos hψ hl) _
    rw [repairedRoePressureAvg_def, repairedRoeProdSlope_def]; simp only [↓reduceIte]
    have havg : (Real.sqrt ρl * (ψ * ρl) ^ γ + Real.sqrt ρl * (ψ * ρl) ^ γ) /
        (Real.sqrt ρl + Real.sqrt ρl) = (ψ * ρl) ^ γ := by field_simp [hsl.ne']
    rw [havg]; nlinarith
  · rcases lt_or_gt_of_ne hρ with hlt | hgt
    · exact repairedRoePressureAvg_lt_repairedRoeProdSlope_of_lt hψ hγ hl hlt
    · rw [repairedRoePressureAvg_symm, repairedRoeProdSlope_symm_of_ne hρ]
      exact repairedRoePressureAvg_lt_repairedRoeProdSlope_of_lt hψ hγ hr hgt

/-- Right eigenpair verification for `repairedRoeMatrix`:
$\widetilde{A}(U_l, U_r)\,\widetilde{r}_i = \widetilde{\lambda}_i\,\widetilde{r}_i$ for each
mode `i : Fin 4`. -/
theorem isRightEigenpair_repairedRoeMatrix (cfg : TrafficGeometry) (Ul Ur : Fin 4 → ℝ)
    (i : Fin 4) :
    IsRightEigenpair (repairedRoeMatrix cfg Ul Ur) (repairedRoeEigenvalue cfg Ul Ur i)
      (repairedRoeRightEigenvector cfg Ul Ur i) := by
  rw [isRightEigenpair_iff]
  refine ⟨?_, ?_⟩
  · fin_cases i
    · exact fun h ↦ by simpa using congrFun h 0
    · exact fun h ↦ by simpa using congrFun h 0
    · exact fun h ↦ by simpa using congrFun h 2
    · exact fun h ↦ by simpa using congrFun h 2
  · ext k
    match i, k with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 3, 0 | 3, 1 =>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact biorthogonality $l_i \cdot \widetilde{r}_j = \delta_{ij}$ for
`repairedRoeLeftEigenvector` and `repairedRoeRightEigenvector` on `arPosCone` under
`cfg.IsPhysical`. -/
theorem repairedRoeLeftEigenvector_dotProduct_repairedRoeRightEigenvector {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone)
    (i j : Fin 4) :
    repairedRoeLeftEigenvector cfg Ul Ur i ⬝ᵥ repairedRoeRightEigenvector cfg Ul Ur j =
      if i = j then 1 else 0 := by
  have hm : (repairedRoeProdSlope (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0))
      cfg.gammaMoto (Ul 0) (Ur 0) - repairedRoePressureAvg (motoPressure cfg (Ul 0))
      (motoPressure cfg (Ur 0)) (Ul 0) (Ur 0)) ≠ 0 := by
    have hlt := repairedRoePressureAvg_lt_repairedRoeProdSlope (psiMoto_pos hcfg)
      hcfg.gammaMoto_pos hl.1 hr.1
    simp only [← motoPressure_def] at hlt; exact (sub_pos.mpr hlt).ne'
  have hc : (repairedRoeProdSlope (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2))
      cfg.gammaCar (Ul 2) (Ur 2) - repairedRoePressureAvg (carPressure cfg (Ul 2))
      (carPressure cfg (Ur 2)) (Ul 2) (Ur 2)) ≠ 0 := by
    have hlt := repairedRoePressureAvg_lt_repairedRoeProdSlope (psiCar_pos hcfg)
      hcfg.gammaCar_pos hl.2 hr.2
    simp only [← carPressure_def] at hlt; exact (sub_pos.mpr hlt).ne'
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_four] <;>
    field_simp [hm, hc] <;> ring

/-- Linear independence of the four right eigenvectors `repairedRoeRightEigenvector` on
`arPosCone` under `cfg.IsPhysical`. -/
theorem linearIndependent_repairedRoeRightEigenvector {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    LinearIndependent ℝ (repairedRoeRightEigenvector cfg Ul Ur) := by
  rw [Fintype.linearIndependent_iff]; intro c hsum i
  have hdot :
      repairedRoeLeftEigenvector cfg Ul Ur i ⬝ᵥ
          (∑ j : Fin 4, c j • repairedRoeRightEigenvector cfg Ul Ur j) = 0 := by
    rw [hsum, dotProduct_zero]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul,
    repairedRoeLeftEigenvector_dotProduct_repairedRoeRightEigenvector hcfg hl hr] at hdot
  simpa using hdot

/-- Spectral reconstruction `repairedRoeMatrix = R * diag(λ) * L` via `roeSpectralMatrix`. -/
theorem repairedRoeMatrix_eq_roeSpectralMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {Ul Ur : Fin 4 → ℝ} (hl : Ul ∈ arPosCone) (hr : Ur ∈ arPosCone) :
    repairedRoeMatrix cfg Ul Ur =
      roeSpectralMatrix (repairedRoeRightEigenvector cfg Ul Ur)
        (repairedRoeLeftEigenvector cfg Ul Ur) (repairedRoeEigenvalue cfg Ul Ur) :=
  eq_roeSpectralMatrix_of_rightEigenpair
    (roeLeftMatrix_mul_roeEigenMatrix_eq_one
      (repairedRoeLeftEigenvector_dotProduct_repairedRoeRightEigenvector hcfg hl hr))
    (isRightEigenpair_repairedRoeMatrix cfg Ul Ur)

/-- Toro Property (A) (`IsHyperbolicRoeMatrix`): `repairedRoeMatrix cfg` is real-diagonalizable
at every pair of positive-density states in `arPosCone`. -/
theorem isHyperbolicRoeMatrix_repairedRoeMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsHyperbolicRoeMatrix (repairedRoeMatrix cfg) arPosCone :=
  isHyperbolicRoeMatrix_iff.mpr fun _ hl _ hr ↦
    isHyperbolicMatrixAt_of_biorthogonal
      (repairedRoeLeftEigenvector_dotProduct_repairedRoeRightEigenvector hcfg hl hr)
      (isRightEigenpair_repairedRoeMatrix cfg _ _)

private lemma repairedRoeSpeed_self {ρ : ℝ} (hρ : 0 < ρ) (X : ℝ) :
    repairedRoeSpeed ρ X ρ X = X / ρ := by
  rw [repairedRoeSpeed_def]; field_simp [(Real.sqrt_pos.mpr hρ).ne']; rw [Real.sq_sqrt hρ.le]

private lemma repairedRoePressureAvg_self {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ) :
    repairedRoePressureAvg p p ρ ρ = p := by
  rw [repairedRoePressureAvg_def]; field_simp [(Real.sqrt_pos.mpr hρ).ne']

private lemma repairedRoeProdSlope_self (p γ ρ : ℝ) :
    repairedRoeProdSlope p p γ ρ ρ = (1 + γ) * p := by
  rw [repairedRoeProdSlope_def]; simp

/-- Diagonal consistency `repairedRoeMatrix cfg U U = arExactJacobian cfg U` on `arPosCone`. -/
theorem repairedRoeMatrix_self (cfg : TrafficGeometry) {U : Fin 4 → ℝ} (hU : U ∈ arPosCone) :
    repairedRoeMatrix cfg U U = arExactJacobian cfg U := by
  have hwm := repairedRoeSpeed_self hU.1 (U 1); have hwc := repairedRoeSpeed_self hU.2 (U 3)
  have hpm := repairedRoePressureAvg_self hU.1 (motoPressure cfg (U 0))
  have hpc := repairedRoePressureAvg_self hU.2 (carPressure cfg (U 2))
  have ham := repairedRoeProdSlope_self (motoPressure cfg (U 0)) cfg.gammaMoto (U 0)
  have hac := repairedRoeProdSlope_self (carPressure cfg (U 2)) cfg.gammaCar (U 2)
  ext i j
  match i, j with
  | 0, 0 | 2, 2 => simp [hwm, hwc, hpm, hpc, ham, hac]; ring
  | 0, 1 | 2, 3 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 3, 0 | 3, 1 => simp
  | 1, 0 => simp [hwm, hpm, ham, div_pow]; ring
  | 1, 1 => simp [hwm, hpm]; ring
  | 3, 2 => simp [hwc, hpc, hac, div_pow]; ring
  | 3, 3 => simp [hwc, hpc]; ring

/-- Toro Property (B) (`IsConsistentRoeMatrix`): `repairedRoeMatrix cfg` agrees with
`jacobianMatrix (arFlux cfg)` along the diagonal of `arPosCone`. -/
theorem isConsistentRoeMatrix_repairedRoeMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsConsistentRoeMatrix (arFlux cfg) (repairedRoeMatrix cfg) arPosCone :=
  isConsistentRoeMatrix_iff.mpr fun U hU ↦ by
    rw [repairedRoeMatrix_self cfg hU, jacobianMatrix_arFlux_eq_arExactJacobian hcfg hU.1 hU.2]

private lemma repairedRoeBlock_mulVec_jump_zero (ρl Xl ρr Xr pl pr γ : ℝ)
    (hEq : ρl = ρr → pl = pr) :
    (repairedRoeBlock (repairedRoeSpeed ρl Xl ρr Xr) (repairedRoePressureAvg pl pr ρl ρr)
        (repairedRoeProdSlope pl pr γ ρl ρr)).mulVec ![ρr - ρl, Xr - Xl] 0 =
      (Xr - ρr * pr) - (Xl - ρl * pl) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, repairedRoeBlock_apply,
    repairedRoeProdSlope_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hρ : ρl = ρr
  · subst hρ; have hp := hEq rfl; subst hp; simp
  · simp only [hρ, ↓reduceIte]; field_simp [sub_ne_zero.mpr (Ne.symm hρ)]; ring

private lemma block_jump_one_diag_alg (sl Xl Xr pl : ℝ) (hsl : sl ≠ 0) :
    (2 * ((Xr / sl + Xl / sl) / (sl + sl)) - (sl * pl + sl * pl) / (sl + sl)) * (Xr - Xl) =
      (Xr ^ 2 / sl ^ 2 - pl * Xr) - (Xl ^ 2 / sl ^ 2 - pl * Xl) := by
  field_simp [hsl]; ring

private lemma block_jump_one_alg (sl sr Xl Xr pl pr : ℝ)
    (hsl : sl ≠ 0) (hsr : sr ≠ 0) (hslr : sr + sl ≠ 0) (hsub : sr ^ 2 - sl ^ 2 ≠ 0) :
    let w := (Xr / sr + Xl / sl) / (sr + sl);
    let p := (sr * pr + sl * pl) / (sr + sl);
    let a := (sr ^ 2 * pr - sl ^ 2 * pl) / (sr ^ 2 - sl ^ 2);
    -(w ^ 2 + (a - p) * w) * (sr ^ 2 - sl ^ 2) + (2 * w - p) * (Xr - Xl) =
      (Xr ^ 2 / sr ^ 2 - pr * Xr) - (Xl ^ 2 / sl ^ 2 - pl * Xl) := by
  dsimp only; field_simp [hsl, hsr, hslr, hsub]; ring

private lemma repairedRoeBlock_mulVec_jump_one (ρl Xl ρr Xr pl pr γ : ℝ)
    (hl : 0 < ρl) (hr : 0 < ρr) (hEq : ρl = ρr → pl = pr) :
    (repairedRoeBlock (repairedRoeSpeed ρl Xl ρr Xr) (repairedRoePressureAvg pl pr ρl ρr)
        (repairedRoeProdSlope pl pr γ ρl ρr)).mulVec ![ρr - ρl, Xr - Xl] 1 =
      (Xr ^ 2 / ρr - pr * Xr) - (Xl ^ 2 / ρl - pl * Xl) := by
  have hsl := (Real.sqrt_pos.mpr hl).ne'; have hsr := (Real.sqrt_pos.mpr hr).ne'
  have hslr := (add_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hl)).ne'
  have hsql : Real.sqrt ρl ^ 2 = ρl := Real.sq_sqrt hl.le
  have hsqr : Real.sqrt ρr ^ 2 = ρr := Real.sq_sqrt hr.le
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, repairedRoeBlock_apply,
    repairedRoeSpeed_def, repairedRoePressureAvg_def, repairedRoeProdSlope_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hρ : ρl = ρr
  · subst hρ; have hp := hEq rfl; subst hp; simp only [↓reduceIte, sub_self, mul_zero, zero_add]
    simpa only [hsql] using block_jump_one_diag_alg (Real.sqrt ρl) Xl Xr pl hsl
  · simp only [hρ, ↓reduceIte]
    have hsub : Real.sqrt ρr ^ 2 - Real.sqrt ρl ^ 2 ≠ 0 := by
      rw [hsql, hsqr]; exact sub_ne_zero.mpr (Ne.symm hρ)
    simpa only [hsql, hsqr] using
      block_jump_one_alg (Real.sqrt ρl) (Real.sqrt ρr) Xl Xr pl pr hsl hsr hslr hsub

/-- Toro Property (C) (`IsConservativeRoeMatrix`): `repairedRoeMatrix cfg` satisfies the exact
Rankine–Hugoniot jump condition globally on `arPosCone`. -/
theorem isConservativeRoeMatrix_repairedRoeMatrix (cfg : TrafficGeometry) :
    IsConservativeRoeMatrix (arFlux cfg) (repairedRoeMatrix cfg) arPosCone := by
  rw [isConservativeRoeMatrix_iff]; intro Ul hl Ur hr; ext i
  match i with
  | 0 =>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repairedRoeProdSlope_def] using
      repairedRoeBlock_mulVec_jump_zero (Ul 0) (Ul 1) (Ur 0) (Ur 1)
        (motoPressure cfg (Ul 0)) (motoPressure cfg (Ur 0)) cfg.gammaMoto (fun h ↦ by rw [h])
  | 1 =>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repairedRoeSpeed_def,
        repairedRoePressureAvg_def, repairedRoeProdSlope_def] using
      repairedRoeBlock_mulVec_jump_one (Ul 0) (Ul 1) (Ur 0) (Ur 1) (motoPressure cfg (Ul 0))
        (motoPressure cfg (Ur 0)) cfg.gammaMoto hl.1 hr.1 (fun h ↦ by rw [h])
  | 2 =>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repairedRoeProdSlope_def] using
      repairedRoeBlock_mulVec_jump_zero (Ul 2) (Ul 3) (Ur 2) (Ur 3)
        (carPressure cfg (Ul 2)) (carPressure cfg (Ur 2)) cfg.gammaCar (fun h ↦ by rw [h])
  | 3 =>
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repairedRoeSpeed_def,
        repairedRoePressureAvg_def, repairedRoeProdSlope_def] using
      repairedRoeBlock_mulVec_jump_one (Ul 2) (Ul 3) (Ur 2) (Ur 3) (carPressure cfg (Ul 2))
        (carPressure cfg (Ur 2)) cfg.gammaCar hl.2 hr.2 (fun h ↦ by rw [h])

/-- Full Toro Roe-matrix theorem: `repairedRoeMatrix cfg` satisfies all three Toro properties
(`IsRoeMatrix`: hyperbolicity, consistency, and jump conservation) globally on `arPosCone`. -/
theorem isRoeMatrix_repairedRoeMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsRoeMatrix (arFlux cfg) (repairedRoeMatrix cfg) arPosCone :=
  isRoeMatrix_iff.mpr
    ⟨isHyperbolicRoeMatrix_repairedRoeMatrix hcfg,
      isConsistentRoeMatrix_repairedRoeMatrix hcfg,
      isConservativeRoeMatrix_repairedRoeMatrix cfg⟩

end Papers.arxiv_2306_00692
