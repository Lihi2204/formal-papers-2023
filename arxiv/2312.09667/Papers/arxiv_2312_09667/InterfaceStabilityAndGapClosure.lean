module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.ConvergenceAndIntegration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Theorem 5.5 (`ℓ = 1`), Defect-Chain Stability, and Appendix B Band-Gap Closure

This module completes the formalization of arXiv:2312.09667v1 under standard Lean axioms by
connecting the asymptotic defect-chain eigenpair results directly to Sections 5.3, 6, and
Appendix B:

- `subwavelength_interface_frequency_convergence`: specialization of Theorem 5.5 (`(5.7)`–`(5.8)`)
  to unit resonator length `ℓ = 1`, including the uniform small-`δ` bound `< A' e^{-B (4m + 1)}`.
- `gap_interface_mode_stability` and `gap_interface_mode_stability_eventually`: specialization of
  Theorem 6.3 directly to `defectGapEigenvalue` and
  `defectGapEigenvector`, together with the `s₁ = 1, s₂ = 2` quantitative witness (`δ₀ ≈ 0.219`).
- Appendix B self-spacing analysis (`s₁ = s₂ = s > 0`): exact band-gap closure
  `Γ = ∅`, degeneracy of `blochDimerMatrix s s π`, non-unit norm of `lowerBlochMode s s π`, and
  exact Zak phase `π / 2 ≠ π` refuting the literal `s₁ ≥ s₂` quantization claim.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix MeasureTheory Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ## Theorem 5.5 (`ℓ = 1` Specialization Matching `(5.7)`–`(5.8)`) -/

/-- **Theorem 5.5 (`ℓ = 1`)**: specialization of
`subwavelength_interface_frequency_convergence_of_ell` to unit resonator length `ℓ = 1`, matching
`(5.7)` and `(5.8)` of arXiv:2312.09667v1. In addition to the `v_b √δ` bound, for small
`δ ∈ (0, 1)` the genuine Helmholtz interface eigenfrequency `ω m δ` satisfies
`‖ω_i(δ) - ω m δ‖ < A' e^{-B (4m + 1)}` with `A', B > 0` independent of `m` and `δ`. -/
theorem subwavelength_interface_frequency_convergence {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (mat : MaterialParams) :
    let c : ∀ m : ℕ, ResonatorChain (4 * m + 1) := fun m ↦
      { ell := 1
        spacing := defectDimerSpacings m s₁ s₂
        hell := zero_lt_one
        hspacing := defectDimerSpacings_pos hs₁ (lt_trans hs₁ hs₁₂) }
    let x₀ : ℕ → ℝ := fun m ↦ (c m).xL ⟨2 * m, by omega⟩
    let lam0 : ℝ :=
      (1 / 2) * (-Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2) + 3 / s₁ + 3 / s₂)
    ∃ A' > 0, ∃ A > 0, ∃ B > 0, ∃ C_x > 0, ∃ γ_x > 0, ∃ ω : ℕ → ℝ → ℂ,
      ∃ u : ℕ → ℝ → ℝ → ℂ,
      ∀ᶠ m : ℕ in atTop,
        (∃! lam ∈ asymptoticSpectralGap s₁ s₂,
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) ∧
        IsSubwavelengthResonance (c m) mat (ω m) ∧
        (∃ C_m > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖ω m δ - (mat.waveSpeedB * Real.sqrt (δ * defectGapEigenvalue m s₁ s₂) : ℂ)‖ ≤
            C_m * δ) ∧
        (∀ δ > 0,
          |mat.waveSpeedB * Real.sqrt (δ * lam0) -
              mat.waveSpeedB * Real.sqrt (δ * defectGapEigenvalue m s₁ s₂)| <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ))) ∧
        (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖(mat.waveSpeedB * Real.sqrt (δ * lam0) : ℂ) - ω m δ‖ <
            mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) ∧
          ‖(mat.waveSpeedB * Real.sqrt (δ * lam0) : ℂ) - ω m δ‖ <
            A' * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) ∧
          u m δ ≠ 0 ∧
          IsHelmholtzSolution (c m) mat.waveSpeed mat.waveSpeedB δ (ω m δ) (u m δ) ∧
          ∃ M > 0, (∃ x ∈ (c m).resonatorSet, M ≤ ‖u m δ x‖) ∧
            ∀ x ∈ (c m).resonatorSet, ‖u m δ x‖ ≤ C_x * Real.exp (-γ_x * |x - x₀ m|) * M) := by
  obtain ⟨A, hA, B, hB, C_x, hC_x, γ_x, hγ_x, ω, u, hev⟩ :=
    subwavelength_interface_frequency_convergence_of_ell hs₁ hs₁₂ zero_lt_one mat
  refine ⟨mat.waveSpeedB * A, mul_pos mat.waveSpeedB_pos hA, A, hA, B, hB, C_x, hC_x, γ_x, hγ_x,
    ω, u, ?_⟩
  have hev_lt1 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ < 1 :=
    ((continuous_id.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto).eventually
      (Iio_mem_nhds zero_lt_one)
  filter_upwards [hev] with m ⟨huniq, hsub, hfreq, hunif, hsmall⟩
  simp only [div_one, defectGapLimit_apply] at hfreq hunif hsmall
  refine ⟨huniq, hsub, hfreq, hunif, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hev_lt1, hsmall] with
    δ hδ_pos hδ_lt1 ⟨hω_bd, hu_nz, hsol, hdecay⟩
  have hsqrt_lt1 : Real.sqrt δ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hδ_lt1)
  have hexp_pos : 0 < Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := Real.exp_pos _
  have hA_unif : mat.waveSpeedB * Real.sqrt δ * A * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) <
      (mat.waveSpeedB * A) * Real.exp (-B * ((4 * m + 1 : ℕ) : ℝ)) := by
    have hcoeff : mat.waveSpeedB * Real.sqrt δ * A < mat.waveSpeedB * A := by
      have h1 : mat.waveSpeedB * A * Real.sqrt δ < mat.waveSpeedB * A * 1 :=
        mul_lt_mul_of_pos_left hsqrt_lt1 (mul_pos mat.waveSpeedB_pos hA)
      linarith
    exact mul_lt_mul_of_pos_right hcoeff hexp_pos
  exact ⟨hω_bd, hω_bd.trans hA_unif, hu_nz, hsol, hdecay⟩

/-! ## Defect-Chain Interface Mode Stability (Theorem 6.3 Specialization) -/

private theorem defectGapIndex_eq_of_eigenvaluesInc_eq {m : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) {i j : Fin (Fintype.card (Fin (4 * m + 1)))}
    (hij : (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i =
      (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc j) : i = j := by
  let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  have hinj_of : ∀ {C : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ} (hM : C.IsHermitian),
      C = capacitanceMatrix (defectDimerSpacings m s₁ s₂) → Function.Injective hM.eigenvalues := by
    rintro C hM rfl
    exact (simple_eigenvalues_capacitanceMatrix (N := 4 * m + 1)
      (defectDimerSpacings_pos hs₁ hs₂)).2.1
  have hinj := hinj_of hC (defectCapacitanceMatrix_def m s₁ s₂)
  change hC.eigenvaluesInc i = hC.eigenvaluesInc j at hij
  rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hC i.rev,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hC j.rev] at hij
  exact Fin.rev_inj.mp ((Fintype.equivOfCardEq _).injective (hinj hij))

/-- **Theorem 6.3 (applied directly to the defect-chain interface eigenpair)**: given any `1 ≤ m`,
`0 < s₁ < s₂`, an existing gap eigenvalue `defectGapEigenvalue m s₁ s₂ ∈ Γ`, and positive perturbed
spacings with `2 ε < min (λ_m - 2/s₂, 2/s₁ - λ_m)`, we deduce automatically:
1. `ε < (1/2) * (1/s₁ - 1/s₂)`,
2. the perturbed `i`-th sorted eigenvalue `λ̂_i` remains in `asymptoticSpectralGap s₁ s₂`,
3. `i := defectGapIndex m s₁ s₂` is strictly interior (`0 < i.1` and `i.1 + 1 < 4m + 1`) with
   `2 ε < δ₀` and `0 < δ`,
4. existence of an explicit aligned unit eigenvector `vhat` of `perturbedDefectCapacitanceMatrix`
   at `λ̂_i` satisfying `‖v - vhat‖ ≤ 2√2 ε / δ ≤ 2√2 ε / (δ₀ - 2ε)`, and
5. the same quantitative stability inequalities for every aligned unit eigenvector `vhat` of `Ĉ`
   at `λ̂_i`. -/
theorem gap_interface_mode_stability {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂)
    (hgap_ex : ∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂))
    {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j)
    (hε_dist :
      2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) <
        min (defectGapEigenvalue m s₁ s₂ - 2 / s₂) (2 / s₁ - defectGapEigenvalue m s₁ s₂)) :
    let ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
    let i := defectGapIndex m s₁ s₂
    let v := defectGapEigenvector m s₁ s₂
    let hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
    ε < (1 / 2) * (1 / s₁ - 1 / s₂) ∧
    hChat.eigenvaluesInc i ∈ asymptoticSpectralGap s₁ s₂ ∧
    ∃ (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))),
      let δ := perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁
      let δ₀ := unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁
      2 * ε < δ₀ ∧ 0 < δ ∧
      (∃ vhat : EuclideanSpace ℝ (Fin (4 * m + 1)),
        ‖vhat‖ = 1 ∧ 0 ≤ ⟪v, vhat⟫_ℝ ∧
        perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
          hChat.eigenvaluesInc i • vhat.ofLp ∧
        ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / δ ∧
        2 * Real.sqrt 2 * ε / δ ≤ 2 * Real.sqrt 2 * ε / (δ₀ - 2 * ε)) ∧
      (∀ vhat : EuclideanSpace ℝ (Fin (4 * m + 1)),
        ‖vhat‖ = 1 → 0 ≤ ⟪v, vhat⟫_ℝ →
        perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
          hChat.eigenvaluesInc i • vhat.ofLp →
        ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / δ ∧
        2 * Real.sqrt 2 * ε / δ ≤ 2 * Real.sqrt 2 * ε / (δ₀ - 2 * ε)) := by
  dsimp only
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
  set i := defectGapIndex m s₁ s₂
  set v := defectGapEigenvector m s₁ s₂
  set hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  set hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
  set lam_m := defectGapEigenvalue m s₁ s₂
  have hmem := defectGapEigenvalue_mem_of_exists hgap_ex
  have hi_eq : hC.eigenvaluesInc i = lam_m := defectGapIndex_spec hgap_ex
  obtain ⟨j, ⟨hj_eq, hj₀, hj₁, _, _, hj_gap⟩, _⟩ :=
    defectGapEigenvalue_index_interior hm hs₁ hs₁₂ hmem.1 hmem.2
  have hi_eq_j : i = j := defectGapIndex_eq_of_eigenvaluesInc_eq hs₁ hs₂ (hi_eq.trans hj_eq.symm)
  have hi₀ : 0 < i.1 := by rw [hi_eq_j]; exact hj₀
  have hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1)) := by rw [hi_eq_j]; exact hj₁
  have hgap_eq : unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ =
      unperturbedEigenvalueGap m s₁ s₂ j hj₀ hj₁ := by
    simp only [unperturbedEigenvalueGap_def, hi_eq_j]
  have hδ₀_lt : 2 * ε < unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ :=
    hε_dist.trans_le (hj_gap.trans_eq hgap_eq.symm)
  have hε_band : ε < (1 / 2) * (1 / s₁ - 1 / s₂) := by
    have hmin_le : min (lam_m - 2 / s₂) (2 / s₁ - lam_m) ≤ 1 / s₁ - 1 / s₂ := by
      have h1 := min_le_left (lam_m - 2 / s₂) (2 / s₁ - lam_m)
      have h2 := min_le_right (lam_m - 2 / s₂) (2 / s₁ - lam_m)
      linarith [show (2 / s₁ - 2 / s₂ : ℝ) = 2 * (1 / s₁ - 1 / s₂) by ring]
    linarith [hε_dist.trans_le hmin_le]
  have hlam_hat_gap : hChat.eigenvaluesInc i ∈ asymptoticSpectralGap s₁ s₂ := by
    have hweyl := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos i
    rw [hi_eq] at hweyl
    have hI := abs_le.mp hweyl
    have h1 := lt_of_lt_of_le hε_dist (min_le_left (lam_m - 2 / s₂) (2 / s₁ - lam_m))
    have h2 := lt_of_lt_of_le hε_dist (min_le_right (lam_m - 2 / s₂) (2 / s₁ - lam_m))
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hv_norm : ‖v‖ = 1 := norm_defectGapEigenvector m s₁ s₂
  have heig_v : defectCapacitanceMatrix m s₁ s₂ *ᵥ v.ofLp = hC.eigenvaluesInc i • v.ofLp := by
    rw [hi_eq]; exact defectCapacitanceMatrix_mulVec_defectGapEigenvector hgap_ex
  have hstab : ∀ vhat : EuclideanSpace ℝ (Fin (4 * m + 1)),
      ‖vhat‖ = 1 → 0 ≤ ⟪v, vhat⟫_ℝ →
      perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
        hChat.eigenvaluesInc i • vhat.ofLp →
      0 < perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ ∧
      ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ ∧
      2 * Real.sqrt 2 * ε / perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ ≤
        2 * Real.sqrt 2 * ε / (unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ - 2 * ε) :=
    fun vhat hvhat hinner heig_vhat ↦
      interface_mode_stability hm hs₁ hs₂ hpos hi₀ hi₁ hv_norm hvhat hinner heig_v heig_vhat
        hδ₀_lt
  let w : EuclideanSpace ℝ (Fin (4 * m + 1)) := hChat.eigenvectorBasis₀ i.rev
  let vhat₀ : EuclideanSpace ℝ (Fin (4 * m + 1)) := if 0 ≤ ⟪v, w⟫_ℝ then w else -w
  have hvhat₀_norm : ‖vhat₀‖ = 1 := by
    have hw_norm : ‖w‖ = 1 := hChat.eigenvectorBasis₀.orthonormal.1 i.rev
    by_cases hsign : 0 ≤ ⟪v, w⟫_ℝ
    · simp [vhat₀, hsign, hw_norm]
    · simp [vhat₀, hsign, hw_norm]
  have hvhat₀_inner : 0 ≤ ⟪v, vhat₀⟫_ℝ := by
    by_cases hsign : 0 ≤ ⟪v, w⟫_ℝ
    · simp [vhat₀, hsign]
    · simp only [vhat₀, hsign, ↓reduceIte, inner_neg_right]; linarith
  have hvhat₀_eig : perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat₀.ofLp =
      hChat.eigenvaluesInc i • vhat₀.ofLp := by
    have hw_eig : perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ w.ofLp =
        hChat.eigenvaluesInc i • w.ofLp := by
      have hm_w := hChat.mulVec_eigenvectorBasis₀ i.rev
      rwa [← Matrix.IsHermitian.eigenvaluesInc_def] at hm_w
    by_cases hsign : 0 ≤ ⟪v, w⟫_ℝ
    · simp [vhat₀, hsign, hw_eig]
    · simp only [vhat₀, hsign, ↓reduceIte, WithLp.ofLp_neg, Matrix.mulVec_neg, smul_neg]
      rw [hw_eig]
  obtain ⟨hδ_pos, hv0_bd1, hv0_bd2⟩ := hstab vhat₀ hvhat₀_norm hvhat₀_inner hvhat₀_eig
  exact ⟨hε_band, hlam_hat_gap, hi₀, hi₁, hδ₀_lt, hδ_pos,
    ⟨vhat₀, hvhat₀_norm, hvhat₀_inner, hvhat₀_eig, hv0_bd1, hv0_bd2⟩,
    fun vhat hvhat hinner heig_vhat ↦ let r := hstab vhat hvhat hinner heig_vhat; ⟨r.2.1, r.2.2⟩⟩

/-- **Asymptotic Theorem 6.3**: for `0 < s₁ < s₂` and uniform perturbation radius `0 ≤ η < s₁`
satisfying `2 η / (s₁ (s₁ - η)) + 2 η / (s₂ (s₂ - η)) < min (λ₀ - 2 / s₂, 2 / s₁ - λ₀)`, for all
sufficiently large `m`, EVERY spacing perturbation `|εTilde j| ≤ η` keeps all spacings positive,
keeps the perturbed gap eigenvalue `λ̂_i` inside `Γ`, and yields an aligned unit eigenvector `vhat`
satisfying the posterior and *a priori* Davis–Kahan bounds of `gap_interface_mode_stability`. -/
theorem gap_interface_mode_stability_eventually {s₁ s₂ η : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hη₀ : 0 ≤ η) (hη₁ : η < s₁)
    (hη_gap : 2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η)) <
      min (defectGapLimit s₁ s₂ - 2 / s₂) (2 / s₁ - defectGapLimit s₁ s₂)) :
    ∀ᶠ m : ℕ in atTop,
      ∃ (hm : 1 ≤ m),
        (∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
          lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂)) ∧
      ∀ εTilde : Fin (4 * m) → ℝ, (∀ j, |εTilde j| ≤ η) →
        (∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j) ∧
          let ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
          let i := defectGapIndex m s₁ s₂
          let v := defectGapEigenvector m s₁ s₂
          let hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
          2 * ε ≤ 2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η)) ∧
          ε < (1 / 2) * (1 / s₁ - 1 / s₂) ∧
          hChat.eigenvaluesInc i ∈ asymptoticSpectralGap s₁ s₂ ∧
          ∃ (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))),
            let δ := perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁
            let δ₀ := unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁
            2 * ε < δ₀ ∧ 0 < δ ∧
            (∃ vhat : EuclideanSpace ℝ (Fin (4 * m + 1)),
              ‖vhat‖ = 1 ∧ 0 ≤ ⟪v, vhat⟫_ℝ ∧
              perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
                hChat.eigenvaluesInc i • vhat.ofLp ∧
              ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / δ ∧
              2 * Real.sqrt 2 * ε / δ ≤ 2 * Real.sqrt 2 * ε / (δ₀ - 2 * ε)) := by
  set u := 2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η))
  have ht_min : Tendsto
      (fun m : ℕ ↦
        min (defectGapEigenvalue m s₁ s₂ - 2 / s₂) (2 / s₁ - defectGapEigenvalue m s₁ s₂))
      atTop (nhds (min (defectGapLimit s₁ s₂ - 2 / s₂) (2 / s₁ - defectGapLimit s₁ s₂))) :=
    ((tendsto_defectGapEigenvalue hs₁ hs₁₂).sub_const _).min
      (tendsto_const_nhds.sub (tendsto_defectGapEigenvalue hs₁ hs₁₂))
  have hev_u : ∀ᶠ m : ℕ in atTop,
      u < min (defectGapEigenvalue m s₁ s₂ - 2 / s₂) (2 / s₁ - defectGapEigenvalue m s₁ s₂) :=
    ht_min.eventually (lt_mem_nhds hη_gap)
  filter_upwards [eventually_ge_atTop 1, existsUnique_eigenvalue_defectCapacitanceMatrix_mem_gap
    hs₁ hs₁₂, hev_u] with m hm huniq hu_lt
  have hgap_ex : ∃ lam : ℝ, lam ∈ asymptoticSpectralGap s₁ s₂ ∧
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := ⟨huniq.choose, huniq.choose_spec.1⟩
  refine ⟨hm, hgap_ex, fun εTilde hε ↦ ?_⟩
  have hpos : ∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j := fun j ↦ by
    have hs_ge : s₁ ≤ defectDimerSpacings m s₁ s₂ j := by
      rw [defectDimerSpacings_apply]; split_ifs <;> linarith
    rw [perturbedDefectSpacings_apply]; linarith [(abs_le.mp (hε j)).1]
  have hε_le : 2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) ≤ u :=
    two_mul_adjacentPerturbationBound_le_of_abs_le hm hs₁ hs₁₂.le hη₀ hη₁ hε
  obtain ⟨hband, hlam_hat, hi₀, hi₁, hδ₀, hδ_pos, hex_vhat, _⟩ :=
    gap_interface_mode_stability hm hs₁ hs₁₂ hgap_ex hpos (hε_le.trans_lt hu_lt)
  exact ⟨hpos, hε_le, hband, hlam_hat, hi₀, hi₁, hδ₀, hδ_pos, hex_vhat⟩

/-- Concrete quantitative stability witness for `s₁ = 1, s₂ = 2` (matching `main.tex:1115`):
`min (λ₀ - 2/s₂, 2/s₁ - λ₀) = (5 - √17) / 4 > 1 / 5` (`δ₀ ≈ 0.219 > 0.2`), so any uniform
spacing perturbation `|εTilde j| ≤ 1 / 40` has `2 ε ≤ 197 / 3081 < 1 / 5 < (5 - √17) / 4` and
triggers `gap_interface_mode_stability_eventually`. -/
theorem gap_interface_mode_stability_s1_1_s2_2_witness :
    let gapLim : ℝ := min (defectGapLimit 1 2 - 2 / 2) (2 / 1 - defectGapLimit 1 2)
    let η : ℝ := 1 / 40
    gapLim = (5 - Real.sqrt 17) / 4 ∧ (1 / 5 : ℝ) < gapLim ∧
      2 * η / (1 * (1 - η)) + 2 * η / (2 * (2 - η)) < gapLim ∧
      ∀ᶠ m : ℕ in atTop,
        ∃ (hm : 1 ≤ m),
          (∃ lam : ℝ, lam ∈ asymptoticSpectralGap 1 2 ∧
            lam ∈ spectrum ℝ (defectCapacitanceMatrix m 1 2)) ∧
        ∀ εTilde : Fin (4 * m) → ℝ, (∀ j, |εTilde j| ≤ η) →
          (∀ j, 0 < perturbedDefectSpacings m 1 2 εTilde j) ∧
            let ε := adjacentPerturbationBound hm (spacingReciprocalError m 1 2 εTilde)
            let i := defectGapIndex m 1 2
            let v := defectGapEigenvector m 1 2
            let hChat := isHermitian_perturbedDefectCapacitanceMatrix m 1 2 εTilde
            ε < (1 / 10 : ℝ) ∧
            hChat.eigenvaluesInc i ∈ asymptoticSpectralGap 1 2 ∧
            ∃ (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))),
              let δ := perturbedEigenvalueGap m 1 2 εTilde i hi₀ hi₁
              let δ₀ := unperturbedEigenvalueGap m 1 2 i hi₀ hi₁
              2 * ε < δ₀ ∧ 0 < δ ∧
              (∃ vhat : EuclideanSpace ℝ (Fin (4 * m + 1)),
                ‖vhat‖ = 1 ∧ 0 ≤ ⟪v, vhat⟫_ℝ ∧
                perturbedDefectCapacitanceMatrix m 1 2 εTilde *ᵥ vhat.ofLp =
                  hChat.eigenvaluesInc i • vhat.ofLp ∧
                ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / δ ∧
                2 * Real.sqrt 2 * ε / δ ≤ 2 * Real.sqrt 2 * ε / (δ₀ - 2 * ε)) := by
  have h17_pos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have h17_gt4 : 4 < Real.sqrt 17 := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_; norm_num
  have h17_lt : Real.sqrt 17 < 21 / 5 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_; norm_num
  have hlam : defectGapLimit 1 2 = (9 - Real.sqrt 17) / 4 := by
    have hrad : Real.sqrt (9 / (1 : ℝ) ^ 2 - 14 / (1 * 2) + 9 / 2 ^ 2) = Real.sqrt 17 / 2 := by
      rw [show (9 / (1 : ℝ) ^ 2 - 14 / (1 * 2) + 9 / 2 ^ 2 : ℝ) = 17 / 4 by norm_num,
        Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [defectGapLimit_apply, hrad]; ring
  have hmin : min (defectGapLimit 1 2 - 2 / 2) (2 / 1 - defectGapLimit 1 2) =
      (5 - Real.sqrt 17) / 4 := by
    rw [hlam, min_eq_left (by norm_num; linarith)]; ring
  have hfifth : (1 / 5 : ℝ) < (5 - Real.sqrt 17) / 4 := by linarith
  have hη_bd : 2 * (1 / 40 : ℝ) / (1 * (1 - 1 / 40)) + 2 * (1 / 40) / (2 * (2 - 1 / 40)) =
      197 / 3081 := by norm_num
  have hη_lt5 : (197 / 3081 : ℝ) < 1 / 5 := by norm_num
  have hη_gap : 2 * (1 / 40 : ℝ) / (1 * (1 - 1 / 40)) + 2 * (1 / 40) / (2 * (2 - 1 / 40)) <
      min (defectGapLimit 1 2 - 2 / 2) (2 / 1 - defectGapLimit 1 2) := by
    rw [hmin, hη_bd]; linarith
  refine ⟨hmin, hmin ▸ hfifth, hη_gap, ?_⟩
  filter_upwards [gap_interface_mode_stability_eventually (s₁ := 1) (s₂ := 2) (η := 1 / 40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη_gap] with m hm_all
  obtain ⟨hm, hgap_ex, hfor⟩ := hm_all
  refine ⟨hm, hgap_ex, fun εTilde hε ↦ ?_⟩
  obtain ⟨hpos, hε_le, _, hlam_hat, hi₀, hi₁, hδ₀, hδ_pos, hex_vhat⟩ := hfor εTilde hε
  have hε_lt_tenth :
      adjacentPerturbationBound hm (spacingReciprocalError m 1 2 εTilde) < 1 / 10 := by
    linarith [hε_le, hη_bd, hη_lt5]
  exact ⟨hpos, hε_lt_tenth, hlam_hat, hi₀, hi₁, hδ₀, hδ_pos, hex_vhat⟩

/-! ## Appendix B Self-Spacing (`s₁ = s₂`) Band-Gap Closure, Degeneracy, and Erratum -/

/-- When `s₁ = s₂`, the Bloch off-diagonal entry vanishes at `θ = π`. -/
@[simp]
theorem blochOffDiag_self_pi (s : ℝ) : blochOffDiag s s Real.pi = 0 := by
  rw [blochOffDiag_pi]; ring

/-- When `s₁ = s₂`, `blochDimerMatrix s s π` is a scalar multiple of the `2 × 2` identity. -/
theorem blochDimerMatrix_self_pi (s : ℝ) :
    blochDimerMatrix s s Real.pi = ((2 / s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [blochDimerMatrix_pi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [alphaParam_apply] <;> ring

/-- When `0 < s₁ = s₂ = s`, the asymptotic spectral bulk closes to the single connected interval
`[0, 4 / s]`. -/
theorem asymptoticSpectralBulk_self_eq {s : ℝ} (hs : 0 < s) :
    asymptoticSpectralBulk s s = Set.Icc 0 (4 / s) := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hsqrt_range :
      {t : ℝ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        t = Real.sqrt (beta1 s ^ 2 + 2 * beta1 s * beta2 s * Real.cos θ + beta2 s ^ 2)} =
      Set.Icc 0 (2 / s) := by
    ext t
    change (∃ θ ∈ Set.Icc (-Real.pi) Real.pi, _) ↔ t ∈ Set.Icc 0 (2 / s)
    constructor
    · rintro ⟨θ, -, rfl⟩
      refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
      simp only [beta1_apply, beta2_apply]
      have hprod : 0 ≤ 2 * s⁻¹ * s⁻¹ := by positivity
      have hle : s⁻¹ ^ 2 + 2 * (-s⁻¹) * (-s⁻¹) * Real.cos θ + s⁻¹ ^ 2 ≤ 4 * s⁻¹ ^ 2 := by
        nlinarith [(Real.cos_mem_Icc θ).2]
      calc (-s⁻¹) ^ 2 + 2 * (-s⁻¹) * (-s⁻¹) * Real.cos θ + (-s⁻¹) ^ 2
          = s⁻¹ ^ 2 + 2 * (-s⁻¹) * (-s⁻¹) * Real.cos θ + s⁻¹ ^ 2 := by ring
        _ ≤ 4 * s⁻¹ ^ 2 := hle
        _ = (2 / s) ^ 2 := by field_simp; ring
    · rintro ⟨ht0, ht_hi⟩
      let c : ℝ := t ^ 2 / (2 * s⁻¹ ^ 2) - 1
      have hc_lo : -1 ≤ c := by
        have : 0 ≤ t ^ 2 / (2 * s⁻¹ ^ 2) := by positivity
        linarith
      have hc_hi : c ≤ 1 := by
        have hsq : t ^ 2 ≤ (2 / s) ^ 2 := sq_le_sq₀ ht0 (by positivity) |>.mpr ht_hi
        have hsq' : t ^ 2 ≤ 4 * s⁻¹ ^ 2 := by
          calc t ^ 2 ≤ (2 / s) ^ 2 := hsq
            _ = 4 * s⁻¹ ^ 2 := by field_simp; ring
        have hdiv : t ^ 2 / (2 * s⁻¹ ^ 2) ≤ 2 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
      refine ⟨Real.arccos c, ⟨by linarith [Real.pi_pos, Real.arccos_nonneg c], Real.arccos_le_pi c⟩,
        ?_⟩
      rw [Real.cos_arccos hc_lo hc_hi]
      have hrad : beta1 s ^ 2 + 2 * beta1 s * beta2 s * c + beta2 s ^ 2 = t ^ 2 := by
        simp only [beta1_apply, beta2_apply, c]
        field_simp [hs_ne]; ring
      rw [hrad, Real.sqrt_sq ht0]
  ext lam
  simp only [mem_asymptoticSpectralBulk_iff, mem_spectrum_blochDimerMatrix_iff, Set.mem_Icc]
  have h42 : 4 / s = 2 / s + 2 / s := by ring
  constructor
  · rintro ⟨θ, hθ, h⟩
    have ht : Real.sqrt (beta1 s ^ 2 + 2 * beta1 s * beta2 s * Real.cos θ + beta2 s ^ 2) ∈
        Set.Icc 0 (2 / s) := by rw [← hsqrt_range]; exact ⟨θ, hθ, rfl⟩
    have hα : alphaParam s s = 2 / s := by rw [alphaParam_apply]; ring
    rcases h with rfl | rfl <;> rw [hα] <;>
      exact ⟨by linarith [ht.1, ht.2, h42], by linarith [ht.1, ht.2, h42]⟩
  · rintro ⟨h0, h4⟩
    have hα : alphaParam s s = 2 / s := by rw [alphaParam_apply]; ring
    rcases le_or_gt lam (2 / s) with hle | hgt
    · have ht : 2 / s - lam ∈ Set.Icc 0 (2 / s) := ⟨by linarith, by linarith⟩
      rw [← hsqrt_range] at ht
      obtain ⟨θ, hθ, h⟩ := ht
      exact ⟨θ, hθ, Or.inr (by linarith [hα])⟩
    · have ht : lam - 2 / s ∈ Set.Icc 0 (2 / s) := ⟨by linarith, by linarith [h42]⟩
      rw [← hsqrt_range] at ht
      obtain ⟨θ, hθ, h⟩ := ht
      exact ⟨θ, hθ, Or.inl (by linarith [hα])⟩

/-- When `0 < s₁ = s₂ = s`, the asymptotic spectral gap is empty (`Γ = ∅`). -/
theorem asymptoticSpectralGap_self_eq_empty {s : ℝ} (hs : 0 < s) :
    asymptoticSpectralGap s s = ∅ := by
  rw [asymptoticSpectralGap_def, asymptoticSpectralBulk_self_eq hs,
    (convex_Icc (0 : ℝ) (4 / s)).convexHull_eq]
  ext x; simp

private lemma one_add_exp_I_mul_ofReal (θ : ℝ) :
    (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
  have he : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [← hcos, mul_add, he2, he, add_comm]

private lemma lowerBlochMode_self_eqOn_Ioo {s : ℝ} (hs : 0 < s) :
    Set.EqOn (lowerBlochMode s s)
      (fun t : ℝ ↦ WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))])
      (Set.Ioo (-Real.pi) Real.pi) := by
  intro θ hθ
  have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1],
    by linarith [hθ.2]⟩
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
  have hmag_pos : 0 < 2 * s⁻¹ * Real.cos (θ / 2) := by positivity
  have hmag_ne : ((2 * Real.cos (θ / 2) / s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt2_pos.ne'
  have hw : blochOffDiag s s θ = -((2 * s⁻¹ * Real.cos (θ / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [blochOffDiag_apply, beta1_apply, beta2_apply, Complex.ofReal_neg, Complex.ofReal_inv,
      show -(s : ℂ)⁻¹ + -(s : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ)) =
        -(s : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * (θ : ℂ))) by ring,
      one_add_exp_I_mul_ofReal]
    push_cast; ring
  have hnorm : ‖blochOffDiag s s θ‖ = 2 * s⁻¹ * Real.cos (θ / 2) := by
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hmag_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj : starRingEnd ℂ (blochOffDiag s s θ) = -((2 * s⁻¹ * Real.cos (θ / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [hw, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  apply WithLp.ofLp_injective 2
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨by rw [lowerBlochMode_def]; rfl, ?_⟩
  rw [lowerBlochMode_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hconj, hnorm]
  rw [neg_mul, neg_neg, show -Complex.I * ((θ / 2 : ℝ) : ℂ) = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) by
    ring]
  have hdiv : ((2 * s⁻¹ * Real.cos (θ / 2) : ℝ) : ℂ) = ((2 * Real.cos (θ / 2) / s : ℝ) : ℂ) := by
    congr 1; ring
  rw [hdiv]
  field_simp [hrt2_ne, hmag_ne]

private lemma zakPhase_smooth_self_integral (σ : ℝ) :
    let u : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
      (σ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))]
    ∀ θ : ℝ, Complex.I * ⟪u θ, deriv u θ⟫_ℂ = (σ ^ 2 / 4 : ℂ) := by
  intro u θ
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let c₀ : ℂ := (σ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let g : ℝ → ℂ := fun t ↦ c₀ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))
  have hu_eq : u = fun t ↦ e₀ + g t • e₁ := by
    ext t i; fin_cases i <;> simp [u, e₀, e₁, g, c₀]
  have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * ((t / 2 : ℝ) : ℂ)) (-Complex.I / 2) θ := by
    have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) θ := (hasDerivAt_id θ).ofReal_comp
    have hd : HasDerivAt (fun t : ℝ ↦ ((t / 2 : ℝ) : ℂ)) ((1 / 2 : ℂ)) θ := by
      simpa [Complex.ofReal_div] using ht.div_const (2 : ℂ)
    convert hd.const_mul (-Complex.I) using 1; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I / 2)) θ := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))).scomp θ hlin
  have hg : HasDerivAt g (c₀ * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      (-Complex.I / 2))) θ := hexp.const_mul c₀
  have hu_deriv : HasDerivAt u ((c₀ * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      (-Complex.I / 2))) • e₁) θ := by
    rw [hu_eq]; exact (hg.smul_const e₁).const_add e₀
  have hinner : ⟪u θ, deriv u θ⟫_ℂ =
      starRingEnd ℂ (g θ) * (c₀ * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (-Complex.I / 2))) := by
    rw [hu_deriv.deriv, congrFun hu_eq θ]
    simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hinner]
  have hconj_c0 : starRingEnd ℂ c₀ = c₀ := by
    simp only [c₀, map_mul, map_inv₀, Complex.conj_ofReal]
  have hconj_exp : starRingEnd ℂ (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp_mul : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ((θ / 2 : ℝ) : ℂ) +
      -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  have hrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  dsimp only [g]
  rw [map_mul, hconj_c0, hconj_exp]
  calc Complex.I * ((c₀ * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) *
        (c₀ * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * (-Complex.I / 2))))
      = c₀ ^ 2 * (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) * (-Complex.I ^ 2 / 2) := by ring
    _ = ((σ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 1 * (-Complex.I ^ 2 / 2) := by
          rw [hexp_mul]
    _ = ((σ : ℂ) ^ 2 / 4 : ℂ) := by
          rw [mul_pow, inv_pow, hrt2_sq, Complex.I_sq]; ring

/-- When `s₁ = s₂ = s > 0`, the Zak phase of `lowerBlochMode s s` equals `π / 2` (NOT `π`). -/
theorem zakPhase_lowerBlochMode_self {s : ℝ} (hs : 0 < s) :
    zakPhase (lowerBlochMode s s) = ((Real.pi / 2 : ℝ) : ℂ) := by
  let u : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))]
  have hu_deriv_eq : Set.EqOn
      (fun θ ↦ ⟪lowerBlochMode s s θ, deriv (lowerBlochMode s s) θ⟫_ℂ)
      (fun θ ↦ ⟪u θ, deriv u θ⟫_ℂ) (Set.Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
    have hev : lowerBlochMode s s =ᶠ[nhds θ] u :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) (lowerBlochMode_self_eqOn_Ioo hs)
    dsimp only
    rw [hev.eq_of_nhds, hev.deriv_eq]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [zakPhase_def, intervalIntegral.integral_of_le hpi_le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hu_deriv_eq,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_const_mul]
  have hconst : (fun θ : ℝ ↦ Complex.I * ⟪u θ, deriv u θ⟫_ℂ) = fun _ ↦ (1 / 4 : ℂ) := by
    ext θ
    have h := zakPhase_smooth_self_integral 1 θ
    simpa [u] using h
  rw [hconst, intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul]
  push_cast; ring

/-- When `s₁ = s₂ = s > 0`, the Zak phase of `upperBlochMode s s` also equals `π / 2` (NOT `π`). -/
theorem zakPhase_upperBlochMode_self {s : ℝ} (hs : 0 < s) :
    zakPhase (upperBlochMode s s) = ((Real.pi / 2 : ℝ) : ℂ) := by
  have hu_eq : Set.EqOn (upperBlochMode s s)
      (fun t : ℝ ↦ WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
        (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))])
      (Set.Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
    have hl := congrArg WithLp.ofLp (lowerBlochMode_self_eqOn_Ioo hs hθ)
    have h1 := congrFun hl 1
    rw [lowerBlochMode_def] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    apply WithLp.ofLp_injective 2
    rw [funext_iff, Fin.forall_fin_two, upperBlochMode_def]
    refine ⟨rfl, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination -h1
  let u : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
    (-1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))]
  have hu_deriv_eq : Set.EqOn
      (fun θ ↦ ⟪upperBlochMode s s θ, deriv (upperBlochMode s s) θ⟫_ℂ)
      (fun θ ↦ ⟪u θ, deriv u θ⟫_ℂ) (Set.Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
    have hev : upperBlochMode s s =ᶠ[nhds θ] u :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) hu_eq
    dsimp only
    rw [hev.eq_of_nhds, hev.deriv_eq]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [zakPhase_def, intervalIntegral.integral_of_le hpi_le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hu_deriv_eq,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi_le,
    ← intervalIntegral.integral_const_mul]
  have hconst : (fun θ : ℝ ↦ Complex.I * ⟪u θ, deriv u θ⟫_ℂ) = fun _ ↦ (1 / 4 : ℂ) := by
    ext θ
    have h := zakPhase_smooth_self_integral (-1) θ
    simpa [u] using h
  rw [hconst, intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul]
  push_cast; ring

/-- Counterexample refuting the Appendix B (`\label{appC}`, `main.tex:1221–1234`) claim that
`φ_j^{zak} = π` and `J₁ = -1` for all `s₁ ≥ s₂`: when `s₁ = s₂ = s > 0`,
1. `s ≥ s` holds, yet the band gap closes (`asymptoticSpectralGap s s = ∅`),
2. `blochDimerMatrix s s π = (2 / s) • 1` is degenerate at the shared band edge `2 / s`,
   admitting both a mirror-symmetric (`bulkTopologicalIndex = 1`) and a mirror-antisymmetric
   (`bulkTopologicalIndex = -1`) unit-cell eigenvector,
3. `lowerBlochMode s s π` fails to have unit norm (`‖lowerBlochMode s s π‖ = 1 / √2 ≠ 1`) and
   has `bulkTopologicalIndex = 0 ≠ -1`, and
4. `zakPhase (lowerBlochMode s s) = π / 2 ≠ π` (and `zakPhase (upperBlochMode s s) = π / 2 ≠ π`),
   while `e^{i π / 2} = i ≠ -1`. -/
theorem appendixB_self_spacing_erratum_counterexample {s : ℝ} (hs : 0 < s) :
    s ≤ s ∧
    asymptoticSpectralGap s s = ∅ ∧
    blochDimerMatrix s s Real.pi = ((2 / s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∃ uPlus uMinus : Fin 2 → ℂ,
      uPlus ≠ 0 ∧ uMinus ≠ 0 ∧
      blochDimerMatrix s s Real.pi *ᵥ uPlus = ((lowerBlochBand s s Real.pi : ℝ) : ℂ) • uPlus ∧
      blochDimerMatrix s s Real.pi *ᵥ uMinus = ((lowerBlochBand s s Real.pi : ℝ) : ℂ) • uMinus ∧
      bulkTopologicalIndex uPlus = 1 ∧
      bulkTopologicalIndex uMinus = -1) ∧
    ‖lowerBlochMode s s Real.pi‖ = 1 / Real.sqrt 2 ∧
    ‖lowerBlochMode s s Real.pi‖ ≠ 1 ∧
    bulkTopologicalIndex (lowerBlochMode s s Real.pi).ofLp = 0 ∧
    zakPhase (lowerBlochMode s s) = ((Real.pi / 2 : ℝ) : ℂ) ∧
    zakPhase (lowerBlochMode s s) ≠ (Real.pi : ℂ) ∧
    zakPhase (upperBlochMode s s) = ((Real.pi / 2 : ℝ) : ℂ) ∧
    zakPhase (upperBlochMode s s) ≠ (Real.pi : ℂ) := by
  have hband : lowerBlochBand s s Real.pi = 2 / s := by
    rw [(lowerBlochBand_le_at_pi hs hs Real.pi).2, min_self]
  let uPlus : Fin 2 → ℂ := ![1, 1]
  let uMinus : Fin 2 → ℂ := ![1, -1]
  have hnorm_pi : ‖lowerBlochMode s s Real.pi‖ = 1 / Real.sqrt 2 := by
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, lowerBlochMode_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, blochOffDiag_self_pi, map_zero, neg_zero,
      norm_zero, zero_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrt2_pos.le, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_div, inv_pow]
  have hnorm_ne1 : ‖lowerBlochMode s s Real.pi‖ ≠ 1 := by
    rw [hnorm_pi]; intro h
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hidx_pi : bulkTopologicalIndex (lowerBlochMode s s Real.pi).ofLp = 0 := by
    have hmir : blochCellMirror *ᵥ (lowerBlochMode s s Real.pi).ofLp =
        ![(0 : ℂ), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
      rw [funext_iff, Fin.forall_fin_two, lowerBlochMode_def]
      simp [blochCellMirror_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    have hne1 : blochCellMirror *ᵥ (lowerBlochMode s s Real.pi).ofLp ≠
        (lowerBlochMode s s Real.pi).ofLp := fun heq ↦ by
      have h0 := congrFun (hmir.symm.trans heq) 0
      rw [lowerBlochMode_def] at h0
      simp only [Matrix.cons_val_zero] at h0
      exact hrt2_ne h0.symm
    have hne2 : blochCellMirror *ᵥ (lowerBlochMode s s Real.pi).ofLp ≠
        -(lowerBlochMode s s Real.pi).ofLp := fun heq ↦ by
      have h0 := congrFun (hmir.symm.trans heq) 0
      rw [Pi.neg_apply, lowerBlochMode_def] at h0
      simp only [Matrix.cons_val_zero] at h0
      exact hrt2_ne (neg_eq_zero.mp h0.symm)
    rw [bulkTopologicalIndex_def, ite_eq_right hne1, ite_eq_right hne2]
  have hpi_half_ne : ((Real.pi / 2 : ℝ) : ℂ) ≠ (Real.pi : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    linarith [Real.pi_pos]
  refine ⟨le_rfl, asymptoticSpectralGap_self_eq_empty hs, blochDimerMatrix_self_pi s,
    ⟨uPlus, uMinus, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnorm_pi, hnorm_ne1, hidx_pi,
    zakPhase_lowerBlochMode_self hs, ?_, zakPhase_upperBlochMode_self hs, ?_⟩
  · intro h; have := congrFun h 0; norm_num [uPlus] at this
  · intro h; have := congrFun h 0; norm_num [uMinus] at this
  · rw [blochDimerMatrix_self_pi, Matrix.smul_mulVec, Matrix.one_mulVec, hband]
  · rw [blochDimerMatrix_self_pi, Matrix.smul_mulVec, Matrix.one_mulVec, hband]
  · have hmir : blochCellMirror *ᵥ uPlus = uPlus := by
      rw [funext_iff, Fin.forall_fin_two]
      simp [blochCellMirror_def, uPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [bulkTopologicalIndex_def, ite_eq_left hmir]
  · have hmir : blochCellMirror *ᵥ uMinus = -uMinus := by
      rw [funext_iff, Fin.forall_fin_two]
      simp [blochCellMirror_def, uMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hne : blochCellMirror *ᵥ uMinus ≠ uMinus := fun h ↦ by
      have h0 := congrFun (hmir.symm.trans h) 0
      simp [uMinus] at h0; norm_num at h0
    rw [bulkTopologicalIndex_def, ite_eq_right hne, ite_eq_left hmir]
  · rw [zakPhase_lowerBlochMode_self hs]; exact hpi_half_ne
  · rw [zakPhase_upperBlochMode_self hs]; exact hpi_half_ne

end Papers.arxiv_2312_09667
