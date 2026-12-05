module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09555.Defs
public import Papers.arxiv_2312_09555.ElasticModuli
public import Papers.arxiv_2312_09555.LatticeLinearResponse
public import Papers.arxiv_2312_09555.TwoDimAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Case-1 Discrepancy Witnesses for Linear Response and Elastic Conventions (`arXiv:2312.09555v1`)

Explicit standard-Lean-axioms counterexample witnesses for the sign and normalization conventions
reconciled in Sections 2, 4, 5, 7.1, and Appendix A.1 of
`stress_correlation.tex` (`arXiv:2312.09555v1`):

- `errata_harmonic_force_eq138_vs_eq210`: Factor-of-2 difference between `-∇V` of Eq. (138)
  (`K / (2 a₀)`) and Eq. (210) (`K / a₀`, corresponding to stiffness `2 K`).
- `errata_shearModulus_eq267_sign`: Opposite sign of `d⟨Σ_{xy}⟩/dγ|_0` in Eq. (267) under the
  affine shear `(x, y) ↦ (x + γ y, y)`.
- `errata_dispGreen_eq381_824_sign`: Opposite sign of `-A(k)⁻¹ D(k)` and `-A(k)⁻¹ f̃_a(k)` in
  Eqs. (381) and (824) relative to Fourier force balance (Eqs. 339, 372, 817).
- `errata_stressGreenSize_eq853_missing_direct`: Omission of the direct contact-size term in
  Eq. (853) relating `S_{αβ}(k)` and `𝒮^ν_{αβ}(k)`.
- `errata_appA1_prefactor_and_i_sign`: Appendix A.1 lines 1022/1026 (`R₀ a₀² / K` vs
  `R₀ a₀² / (2 K)`), lines 1037–1039 (`+i` vs `-i` in 2D `D`), and line 1046 (`+i K` vs `-2 i K`
  in 3D FCC `D`).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Matrix Real

/-- Discrepancy witness between Eq. (138) and Eq. (210): differentiating the harmonic potential
`harmonicPairPotential K (2 * a₀)` gives radial force magnitude `(K / (2 a₀)) * (1 - r / (2 a₀))`,
which is half of Eq. (210)'s `(K / a₀) * (1 - r / (2 a₀))` (matched by `2 * K`). -/
theorem errata_harmonic_force_eq138_vs_eq210 {d : ℕ} {K a₀ : ℝ} (hK : K ≠ 0) (ha₀ : 0 < a₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) (hx : ‖x‖ < 2 * a₀) :
    ((-(deriv (harmonicPairPotential K (2 * a₀)) ‖x‖)) / ‖x‖) • x ≠
      ((K / a₀) * (1 - ‖x‖ / (2 * a₀)) / ‖x‖) • x := by
  have hd := (harmonicPotential_hasDerivAt (K := K) (a := 2 * a₀) (by positivity) hx).deriv
  rw [hd]
  intro h
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have h0 : -(-(K / (2 * a₀)) * (1 - ‖x‖ / (2 * a₀))) / ‖x‖ =
      (K / a₀) * (1 - ‖x‖ / (2 * a₀)) / ‖x‖ :=
    smul_left_injective ℝ hx0 h
  have hgap : 0 < 1 - ‖x‖ / (2 * a₀) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hx
  have h1 : (K / (2 * a₀)) * (1 - ‖x‖ / (2 * a₀)) = (K / a₀) * (1 - ‖x‖ / (2 * a₀)) := by
    have := congrArg (· * ‖x‖) h0
    simpa [div_mul_cancel₀ _ hnorm] using this
  have h2 : K / (2 * a₀) = K / a₀ := mul_right_cancel₀ hgap.ne' h1
  have h3 : K = 2 * K := by
    have := congrArg (· * (2 * a₀)) h2
    field_simp [ha₀.ne'] at this ⊢
    linarith
  exact hK (by linarith)

/-- Sign discrepancy witness for Eq. (267): under the affine shear `(x, y) ↦ (x + γ y, y)`,
`d⟨Σ_{xy}⟩/dγ|_0 = -G < 0` for `(3 / 2) * a₀ < R₀`, whereas Eq. (267) writes
`G = lim_{γ → 0} ⟨Σ_{xy}⟩ / γ`. -/
theorem errata_shearModulus_eq267_sign (N : ℕ) {V K a₀ R₀ φ₀ φ : ℝ}
    (ha₀ : 0 < a₀) (hR₀ : (3 / 2) * a₀ < R₀) (hK : 0 < K) (hV : V ≠ 0)
    (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hNV : (N : ℝ) / V = (2 * Real.sqrt 3 * a₀ ^ 2)⁻¹ * (φ / φ₀))
    (hR_eq : R₀ = crystallineSpacing 2 a₀ φ₀ φ) :
    deriv (triangularAffineShearStress N V K a₀ R₀) 0 = -harmonicShearModulus2D K a₀ φ₀ φ ∧
      deriv (triangularAffineShearStress N V K a₀ R₀) 0 ≠ harmonicShearModulus2D K a₀ φ₀ φ := by
  have hR_pos : 0 < R₀ := by linarith
  have hd := hasDerivAt_triangular_affine_shear_stress N (K := K) ha₀ hR_pos hV
  have hG := hd.2 hφ₀ hφ hNV hR_eq
  have hderiv : deriv (triangularAffineShearStress N V K a₀ R₀) 0 =
      -harmonicShearModulus2D K a₀ φ₀ φ := by
    rw [hd.1.deriv, ← hG, neg_neg]
  have hpos : 0 < harmonicShearModulus2D K a₀ φ₀ φ := by
    have hG1 : harmonicShearModulus2D K a₀ φ₀ φ =
        (3 * (N : ℝ) * K * R₀ / (2 * V * a₀)) * (R₀ / (2 * a₀) - 3 / 4) := by
      rw [← hG]; ring
    have hNV_pos : 0 < (N : ℝ) / V := by rw [hNV]; positivity
    have h_ratio : 0 < R₀ / (2 * a₀) - 3 / 4 := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    rw [hG1]
    have hcoeff : 3 * (N : ℝ) * K * R₀ / (2 * V * a₀) =
        ((N : ℝ) / V) * (3 * K * R₀ / (2 * a₀)) := by ring
    rw [hcoeff]
    positivity
  exact ⟨hderiv, by linarith⟩

private lemma tri_sample_params :
    let R₀ : ℝ := 3 / 2
    let k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
    k 0 * R₀ / 2 = Real.pi / 2 ∧ k 1 * Real.sqrt 3 * R₀ / 2 = 0 := by
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma tri_sample_det_eq :
    let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
    let u := k 0 * R₀ / 2; let v := k 1 * Real.sqrt 3 * R₀ / 2
    triangularM1 a₀ R₀ u v * triangularM2 a₀ R₀ u v - triangularM3 a₀ u v ^ 2 = 3 := by
  dsimp only
  obtain ⟨hu, hv⟩ := tri_sample_params
  rw [hu, hv, triangularM1_def, triangularM2_def, triangularM3_def]
  simp only [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.cos_pi_div_two,
    Real.cos_zero, Real.sin_zero]
  norm_num

/-- Counterexample witness for Eqs. (381) and (824): under the formalized Fourier force-balance
conventions (Eqs. 309, 329, 346, 374, 817), the minus-sign formulas `-A(k)⁻¹ D(k)` and
`-A(k)⁻¹ f̃_a(k)` violate Fourier force balance at `(K = 1, a₀ = 1, R₀ = 3/2, k = (2π/3, 0))`. -/
theorem errata_dispGreen_eq381_824_sign :
    let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1; let K : ℝ := 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
    let Δ := triangularNeighbors R₀
    let C := fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
    let Ca := fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
    let f : Fin 2 → ℂ := ![1, 0]
    dynMatrix Δ C k *ᵥ (-dispGreenSize Δ C Ca k) ≠ sizeSourceVec Δ Ca k ∧
      dynMatrix Δ C k *ᵥ (-(dispGreenForce Δ C k *ᵥ f)) ≠ f := by
  dsimp only
  set R₀ : ℝ := 3 / 2
  set a₀ : ℝ := 1
  set K : ℝ := 1
  set k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
  set Δ := triangularNeighbors R₀
  set C := fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
  set Ca := fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
  set f : Fin 2 → ℂ := ![1, 0]
  have hdet : triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
      triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) -
      triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ^ 2 ≠ 0 := by
    rw [tri_sample_det_eq]; norm_num
  have hdisp := dispGreenForce_triangular_eq (K := K) (a₀ := a₀) (R₀ := R₀)
    one_ne_zero one_ne_zero (by norm_num) k hdet
  have hdyn := dynMatrix_triangular_eq (K := K) (a₀ := a₀) (R₀ := R₀) (by norm_num) k
  have hprod : dynMatrix Δ C k * dispGreenForce Δ C k = 1 := by
    rw [hdisp, hdyn, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    obtain ⟨hu, hv⟩ := tri_sample_params
    rw [hu, hv, triangularM1_def, triangularM2_def, triangularM3_def]
    simp only [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.cos_pi_div_two,
      Real.cos_zero, Real.sin_zero]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hmul : dynMatrix Δ C k *ᵥ dispGreenForce Δ C k *ᵥ f = f := by
    rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
  have hD : sizeSourceVec Δ Ca k 0 = -Complex.I * (1 / 2) := by
    rw [sizeSourceVec_triangular_eq (by norm_num)]
    obtain ⟨hu, hv⟩ := tri_sample_params
    rw [hu, hv]
    simp [a₀, K, R₀]
    ring
  have hmul_D : dynMatrix Δ C k *ᵥ dispGreenSize Δ C Ca k = sizeSourceVec Δ Ca k := by
    rw [dispGreenSize_def, Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [Matrix.mulVec_neg, Pi.neg_apply, hmul_D, hD] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  · intro h
    have h0 := congrFun h 0
    rw [Matrix.mulVec_neg, Pi.neg_apply, hmul] at h0
    simp only [f, Matrix.cons_val_zero] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre

/-- Counterexample witness for Eq. (853): Eq. (853) omits the direct contact-size sum
`∑ j, (1 + F_j(k)) C_j^{βa} Δ_j^α` (`= 3/8 ≠ 0` here) in `S_{00}(k)` at
`(K = 1, a₀ = 1, R₀ = 3/2, k = (2π/3, 0))`. -/
theorem errata_stressGreenSize_eq853_missing_direct :
    let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1; let K : ℝ := 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
    let Δ := triangularNeighbors R₀
    let f0 := triangularRefForce K a₀ R₀
    let C := fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
    let Ca := fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
    stressGreenSize Δ f0 C Ca k 0 0 ≠
      ∑ ν : Fin 2, stressGreenForce Δ f0 C k ν 0 0 * sizeSourceVec Δ Ca k ν := by
  dsimp only
  set R₀ : ℝ := 3 / 2
  set a₀ : ℝ := 1
  set K : ℝ := 1
  set k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
  set Δ := triangularNeighbors R₀
  set f0 := triangularRefForce K a₀ R₀
  set C := fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
  set Ca := fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • Δ j)
  rw [stressGreenSize_eq_sum_stressGreenForce]
  intro h
  have hsum0 :
      ∑ j : Fin 6, (1 + latticeShiftPhase k (Δ j)) * (Ca j 0 : ℂ) * (Δ j 0 : ℂ) = 0 := by
    have h' := eq_sub_of_add_eq h
    simpa [sub_self] using h'
  have hval :
      (∑ j : Fin 6, (1 + latticeShiftPhase k (Δ j)) * (Ca j 0 : ℂ) * (Δ j 0 : ℂ)) =
        (3 / 8 : ℂ) := by
    have hin :
        inner ℝ k (Δ 0) = Real.pi ∧ inner ℝ k (Δ 1) = Real.pi / 2 ∧
        inner ℝ k (Δ 2) = -(Real.pi / 2) ∧ inner ℝ k (Δ 3) = -Real.pi ∧
        inner ℝ k (Δ 4) = -(Real.pi / 2) ∧ inner ℝ k (Δ 5) = Real.pi / 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [k, Δ, R₀, triangularNeighbors_zero, triangularNeighbors_one,
            triangularNeighbors_two, triangularNeighbors_three, triangularNeighbors_four,
            triangularNeighbors_five, Matrix.cons_val_zero, Matrix.cons_val_one,
            RCLike.inner_apply, conj_trivial]
          ring
    simp only [Fin.sum_univ_six, latticeShiftPhase_def, hin.1, hin.2.1, hin.2.2.1,
      hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2, Complex.ofReal_neg, mul_neg,
      Complex.exp_neg]
    have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [neg_mul, Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]; norm_num
    have hhalf : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
      rw [neg_mul, Complex.exp_neg, mul_comm Complex.I,
        show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
    have hCa0 (j : Fin 6) : Ca j 0 = (1 / 4 : ℝ) * ((R₀⁻¹ : ℝ) * Δ j 0) := by
      simp only [Ca, bondSizeSensitivity_apply, PiLp.smul_apply, smul_eq_mul, K, a₀, R₀]
      ring
    simp only [hCa0, Δ, triangularNeighbors_zero, triangularNeighbors_one,
      triangularNeighbors_two, triangularNeighbors_three, triangularNeighbors_four,
      triangularNeighbors_five, Matrix.cons_val_zero, R₀]
    push_cast
    rw [hpi, hhalf, inv_neg, inv_I]
    norm_num
    ring
  rw [hval] at hsum0
  have hre := congrArg Complex.re hsum0
  norm_num at hre

private lemma fcc_sample_vals :
    let R₀ : ℝ := 3 / 2
    let k : EuclideanSpace ℝ (Fin 3) :=
      !₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0]
    let kx := k 0 * R₀ / Real.sqrt 2
    let ky := k 1 * R₀ / Real.sqrt 2
    let kz := k 2 * R₀ / Real.sqrt 2
    kx = Real.pi / 2 ∧ ky = Real.pi / 2 ∧ kz = 0 := by
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, by ring⟩ <;> field_simp [hs2]

/-- Counterexample witnesses for Appendix A.1 factor-of-2 and `-i` vs `+i` conventions:
(1) 3D FCC `dispGreenForce` uses `R₀ a₀² / (2 K)` rather than line 1022/1026's `R₀ a₀² / K`;
(2) 2D triangular `sizeSourceVec` carries `-i` rather than lines 1037–1039's `+i`;
(3) 3D FCC `sizeSourceVec` carries `-2 i K / (√2 a₀³)` rather than line 1046's `+i K / (√2 a₀³)`. -/
theorem errata_appA1_prefactor_and_i_sign :
    (let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1; let K : ℝ := 1
      let k : EuclideanSpace ℝ (Fin 3) :=
        !₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0]
      let kx := k 0 * R₀ / Real.sqrt 2
      let ky := k 1 * R₀ / Real.sqrt 2
      let kz := k 2 * R₀ / Real.sqrt 2
      let px := fccP a₀ R₀ kx ky kz; let py := fccP a₀ R₀ ky kz kx
      let pz := fccP a₀ R₀ kz kx ky
      let qx := fccQ a₀ ky kz; let qy := fccQ a₀ kz kx; let qz := fccQ a₀ kx ky
      let h := fccDet px py pz qx qy qz
      dispGreenForce (fccNeighbors R₀)
          (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k 0 0 ≠
        (((R₀ * a₀ ^ 2 / K) * (py * pz - qx ^ 2) / h : ℝ) : ℂ)) ∧
    (let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1; let K : ℝ := 1
      let k : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi / 3, 0]
      sizeSourceVec (triangularNeighbors R₀)
          (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k 0 ≠
        Complex.I * ((K * (R₀ - a₀) / a₀ ^ 3 *
          ((2 * Real.cos (k 0 * R₀ / 2) + Real.cos (k 1 * Real.sqrt 3 * R₀ / 2)) *
            Real.sin (k 0 * R₀ / 2)) : ℝ) : ℂ)) ∧
    (let R₀ : ℝ := 3 / 2; let a₀ : ℝ := 1; let K : ℝ := 1
      let k : EuclideanSpace ℝ (Fin 3) :=
        !₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0]
      sizeSourceVec (fccNeighbors R₀)
          (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k 0 ≠
        Complex.I * ((K * (R₀ - a₀) / (Real.sqrt 2 * a₀ ^ 3) *
          ((Real.cos (k 1 * R₀ / Real.sqrt 2) + Real.cos (k 2 * R₀ / Real.sqrt 2)) *
            Real.sin (k 0 * R₀ / Real.sqrt 2)) : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    obtain ⟨hkx, hky, hkz⟩ := fcc_sample_vals
    have hpx : fccP 1 (3 / 2) (Real.pi / 2) (Real.pi / 2) 0 = -1 / 2 := by
      simp [fccP_def, Real.cos_pi_div_two, Real.cos_zero]; norm_num
    have hpy : fccP 1 (3 / 2) (Real.pi / 2) 0 (Real.pi / 2) = -1 / 2 := by
      simp [fccP_def, Real.cos_pi_div_two, Real.cos_zero]; norm_num
    have hpz : fccP 1 (3 / 2) 0 (Real.pi / 2) (Real.pi / 2) = -1 / 2 := by
      simp [fccP_def, Real.cos_pi_div_two, Real.cos_zero]; norm_num
    have hqx : fccQ 1 (Real.pi / 2) 0 = 0 := by simp [fccQ_def]
    have hqy : fccQ 1 0 (Real.pi / 2) = 0 := by simp [fccQ_def]
    have hqz : fccQ 1 (Real.pi / 2) (Real.pi / 2) = 1 := by simp [fccQ_def]
    have hdet : fccDet (fccP 1 (3 / 2) (Real.pi / 2) (Real.pi / 2) 0)
        (fccP 1 (3 / 2) (Real.pi / 2) 0 (Real.pi / 2))
        (fccP 1 (3 / 2) 0 (Real.pi / 2) (Real.pi / 2))
        (fccQ 1 (Real.pi / 2) 0) (fccQ 1 0 (Real.pi / 2))
        (fccQ 1 (Real.pi / 2) (Real.pi / 2)) ≠ 0 := by
      rw [hpx, hpy, hpz, hqx, hqy, hqz, fccDet_def]; norm_num
    have hdet' : fccDet
        (fccP 1 (3 / 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 0 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 1 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 2 * (3 / 2) / Real.sqrt 2))
        (fccP 1 (3 / 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 1 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 2 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 0 * (3 / 2) / Real.sqrt 2))
        (fccP 1 (3 / 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 2 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 0 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 1 * (3 / 2) / Real.sqrt 2))
        (fccQ 1
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 1 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 2 * (3 / 2) / Real.sqrt 2))
        (fccQ 1
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 2 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 0 * (3 / 2) / Real.sqrt 2))
        (fccQ 1
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 0 * (3 / 2) / Real.sqrt 2)
          ((!₂[Real.pi * Real.sqrt 2 / 3, Real.pi * Real.sqrt 2 / 3, 0] :
            EuclideanSpace ℝ (Fin 3)) 1 * (3 / 2) / Real.sqrt 2)) ≠ 0 := by
      rw [hkx, hky, hkz]; exact hdet
    rw [dispGreenForce_fcc_eq one_ne_zero one_ne_zero (by norm_num) _ hdet']
    rw [hkx, hky, hkz, hpx, hpy, hpz, hqx, hqy, hqz]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      fccSymMat_adjugate, Matrix.of_apply, Matrix.cons_val_zero, fccDet_def]
    intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
  · dsimp only
    rw [sizeSourceVec_triangular_eq (by norm_num)]
    obtain ⟨hu, hv⟩ := tri_sample_params
    rw [hu, hv]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Real.cos_pi_div_two,
      Real.cos_zero, Real.sin_pi_div_two]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him
  · dsimp only
    rw [sizeSourceVec_fcc_eq (by norm_num)]
    obtain ⟨hkx, hky, hkz⟩ := fcc_sample_vals
    rw [hkx, hky, hkz]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Real.cos_pi_div_two,
      Real.cos_zero, Real.sin_pi_div_two]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2] at him
    rw [hsq2] at him
    linarith

/-- Counterexample refuting the unguarded real-square-root VCTG formulas Eq. (637) and Eq. (646)
in Quadrant II (`θ = 3π/4`), where `√(k² - k_x²) √(k² - k_y²) = |k_x k_y|` carries the opposite
sign to `k_x k_y`. -/
theorem errata_stressGreenSize_vctg_sqrt_eq637 :
    let θ := 3 * Real.pi / 4
    let kx := Real.cos θ; let ky := Real.sin θ; let k2 := kx ^ 2 + ky ^ 2
    triangularSizeLimitXY 1 1 2 θ ≠
        -(triangularC 2 1 1 / k2) * (Real.sqrt (k2 - kx ^ 2) * Real.sqrt (k2 - ky ^ 2)) ∧
      stressCorr2D 1 2 1 θ 0 0 0 1 ≠
        -(4 * 1 / k2 ^ 2) *
          (Real.sqrt (k2 - kx ^ 2) * Real.sqrt (k2 - kx ^ 2) *
            Real.sqrt (k2 - kx ^ 2) * Real.sqrt (k2 - ky ^ 2)) := by
  dsimp only
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hk2 : Real.cos (3 * Real.pi / 4) ^ 2 + Real.sin (3 * Real.pi / 4) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hinv2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hs2]; rw [hsq2]
  have hsx : Real.sqrt (1 - Real.cos (3 * Real.pi / 4) ^ 2) = Real.sqrt 2 / 2 := by
    rw [hcos, neg_sq, div_pow, hsq2]; norm_num [hinv2]
  have hsy : Real.sqrt (1 - Real.sin (3 * Real.pi / 4) ^ 2) = Real.sqrt 2 / 2 := by
    rw [hsin, div_pow, hsq2]; norm_num [hinv2]
  rw [hk2, hsx, hsy, triangularSizeLimitXY_def, triangularSizeAng_zero_one,
    show (2 : ℝ) = 2 * 1 by norm_num, triangularC_at_two_a0 one_ne_zero, stressCorr2D_xxxy]
  rw [hcos, hsin]
  have h1 : 4 * (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) = 2 := by nlinarith [hsq2']
  have h2 : 4 * ((Real.sqrt 2 / 2) ^ 3 * (Real.sqrt 2 / 2)) = 1 := by nlinarith [hsq2']
  have h3 : 4 * (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
      (Real.sqrt 2 / 2)) = 1 := by nlinarith [hsq2']
  constructor <;> intro h <;> linarith [h1, h2, h3]

end Papers.arxiv_2312_09555

end
