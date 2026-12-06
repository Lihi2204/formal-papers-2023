module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.SqueezingDecoupling
public import Papers.arxiv_2307_02059.OrderedProd
public import Papers.arxiv_2307_02059.FiniteGroupDD
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Symplectic `SL(2, ℝ)` Trotter Bounds and Combined `ℤ₄` / `ℤ₂ₘ` Decoupling

Symplectic matrix representations, quantitative Trotter/Baker–Campbell–Hausdorff remainder bounds,
and combined Gaussian (`ℤ₄`) and non-Gaussian (`ℤ₂ₘ`) finite-group dynamical decoupling for
`arXiv:2307.02059v1` (Sec. 4.2–4.3, `main.tex:535–579`, Eqs. `(74)–(80)`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Symplectic `SL(2, ℝ)` matrix & Trotter bounds** (`sec:squeezing-noise-complex`,
  `main.tex:535–543`, Eq. `(74)`): `squeezeGenMat`, `squeezeMat`, `squeezeSL2R`,
  `wignerOp_complexSqueezeChannel`, real Banach algebra remainder bounds
  (`norm_exp_mul_exp_sub_exp_add_le`, `norm_orderedProd_exp_sub_exp_sum_le`,
  `tendsto_orderedProd_exp_of_cesaro_zero_real`), Wigner convergence
  `tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero`, and trace-norm decoupling
  `tendsto_complexSqueezeChannel_altCesaro_zero`.
* **Combined `ℤ₄` & `ℤ₂ₘ` decoupling** (`sec:protocol-mix-noise`, `main.tex:548–579`,
  Eqs. `(75)–(80)`): `phaseRotZMod_two_sum_eq`, `rotConjZMod_quadNoiseGen_average_zero`,
  `rotConjZMod_polyNoiseGen_average_zero`, `groupAverageOp_phaseRotZMod_eq_zero_of_hermite`, and
  trace-norm DD convergence `tendsto_finiteGroup_phaseRotZMod_dd_id`.

## Main declarations

* `Papers.arxiv_2307_02059.squeezeGenMat`, `squeezeMat`, `squeezeSL2R`
* `Papers.arxiv_2307_02059.wignerOp_complexSqueezeChannel`
* `Papers.arxiv_2307_02059.norm_orderedProd_squeezeMat_sub_squeezeMat_sum_le`
* `Papers.arxiv_2307_02059.tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero`
* `Papers.arxiv_2307_02059.phaseRotZMod_two_sum_eq`, `rotConjZMod_quadNoiseGen_average_zero`
* `Papers.arxiv_2307_02059.rotConjZMod_polyNoiseGen_average_zero`,
  `tendsto_finiteGroup_phaseRotZMod_dd_id`

## Source correspondence

* `sec:squeezing-noise-complex` (`main.tex:535–543`, Eq. `(74)` `\label{eq:prod-U-A+S-s-trotter}`):
  `squeezeGenMat`, `squeezeMat`, `squeezeSL2R`, `wignerOp_complexSqueezeChannel`,
  `norm_orderedProd_squeezeMat_sub_squeezeMat_sum_le`,
  `tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero`,
  `tendsto_complexSqueezeChannel_altCesaro_zero`.
* `sec:protocol-mix-noise` (`main.tex:548–579`, Eqs. `(75)–(80)`): `phaseRotZMod_two_sum_eq`,
  `rotConjZMod_quadNoiseGen_average_zero`, `rotConjZMod_polyNoiseGen_average_zero`,
  `tendsto_finiteGroup_phaseRotZMod_dd_id`.

## Formalization Notes

* Sec. 4.3 (`main.tex:570`) writes `g₁† â g₁ = e^{iπ/m} â`; `phaseRotationOp_conj_annihilateOp`
  gives `e^{-iπ/m} â` (`erratum_eq464_eq573_rot_conj_sign`), leaving the cyclic group averages
  over `ℤ₂ₘ` unchanged (`rotConjZMod_polyNoiseGen_average_zero`).
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real Matrix

/-! ### Section 4: `SL(2, ℝ)` matrices & Trotter (`main.tex:535–543`, Eq. `(74)`) -/

section SymplecticTrotter

/-- Traceless symmetric `2 × 2` generator matrix `[[Re z, Im z], [Im z, -Re z]]` generating
complex squeezing in phase space (Sec. 4.2, `main.tex:535–543`). -/
def squeezeGenMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z.re, z.im], ![z.im, -z.re]]

theorem squeezeGenMat_def (z : ℂ) :
    squeezeGenMat z = Matrix.of ![![z.re, z.im], ![z.im, -z.re]] :=
  squeezeGenMat.eq_1 z

@[simp] theorem squeezeGenMat_apply (z : ℂ) (i j : Fin 2) :
    squeezeGenMat z i j = ![![z.re, z.im], ![z.im, -z.re]] i j := by
  rw [squeezeGenMat_def]; rfl
@[simp] theorem squeezeGenMat_zero : squeezeGenMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem squeezeGenMat_add (z₁ z₂ : ℂ) :
    squeezeGenMat (z₁ + z₂) = squeezeGenMat z₁ + squeezeGenMat z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring
@[simp] theorem squeezeGenMat_smul (c : ℝ) (z : ℂ) :
    squeezeGenMat ((c : ℂ) * z) = c • squeezeGenMat z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_neg]
@[simp] theorem squeezeGenMat_neg (z : ℂ) : squeezeGenMat (-z) = -squeezeGenMat z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem squeezeGenMat_trace_zero (z : ℂ) : Matrix.trace (squeezeGenMat z) = 0 := by
  simp [Matrix.trace]

theorem squeezeGenMat_transpose (z : ℂ) : (squeezeGenMat z)ᵀ = squeezeGenMat z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def planeRotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma planeRotMat_mul_neg (θ : ℝ) : planeRotMat θ * planeRotMat (-θ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  · nlinarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma isUnit_planeRotMat (θ : ℝ) : IsUnit (planeRotMat θ) :=
  ⟨⟨planeRotMat θ, planeRotMat (-θ), planeRotMat_mul_neg θ,
    by simpa [neg_neg] using planeRotMat_mul_neg (-θ)⟩, rfl⟩

private lemma planeRotMat_inv (θ : ℝ) : (planeRotMat θ)⁻¹ = planeRotMat (-θ) :=
  Matrix.inv_eq_right_inv (planeRotMat_mul_neg θ)

private lemma det_planeRotMat (θ : ℝ) : (planeRotMat θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [planeRotMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma planeRotMat_mulVec (θ x p : ℝ) :
    planeRotMat θ *ᵥ ![x, p] =
      ![x * Real.cos θ - p * Real.sin θ, x * Real.sin θ + p * Real.cos θ] := by
  ext i; fin_cases i <;> simp [planeRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma squeezeGenMat_eq_planeRotMat (z : ℂ) :
    squeezeGenMat z =
      planeRotMat (Complex.arg z / 2) * Matrix.diagonal ![‖z‖, -‖z‖] *
        planeRotMat (-Complex.arg z / 2) := by
  let φ : ℝ := Complex.arg z / 2
  have hcos : ‖z‖ * (Real.cos φ ^ 2 - Real.sin φ ^ 2) = z.re := by
    rw [← Real.cos_two_mul', show 2 * φ = Complex.arg z by ring, Complex.norm_mul_cos_arg]
  have hsin : ‖z‖ * (2 * Real.sin φ * Real.cos φ) = z.im := by
    rw [← Real.sin_two_mul, show 2 * φ = Complex.arg z by ring, Complex.norm_mul_sin_arg]
  have hL : planeRotMat φ * Matrix.diagonal ![‖z‖, -‖z‖] =
      Matrix.of ![![‖z‖ * Real.cos φ, ‖z‖ * Real.sin φ],
        ![‖z‖ * Real.sin φ, -‖z‖ * Real.cos φ]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [planeRotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [show Complex.arg z / 2 = φ from rfl, hL, show (-Complex.arg z / 2 : ℝ) = -φ by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  · linear_combination -hcos
  · linear_combination -hsin
  · linear_combination -hsin
  · linear_combination hcos

/-- Symplectic phase-space matrix `M(z) = exp(squeezeGenMat z)` representing complex squeezing
`𝒮(z)` on Wigner coordinates (Sec. 4.2, `main.tex:535–543`). -/
def squeezeMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (squeezeGenMat z)

theorem squeezeMat_def (z : ℂ) : squeezeMat z = NormedSpace.exp (squeezeGenMat z) :=
  squeezeMat.eq_1 z

@[simp] theorem squeezeMat_zero : squeezeMat 0 = 1 := by
  rw [squeezeMat_def, squeezeGenMat_zero, NormedSpace.exp_zero]

theorem squeezeMat_neg (z : ℂ) : squeezeMat (-z) = (squeezeMat z)⁻¹ := by
  rw [squeezeMat_def, squeezeMat_def, squeezeGenMat_neg, Matrix.exp_neg]

theorem squeezeMat_transpose (z : ℂ) : (squeezeMat z)ᵀ = squeezeMat z := by
  rw [squeezeMat_def, ← Matrix.exp_transpose, squeezeGenMat_transpose]

private lemma squeezeMat_eq_planeRotMat (z : ℂ) :
    squeezeMat z =
      planeRotMat (Complex.arg z / 2) * Matrix.diagonal ![Real.exp ‖z‖, Real.exp (-‖z‖)] *
        planeRotMat (-Complex.arg z / 2) := by
  rw [squeezeMat_def, squeezeGenMat_eq_planeRotMat]
  have hneg : -Complex.arg z / 2 = -(Complex.arg z / 2) := by ring
  rw [hneg, ← planeRotMat_inv, Matrix.exp_conj _ _ (isUnit_planeRotMat _), Matrix.exp_diagonal]
  have hdiag : Matrix.diagonal (NormedSpace.exp ![‖z‖, -‖z‖]) =
      Matrix.diagonal ![Real.exp ‖z‖, Real.exp (-‖z‖)] := by
    congr 1; rw [Pi.exp_def]; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hdiag]

/-- Polar decomposition of `squeezeMat z` into phase rotations and diagonal real scaling. -/
theorem squeezeMat_eq_rot_diag_rot (z : ℂ) :
    squeezeMat z =
      Matrix.of ![![Real.cos (Complex.arg z / 2), -Real.sin (Complex.arg z / 2)],
          ![Real.sin (Complex.arg z / 2), Real.cos (Complex.arg z / 2)]] *
        Matrix.diagonal ![Real.exp ‖z‖, Real.exp (-‖z‖)] *
        Matrix.of ![![Real.cos (-Complex.arg z / 2), -Real.sin (-Complex.arg z / 2)],
          ![Real.sin (-Complex.arg z / 2), Real.cos (-Complex.arg z / 2)]] :=
  squeezeMat_eq_planeRotMat z

/-- Every `squeezeMat z` has determinant `1`. -/
theorem det_squeezeMat_eq_one (z : ℂ) : (squeezeMat z).det = 1 := by
  rw [squeezeMat_eq_planeRotMat, Matrix.det_mul, Matrix.det_mul, det_planeRotMat, det_planeRotMat,
    Matrix.det_diagonal]
  simp [Fin.prod_univ_two, ← Real.exp_add]

/-- Symplectic squeezing matrix packaged in `SL(2, ℝ)` (`Matrix.SpecialLinearGroup (Fin 2) ℝ`). -/
def squeezeSL2R (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨squeezeMat z, det_squeezeMat_eq_one z⟩

theorem squeezeSL2R_def (z : ℂ) : squeezeSL2R z = ⟨squeezeMat z, det_squeezeMat_eq_one z⟩ :=
  squeezeSL2R.eq_1 z

@[simp]
theorem coe_squeezeSL2R (z : ℂ) :
    ((squeezeSL2R z : Matrix (Fin 2) (Fin 2) ℝ)) = squeezeMat z := by
  rw [squeezeSL2R_def]

private lemma wignerOp_rotChannel_eq (θ : ℝ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (rotChannel θ ρ) x p =
      wignerOp ρ ((planeRotMat θ *ᵥ ![x, p]) 0) ((planeRotMat θ *ᵥ ![x, p]) 1) := by
  rw [← wignerOpℂ_phaseCoord, wignerOpℂ_rotChannel]
  have heq : Complex.exp (Complex.I * (θ : ℂ)) * phaseCoord x p =
      phaseCoord ((planeRotMat θ *ᵥ ![x, p]) 0) ((planeRotMat θ *ᵥ ![x, p]) 1) := by
    rw [planeRotMat_mulVec, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
    apply Complex.ext <;>
      simp only [phaseCoord_re, phaseCoord_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [heq, wignerOpℂ_phaseCoord]

/-- Exact symplectic Wigner covariance for general complex squeezing:
`W_{𝒮(z)[ρ]}(x, p) = W_ρ(M(z) · (x, p))` (Sec. 4.2, `main.tex:535–543`). -/
theorem wignerOp_complexSqueezeChannel (z : ℂ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (complexSqueezeChannel z ρ) x p =
      wignerOp ρ ((squeezeMat z *ᵥ ![x, p]) 0) ((squeezeMat z *ᵥ ![x, p]) 1) := by
  have hcomp : complexSqueezeChannel z =
      (rotChannel (-Complex.arg z / 2)).comp
        ((realSqueezeChannel ‖z‖).comp (rotChannel (Complex.arg z / 2))) := by
    rw [complexSqueezeChannel_def, rotChannel_def, rotChannel_def, realSqueezeChannel_def,
      unitaryConjOfEquiv_comp, unitaryConjOfEquiv_comp]
    congr 1; exact LinearIsometryEquiv.ext fun ψ ↦ complexSqueezeOp_apply z ψ
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    wignerOp_rotChannel_eq, wignerOp_realSqueezeChannel, wignerOp_rotChannel_eq]
  have hvec : ![Real.exp ‖z‖ * (planeRotMat (-Complex.arg z / 2) *ᵥ ![x, p]) 0,
      Real.exp (-‖z‖) * (planeRotMat (-Complex.arg z / 2) *ᵥ ![x, p]) 1] =
      Matrix.diagonal ![Real.exp ‖z‖, Real.exp (-‖z‖)] *ᵥ
        (planeRotMat (-Complex.arg z / 2) *ᵥ ![x, p]) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← squeezeMat_eq_planeRotMat]

/-- Exact Wigner transformation under sequentially composed complex squeezing channels. -/
theorem wignerOp_seqCompose_complexSqueezeChannel_nat (n : ℕ) (z : ℕ → ℂ)
    (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (seqCompose (fun k : Fin n ↦ complexSqueezeChannel (z k.val)) ρ) x p =
      wignerOp ρ
        (((orderedProd n (fun k ↦ squeezeMat (z k)))ᵀ *ᵥ ![x, p]) 0)
        (((orderedProd n (fun k ↦ squeezeMat (z k)))ᵀ *ᵥ ![x, p]) 1) := by
  induction n generalizing x p with
  | zero => simp
  | succ m ih =>
    rw [seqCompose_succ, ContinuousLinearMap.comp_apply, wignerOp_complexSqueezeChannel]
    simp only [Fin.val_last]
    have ih' := ih (((squeezeMat (z m)) *ᵥ ![x, p]) 0) (((squeezeMat (z m)) *ᵥ ![x, p]) 1)
    change wignerOp (seqCompose (fun k : Fin m ↦ complexSqueezeChannel (z k.val)) ρ) _ _ = _
    rw [ih']
    have hvec : ![((squeezeMat (z m)) *ᵥ ![x, p]) 0, ((squeezeMat (z m)) *ᵥ ![x, p]) 1] =
        squeezeMat (z m) *ᵥ ![x, p] := by ext i; fin_cases i <;> rfl
    have hmat : (orderedProd (m + 1) (fun k ↦ squeezeMat (z k)))ᵀ =
        (orderedProd m (fun k ↦ squeezeMat (z k)))ᵀ * squeezeMat (z m) := by
      rw [orderedProd_succ, Matrix.transpose_mul, squeezeMat_transpose]
    rw [hvec, Matrix.mulVec_mulVec, hmat]

theorem wignerOp_seqCompose_complexSqueezeChannel (n : ℕ) (z : Fin n → ℂ)
    (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    wignerOp (seqCompose (fun k ↦ complexSqueezeChannel (z k)) ρ) x p =
      wignerOp ρ
        (((orderedProd n (fun k ↦ if h : k < n then squeezeMat (z ⟨k, h⟩) else 1))ᵀ *ᵥ
            ![x, p]) 0)
        (((orderedProd n (fun k ↦ if h : k < n then squeezeMat (z ⟨k, h⟩) else 1))ᵀ *ᵥ
            ![x, p]) 1) := by
  let z' : ℕ → ℂ := fun k ↦ if h : k < n then z ⟨k, h⟩ else 0
  have h1 : (fun k : Fin n ↦ complexSqueezeChannel (z k)) =
      fun k : Fin n ↦ complexSqueezeChannel (z' k.val) := by
    funext k; simp [z', k.isLt]
  have h2 : orderedProd n (fun k ↦ squeezeMat (z' k)) =
      orderedProd n (fun k ↦ if h : k < n then squeezeMat (z ⟨k, h⟩) else 1) :=
    orderedProd_congr fun k hk ↦ by simp [z', hk]
  rw [h1, wignerOp_seqCompose_complexSqueezeChannel_nat, h2]

/-! #### General `ℝ`-Banach algebra exponential bounds and Trotter approximation -/

private lemma real_exp_eq_tsum' (r : ℝ) :
    Real.exp r = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * r ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  exact tsum_congr fun n ↦ smul_eq_mul _ _

private lemma real_exp_summable (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * r ^ n) := by
  simpa [Real.norm_of_nonneg hr, smul_eq_mul] using
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) r

private lemma tsum_expSeries_succ_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    (x : ℬ) (m : ℕ) :
    ‖∑' n : ℕ, (((n + (m + 1)).factorial : ℝ)⁻¹) • x ^ (n + (m + 1))‖ ≤
      ∑' n : ℕ, ((n + (m + 1)).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + (m + 1)) := by
  have hns := (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).comp_injective
    (add_left_injective (m + 1))
  have hrs := (real_exp_summable ‖x‖ (norm_nonneg x)).comp_injective (add_left_injective (m + 1))
  refine (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum (fun n ↦ ?_) hns hrs)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos _)) (by positivity)

private lemma norm_exp_sub_one_le_exp_sub_one {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (x : ℬ) : ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have h1 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).sum_add_tsum_nat_add 1
  rw [(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq, Finset.sum_range_one,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero] at h1
  have h2 := (real_exp_summable ‖x‖ (norm_nonneg x)).sum_add_tsum_nat_add 1
  rw [← real_exp_eq_tsum', Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, mul_one] at h2
  rw [show NormedSpace.exp x - 1 = ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • x ^ (n + 1) by
    rw [← h1, add_sub_cancel_left], show Real.exp ‖x‖ - 1 = ∑' n : ℕ,
      ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1) by rw [← h2, add_sub_cancel_left]]
  exact tsum_expSeries_succ_le x 0

private lemma norm_exp_sub_one_sub_le_exp_sub_one_sub {ℬ : Type*} [NormedRing ℬ]
    [NormedAlgebra ℝ ℬ] [CompleteSpace ℬ] (x : ℬ) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h1 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).sum_add_tsum_nat_add 2
  simp only [(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one] at h1
  have h2 := (real_exp_summable ‖x‖ (norm_nonneg x)).sum_add_tsum_nat_add 2
  simp only [← real_exp_eq_tsum', Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
    one_mul] at h2
  rw [show NormedSpace.exp x - 1 - x = ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • x ^ (n + 2) by
    rw [← h1]; abel, show Real.exp ‖x‖ - 1 - ‖x‖ = ∑' n : ℕ,
      ((n + 2).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 2) by rw [← h2]; ring]
  exact tsum_expSeries_succ_le x 1

private lemma real_exp_sub_one_le {t : ℝ} : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma real_exp_sub_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - 1 - t ≤ t ^ 2 * Real.exp t := by
  have hsum := real_exp_summable t ht
  have hsplit := hsum.sum_add_tsum_nat_add 2
  simp only [← real_exp_eq_tsum', Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
    one_mul] at hsplit
  rw [show Real.exp t - 1 - t = ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ * t ^ (n + 2) by
    rw [← hsplit]; ring]
  calc ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ * t ^ (n + 2)
      ≤ ∑' n : ℕ, t ^ 2 * ((n.factorial : ℝ)⁻¹ * t ^ n) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum.comp_injective (add_left_injective 2))
          (hsum.const_smul (t ^ 2))
        have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
            (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
        rw [pow_add, mul_comm (t ^ n) (t ^ 2), show t ^ 2 * ((n.factorial : ℝ)⁻¹ * t ^ n) =
          (n.factorial : ℝ)⁻¹ * (t ^ 2 * t ^ n) by ring]
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = t ^ 2 * Real.exp t := by rw [tsum_mul_left, ← real_exp_eq_tsum']

theorem norm_exp_sub_one_le_real {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (x : ℬ) : ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ :=
  (norm_exp_sub_one_le_exp_sub_one x).trans real_exp_sub_one_le

theorem norm_exp_sub_one_sub_le_real {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (x : ℬ) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ :=
  (norm_exp_sub_one_sub_le_exp_sub_one_sub x).trans (real_exp_sub_one_sub_le (norm_nonneg x))

/-- Quadratic Trotter / Baker–Campbell–Hausdorff remainder bound in any real Banach algebra:
`‖exp A * exp B - exp (A + B)‖ ≤ 2 * (‖A‖ + ‖B‖)² * exp (‖A‖ + ‖B‖)`
(Sec. 4.2, `main.tex:535–542`, Eq. `(74)`). -/
theorem norm_exp_mul_exp_sub_exp_add_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (A B : ℬ) :
    ‖NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp (A + B)‖ ≤
      2 * (‖A‖ + ‖B‖) ^ 2 * Real.exp (‖A‖ + ‖B‖) := by
  let r : ℝ := ‖A‖ + ‖B‖
  have hsplit : NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp (A + B) =
      (NormedSpace.exp A - 1) * (NormedSpace.exp B - 1) +
        (NormedSpace.exp A - 1 - A) + (NormedSpace.exp B - 1 - B) -
        (NormedSpace.exp (A + B) - 1 - (A + B)) := by noncomm_ring
  have h1 : ‖(NormedSpace.exp A - 1) * (NormedSpace.exp B - 1)‖ ≤ (‖A‖ * ‖B‖) * Real.exp r :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_sub_one_le_real A) (norm_exp_sub_one_le_real B)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [r]; rw [Real.exp_add]; ring))
  have h2 : ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp r :=
    (norm_exp_sub_one_sub_le_real A).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg B)))
        (sq_nonneg _))
  have h3 : ‖NormedSpace.exp B - 1 - B‖ ≤ ‖B‖ ^ 2 * Real.exp r :=
    (norm_exp_sub_one_sub_le_real B).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg A)))
        (sq_nonneg _))
  have h4 : ‖NormedSpace.exp (A + B) - 1 - (A + B)‖ ≤ r ^ 2 * Real.exp r :=
    (norm_exp_sub_one_sub_le_real (A + B)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2)
        (Real.exp_le_exp.mpr (norm_add_le A B)) (Real.exp_pos _).le (sq_nonneg r))
  have hab : ‖A‖ ^ 2 + ‖A‖ * ‖B‖ + ‖B‖ ^ 2 ≤ r ^ 2 := by
    dsimp [r]; nlinarith [norm_nonneg A, norm_nonneg B]
  rw [hsplit]
  calc ‖(NormedSpace.exp A - 1) * (NormedSpace.exp B - 1) + (NormedSpace.exp A - 1 - A) +
          (NormedSpace.exp B - 1 - B) - (NormedSpace.exp (A + B) - 1 - (A + B))‖
      ≤ (‖(NormedSpace.exp A - 1) * (NormedSpace.exp B - 1)‖ + ‖NormedSpace.exp A - 1 - A‖ +
          ‖NormedSpace.exp B - 1 - B‖) + ‖NormedSpace.exp (A + B) - 1 - (A + B)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖A‖ ^ 2 + ‖A‖ * ‖B‖ + ‖B‖ ^ 2 + r ^ 2) * Real.exp r := by linarith
    _ ≤ (r ^ 2 + r ^ 2) * Real.exp r := by gcongr
    _ = 2 * r ^ 2 * Real.exp r := by ring

private lemma norm_orderedProd_exp_le_exp_sum {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [NormOneClass ℬ] (n : ℕ) (A : ℕ → ℬ) :
    ‖orderedProd n (fun k ↦ NormedSpace.exp (A k))‖ ≤
      Real.exp (∑ k ∈ Finset.range n, ‖A k‖) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ ℬ
  calc ‖orderedProd n (fun k ↦ NormedSpace.exp (A k))‖
      ≤ ∏ k ∈ Finset.range n, ‖NormedSpace.exp (A k)‖ := norm_orderedProd_le n _
    _ ≤ ∏ k ∈ Finset.range n, Real.exp ‖A k‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ TauCeti.norm_exp_le_exp_norm norm_one.le (A k)
    _ = Real.exp (∑ k ∈ Finset.range n, ‖A k‖) := (Real.exp_sum _ _).symm

private lemma norm_orderedProd_exp_sub_one_le_exp_sum {ℬ : Type*} [NormedRing ℬ]
    [NormedAlgebra ℝ ℬ] [CompleteSpace ℬ] [NormOneClass ℬ] (n : ℕ) (A : ℕ → ℬ) :
    ‖orderedProd n (fun k ↦ NormedSpace.exp (A k)) - 1‖ ≤
      Real.exp (∑ k ∈ Finset.range n, ‖A k‖) - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let P := orderedProd m (fun k ↦ NormedSpace.exp (A k))
    have hsplit : orderedProd (m + 1) (fun k ↦ NormedSpace.exp (A k)) - 1 =
        (NormedSpace.exp (A m) - 1) * P + (P - 1) := by
      rw [orderedProd_succ]; change NormedSpace.exp (A m) * P - 1 = _; noncomm_ring
    rw [hsplit, Finset.sum_range_succ]
    calc ‖(NormedSpace.exp (A m) - 1) * P + (P - 1)‖
        ≤ ‖NormedSpace.exp (A m) - 1‖ * ‖P‖ + ‖P - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (Real.exp ‖A m‖ - 1) * Real.exp (∑ k ∈ Finset.range m, ‖A k‖) +
            (Real.exp (∑ k ∈ Finset.range m, ‖A k‖) - 1) :=
          add_le_add (mul_le_mul (norm_exp_sub_one_le_exp_sub_one (A m))
            (norm_orderedProd_exp_le_exp_sum m A) (norm_nonneg _)
            (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg _)))) ih
      _ = Real.exp (∑ k ∈ Finset.range m, ‖A k‖ + ‖A m‖) - 1 := by rw [Real.exp_add]; ring

/-- First-order remainder bound for arbitrary non-commuting ordered exponential products. -/
theorem norm_orderedProd_exp_sub_one_sub_sum_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] [NormOneClass ℬ] (n : ℕ) (A : ℕ → ℬ) :
    ‖orderedProd n (fun k ↦ NormedSpace.exp (A k)) - 1 - ∑ k ∈ Finset.range n, A k‖ ≤
      (∑ k ∈ Finset.range n, ‖A k‖) ^ 2 * Real.exp (∑ k ∈ Finset.range n, ‖A k‖) := by
  have hsharp : ∀ m : ℕ,
      ‖orderedProd m (fun k ↦ NormedSpace.exp (A k)) - 1 - ∑ k ∈ Finset.range m, A k‖ ≤
        Real.exp (∑ k ∈ Finset.range m, ‖A k‖) - 1 - ∑ k ∈ Finset.range m, ‖A k‖ := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      let P := orderedProd k (fun j ↦ NormedSpace.exp (A j))
      let S := ∑ j ∈ Finset.range k, A j
      have hsplit : orderedProd (k + 1) (fun j ↦ NormedSpace.exp (A j)) - 1 -
          ∑ j ∈ Finset.range (k + 1), A j =
          (NormedSpace.exp (A k) - 1 - A k) * P + A k * (P - 1) + (P - 1 - S) := by
        rw [orderedProd_succ, Finset.sum_range_succ]
        change NormedSpace.exp (A k) * P - 1 - (S + A k) = _; noncomm_ring
      rw [hsplit, Finset.sum_range_succ]
      have hsub1 : 0 ≤ Real.exp ‖A k‖ - 1 - ‖A k‖ := by linarith [Real.add_one_le_exp ‖A k‖]
      calc ‖(NormedSpace.exp (A k) - 1 - A k) * P + A k * (P - 1) + (P - 1 - S)‖
          ≤ ‖NormedSpace.exp (A k) - 1 - A k‖ * ‖P‖ + ‖A k‖ * ‖P - 1‖ + ‖P - 1 - S‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)
        _ ≤ (Real.exp ‖A k‖ - 1 - ‖A k‖) * Real.exp (∑ j ∈ Finset.range k, ‖A j‖) +
              ‖A k‖ * (Real.exp (∑ j ∈ Finset.range k, ‖A j‖) - 1) +
              (Real.exp (∑ j ∈ Finset.range k, ‖A j‖) - 1 - ∑ j ∈ Finset.range k, ‖A j‖) :=
            add_le_add (add_le_add (mul_le_mul (norm_exp_sub_one_sub_le_exp_sub_one_sub (A k))
              (norm_orderedProd_exp_le_exp_sum k A) (norm_nonneg _) hsub1)
              (mul_le_mul_of_nonneg_left (norm_orderedProd_exp_sub_one_le_exp_sum k A)
                (norm_nonneg _))) ih
        _ = Real.exp (∑ j ∈ Finset.range k, ‖A j‖ + ‖A k‖) - 1 -
              (∑ j ∈ Finset.range k, ‖A j‖ + ‖A k‖) := by rw [Real.exp_add]; ring
  exact (hsharp n).trans
    (real_exp_sub_one_sub_le (Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)))

/-- Full `n`-step non-commutative Trotter bound comparing `orderedProd n (exp (A k))` against
`exp (∑_{k < n} A k)` in `O((∑ ‖A k‖)²)` (Sec. 4.2, `main.tex:535–542`, Eq. `(74)`). -/
theorem norm_orderedProd_exp_sub_exp_sum_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] [NormOneClass ℬ] (n : ℕ) (A : ℕ → ℬ) :
    ‖orderedProd n (fun k ↦ NormedSpace.exp (A k)) -
        NormedSpace.exp (∑ k ∈ Finset.range n, A k)‖ ≤
      2 * (∑ k ∈ Finset.range n, ‖A k‖) ^ 2 * Real.exp (∑ k ∈ Finset.range n, ‖A k‖) := by
  let S := ∑ k ∈ Finset.range n, A k
  let T := ∑ k ∈ Finset.range n, ‖A k‖
  have hS_le : ‖S‖ ≤ T := norm_sum_le _ _
  rw [show orderedProd n (fun k ↦ NormedSpace.exp (A k)) - NormedSpace.exp S =
      (orderedProd n (fun k ↦ NormedSpace.exp (A k)) - 1 - S) -
        (NormedSpace.exp S - 1 - S) by abel]
  have h2 : ‖NormedSpace.exp S - 1 - S‖ ≤ T ^ 2 * Real.exp T :=
    (norm_exp_sub_one_sub_le_real S).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hS_le 2) (Real.exp_le_exp.mpr hS_le)
        (Real.exp_pos _).le (sq_nonneg T))
  calc ‖(orderedProd n (fun k ↦ NormedSpace.exp (A k)) - 1 - S) - (NormedSpace.exp S - 1 - S)‖
      ≤ ‖orderedProd n (fun k ↦ NormedSpace.exp (A k)) - 1 - S‖ +
        ‖NormedSpace.exp S - 1 - S‖ := norm_sub_le _ _
    _ ≤ T ^ 2 * Real.exp T + T ^ 2 * Real.exp T :=
        add_le_add (norm_orderedProd_exp_sub_one_sub_sum_le n A) h2
    _ = 2 * T ^ 2 * Real.exp T := by ring

/-- Real-Banach-algebra Cesàro decoupling theorem: if `‖X k‖ ≤ M` and `(n : ℝ)⁻¹ • ∑ k < n, X k`
converges to `0`, then `orderedProd N (fun k ↦ exp ((τ / N) • X k)) → 1`. -/
theorem tendsto_orderedProd_exp_of_cesaro_zero_real {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] [NormOneClass ℬ] (M : ℝ) (X : ℕ → ℬ) (hX_bound : ∀ k, ‖X k‖ ≤ M)
    (hX_cesaro :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, X k) atTop (𝓝 0))
    (τ : ℝ) :
    Tendsto (fun N : ℕ ↦ orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℝ)) • X k)))
      atTop (𝓝 1) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ ℬ
  let S : ℕ → ℬ := fun k ↦ ∑ j ∈ Finset.range k, X j
  let a : ℕ → ℝ := fun n ↦ ‖((n : ℝ)⁻¹) • S n‖
  have hM_nn : 0 ≤ M := (norm_nonneg (X 0)).trans (hX_bound 0)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by simpa [a, S] using hX_cesaro.norm
  have ha_cesaro : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1))
      atTop (𝓝 0) :=
    Filter.Tendsto.cesaro (ha_tendsto.comp (tendsto_add_atTop_nat 1))
  let K : ℝ := Real.exp (|τ| * M)
  have hbound_fn : ∀ N : ℕ, 1 ≤ N →
      ‖orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℝ)) • X k)) - 1‖ ≤
        |τ| * K * a N + (τ ^ 2 * M * K ^ 2) *
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) +
          ((|τ| * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let h : ℝ := τ / (N : ℝ)
    let U : ℕ → ℬ := fun k ↦ NormedSpace.exp (h • X k)
    let P : ℕ → ℬ := fun k ↦ orderedProd k U
    have hA_b : ∀ k : ℕ, ‖h • X k‖ ≤ |τ| * M / N := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left (hX_bound k) (by positivity)).trans_eq (by ring)
    have hA_le : ∀ k : ℕ, ‖h • X k‖ ≤ |τ| * M := fun k ↦
      (hA_b k).trans (div_le_self (mul_nonneg (abs_nonneg τ) hM_nn) (by exact_mod_cast hN1))
    have hP_b : ∀ k ≤ N, ‖P k‖ ≤ K := fun k hk ↦ by
      have hk1 : ‖P k‖ ≤ (Real.exp (|τ| * M / N)) ^ k := norm_orderedProd_le_pow fun j _ ↦
        (TauCeti.norm_exp_le_exp_norm norm_one.le (h • X j)).trans (Real.exp_le_exp.mpr (hA_b j))
      exact hk1.trans ((pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hk).trans_eq (by
        rw [← Real.exp_nat_mul]; congr 1; field_simp [hN_pos.ne']))
    have hU_sub : ∀ k : ℕ, ‖U k - 1‖ ≤ (|τ| * M / N) * K := fun k ↦
      (norm_exp_sub_one_le_real _).trans (mul_le_mul (hA_b k)
        (Real.exp_le_exp.mpr (hA_le k)) (Real.exp_pos _).le (by positivity))
    have hR_sub : ∀ k : ℕ, ‖U k - 1 - h • X k‖ ≤ (|τ| * M / N) ^ 2 * K := fun k ↦
      (norm_exp_sub_one_sub_le_real _).trans (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hA_b k) 2)
        (Real.exp_le_exp.mpr (hA_le k)) (Real.exp_pos _).le (by positivity))
    have hP_sub : P N - 1 = (∑ k ∈ Finset.range N, (h • X k) * P k) +
        (∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k) := by
      rw [orderedProd_sub_one_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by noncomm_ring
    have hparts : ∑ k ∈ Finset.range N, (h • X k) * P k =
        (h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
      have hterm : ∀ k : ℕ, (h • X k) * P k =
          (h • (S (k + 1) * P (k + 1)) - h • (S k * P k)) -
            (h • S (k + 1)) * ((U k - 1) * P k) := fun k ↦ by
        have hS : X k = S (k + 1) - S k := by
          dsimp only [S]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hP : P (k + 1) - P k = (U k - 1) * P k := by
          dsimp only [P]; rw [orderedProd_succ]; noncomm_ring
        rw [hS, ← hP]; simp only [smul_mul_assoc, ← smul_sub]; congr 1; noncomm_ring
      calc ∑ k ∈ Finset.range N, (h • X k) * P k
          = (∑ k ∈ Finset.range N, (h • (S (k + 1) * P (k + 1)) - h • (S k * P k))) -
              ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
            rw [Finset.sum_range_sub (fun k ↦ h • (S k * P k)) N,
              show S 0 = 0 by simp [S], zero_mul, smul_zero, sub_zero, smul_mul_assoc]
    have h_head : ‖(h • S N) * P N‖ ≤ |τ| * K * a N := by
      rw [show h • S N = τ • (((N : ℝ)⁻¹) • S N) by rw [smul_smul]; congr 1, smul_mul_assoc,
        norm_smul, Real.norm_eq_abs]
      calc |τ| * ‖(((N : ℝ)⁻¹) • S N) * P N‖ ≤ |τ| * (a N * K) :=
            mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hP_b N le_rfl) (norm_nonneg _))) (abs_nonneg _)
        _ = |τ| * K * a N := by ring
    have h_mid : ‖∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖ ≤
        (τ ^ 2 * M * K ^ 2) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) := by
      have h_each : ∀ k ∈ Finset.range N, ‖(h • S (k + 1)) * ((U k - 1) * P k)‖ ≤
            (τ ^ 2 * M * K ^ 2) * (N : ℝ)⁻¹ * a (k + 1) := fun k hk ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        have hS_rew : h • S (k + 1) =
            (τ * (((k + 1 : ℕ) : ℝ) / (N : ℝ))) • ((((k + 1 : ℕ) : ℝ)⁻¹) • S (k + 1)) := by
          rw [smul_smul]; congr 1; dsimp only [h]
          field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ((k + 1 : ℕ) : ℝ) ≠ 0)]
        have h1_b : ‖h • S (k + 1)‖ ≤ |τ| * a (k + 1) := by
          rw [hS_rew, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg τ)
            ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hkN))) (norm_nonneg _)
        have h2_b : ‖(U k - 1) * P k‖ ≤ (|τ| * M / N) * K ^ 2 :=
          (norm_mul_le _ _).trans ((mul_le_mul (hU_sub k) (hP_b k hkN.le) (norm_nonneg _)
            (by positivity)).trans_eq (by ring))
        exact (norm_mul_le _ _).trans ((mul_le_mul h1_b h2_b (norm_nonneg _)
          (by positivity)).trans_eq (by rw [← sq_abs τ]; ring))
      calc ‖∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖
          ≤ ∑ k ∈ Finset.range N, (τ ^ 2 * M * K ^ 2) * (N : ℝ)⁻¹ * a (k + 1) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum h_each)
        _ = (τ ^ 2 * M * K ^ 2) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) := by
            rw [← Finset.mul_sum]; ring
    have h_quad : ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖ ≤
        ((|τ| * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by
      calc ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖
          ≤ ∑ _k ∈ Finset.range N, ((|τ| * M / N) ^ 2 * K) * K :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ (norm_mul_le _ _).trans
              (mul_le_mul (hR_sub k) (hP_b k (Finset.mem_range.mp hk).le)
                (norm_nonneg _) (by positivity)))
        _ = ((|τ| * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by simp; field_simp [hN_pos.ne']
    change ‖P N - 1‖ ≤ _; rw [hP_sub, hparts]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
  have hrhs : Tendsto (fun N : ℕ ↦ |τ| * K * a N + (τ ^ 2 * M * K ^ 2) *
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) +
      ((|τ| * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((ha_tendsto.const_mul (|τ| * K)).add
      (ha_cesaro.const_mul (τ ^ 2 * M * K ^ 2))).add
      (tendsto_inv_atTop_nhds_zero_nat.const_mul ((|τ| * M) ^ 2 * K ^ 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact hbound_fn N hN1

/-! #### Operator bridge `toPlaneCLM` from `Matrix (Fin 2) (Fin 2) ℝ` to `(Fin 2 → ℝ) →L[ℝ] _` -/

/-- Canonical embedding of `2 × 2` real matrices into `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` without
registering a global matrix norm instance. -/
def toPlaneCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin A)
    (max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)) fun v ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      rw [Matrix.mulVecLin_apply, Real.norm_eq_abs]
      have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      have hrow : |(A *ᵥ v) i| ≤ (|A i 0| + |A i 1|) * ‖v‖ := by
        calc |(A *ᵥ v) i| = |A i 0 * v 0 + A i 1 * v 1| := by
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          _ ≤ |A i 0| * ‖v‖ + |A i 1| * ‖v‖ :=
              (abs_add_le _ _).trans (by simp only [abs_mul]; gcongr)
          _ = (|A i 0| + |A i 1|) * ‖v‖ := by ring
      refine hrow.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

@[simp] theorem toPlaneCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    toPlaneCLM A v = A *ᵥ v := LinearMap.mkContinuous_apply _ _ _ _

@[simp] theorem toPlaneCLM_zero : toPlaneCLM 0 = 0 := by ext v i; simp
@[simp] theorem toPlaneCLM_one : toPlaneCLM 1 = 1 := by ext v i; simp
@[simp] theorem toPlaneCLM_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (A + B) = toPlaneCLM A + toPlaneCLM B := by ext v i; simp [Matrix.add_mulVec]
@[simp] theorem toPlaneCLM_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (A - B) = toPlaneCLM A - toPlaneCLM B := by ext v i; simp [Matrix.sub_mulVec]
@[simp] theorem toPlaneCLM_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (c • A) = c • toPlaneCLM A := by ext v i; simp [Matrix.smul_mulVec]

@[simp] theorem toPlaneCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (A * B) = toPlaneCLM A * toPlaneCLM B := by
  ext v i
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, toPlaneCLM_apply,
    toPlaneCLM_apply, toPlaneCLM_apply, Matrix.mulVec_mulVec]

@[simp] theorem toPlaneCLM_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    toPlaneCLM (A ^ n) = (toPlaneCLM A) ^ n := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih]

private lemma toPlaneCLM_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (∑ k ∈ s, f k) = ∑ k ∈ s, toPlaneCLM (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, toPlaneCLM_add, ih, Finset.sum_insert ha]

theorem norm_toPlaneCLM_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖toPlaneCLM A‖ ≤ max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_toPlaneCLM_squeezeGenMat_le (z : ℂ) :
    ‖toPlaneCLM (squeezeGenMat z)‖ ≤ 2 * ‖z‖ := by
  refine (norm_toPlaneCLM_le _).trans ?_
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  simp only [squeezeGenMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
  exact max_le (by linarith) (by linarith)

theorem abs_apply_le_norm_toPlaneCLM (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |A i j| ≤ ‖toPlaneCLM A‖ := by
  let e : Fin 2 → ℝ := Pi.single j 1
  have he_norm : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; by_cases hk : k = j <;> simp [e, hk]
  calc |A i j| = ‖(toPlaneCLM A e) i‖ := by simp [e, Matrix.mulVec_single, Real.norm_eq_abs]
    _ ≤ ‖toPlaneCLM A e‖ := norm_le_pi_norm _ i
    _ ≤ ‖toPlaneCLM A‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖toPlaneCLM A‖ * 1 := mul_le_mul_of_nonneg_left he_norm (norm_nonneg _)
    _ = ‖toPlaneCLM A‖ := mul_one _

theorem continuous_toPlaneCLM : Continuous toPlaneCLM := by
  have heq : (toPlaneCLM : Matrix (Fin 2) (Fin 2) ℝ → _) = fun A ↦
      A 0 0 • toPlaneCLM (Matrix.of ![![1, 0], ![0, 0]]) +
      A 0 1 • toPlaneCLM (Matrix.of ![![0, 1], ![0, 0]]) +
      A 1 0 • toPlaneCLM (Matrix.of ![![0, 0], ![1, 0]]) +
      A 1 1 • toPlaneCLM (Matrix.of ![![0, 0], ![0, 1]]) := by
    funext A; ext v i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  have hc : ∀ i j : Fin 2, Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  fun_prop

theorem toPlaneCLM_exp (A : Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (NormedSpace.exp A) = NormedSpace.exp (toPlaneCLM A) := by
  have hsumm_ij : ∀ i j : Fin 2,
      Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (A ^ n) i j) := fun i j ↦ by
    have hmaj : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖toPlaneCLM A‖ ^ n) := by
      simpa [Real.norm_of_nonneg (norm_nonneg _), smul_eq_mul] using
        NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖toPlaneCLM A‖
    refine hmaj.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hle : |(A ^ n) i j| ≤ ‖toPlaneCLM A‖ ^ n :=
      (abs_apply_le_norm_toPlaneCLM (A ^ n) i j).trans (by
        rw [toPlaneCLM_pow]; by_cases hn : n = 0
        · subst hn; simp
        · exact norm_pow_le' _ (Nat.pos_of_ne_zero hn))
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hsumm : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_ij i j
  let toAdd : Matrix (Fin 2) (Fin 2) ℝ →+ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    { toFun := toPlaneCLM, map_zero' := toPlaneCLM_zero, map_add' := toPlaneCLM_add }
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (toPlaneCLM A) ^ n)
      (toPlaneCLM (NormedSpace.exp A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (hsumm.hasSum.map toAdd continuous_toPlaneCLM).congr_fun fun n ↦ by
      change _ = toPlaneCLM ((n.factorial : ℝ)⁻¹ • A ^ n)
      rw [toPlaneCLM_smul, toPlaneCLM_pow]
  exact hhas.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (toPlaneCLM A))

private lemma toPlaneCLM_orderedProd (n : ℕ) (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    toPlaneCLM (orderedProd n f) = orderedProd n (fun k ↦ toPlaneCLM (f k)) := by
  induction n with | zero => simp | succ m ih => simp [orderedProd_succ, ih]

/-- Quantitative `O((∑ ‖z k‖)²)` symplectic Trotter error bound for complex squeezing products
(Sec. 4.2, `main.tex:535–542`, Eq. `(74)`). -/
theorem norm_orderedProd_squeezeMat_sub_squeezeMat_sum_le (n : ℕ) (z : ℕ → ℂ) :
    ‖toPlaneCLM (orderedProd n (fun k ↦ squeezeMat (z k)) -
        squeezeMat (∑ k ∈ Finset.range n, z k))‖ ≤
      2 * (∑ k ∈ Finset.range n, 2 * ‖z k‖) ^ 2 * Real.exp (∑ k ∈ Finset.range n, 2 * ‖z k‖) := by
  have hsum_mat : ∑ k ∈ Finset.range n, squeezeGenMat (z k) =
      squeezeGenMat (∑ k ∈ Finset.range n, z k) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, squeezeGenMat_add, ih]
  rw [toPlaneCLM_sub, toPlaneCLM_orderedProd]
  have heq1 : (fun k ↦ toPlaneCLM (squeezeMat (z k))) =
      fun k ↦ NormedSpace.exp (toPlaneCLM (squeezeGenMat (z k))) := by
    funext k; rw [squeezeMat_def, toPlaneCLM_exp]
  have heq2 : toPlaneCLM (squeezeMat (∑ k ∈ Finset.range n, z k)) =
      NormedSpace.exp (∑ k ∈ Finset.range n, toPlaneCLM (squeezeGenMat (z k))) := by
    rw [squeezeMat_def, ← hsum_mat, toPlaneCLM_exp, toPlaneCLM_sum]
  rw [heq1, heq2]
  exact (norm_orderedProd_exp_sub_exp_sum_le n (fun k ↦ toPlaneCLM (squeezeGenMat (z k)))).trans
    (by gcongr <;> exact norm_toPlaneCLM_squeezeGenMat_le (z _))

/-- Convergence of the symplectic `SL(2, ℝ)` matrix product to `1` when complex squeezing
generators are uniformly bounded and Cesàro-average to zero. -/
theorem tendsto_squeezeMat_orderedProd_of_cesaro_zero (R : ℝ) (z : ℕ → ℂ)
    (hz_bound : ∀ k, ‖z k‖ ≤ R)
    (hz_cesaro : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, z k) atTop (𝓝 0))
    (τ : ℝ) :
    Tendsto (fun N : ℕ ↦ orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)))
      atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let X : ℕ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun k ↦ toPlaneCLM (squeezeGenMat (z k))
  have hX_bound : ∀ k, ‖X k‖ ≤ 2 * R := fun k ↦
    (norm_toPlaneCLM_squeezeGenMat_le (z k)).trans (by linarith [hz_bound k])
  have hX_cesaro :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, X k) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, X k) =
        fun n : ℕ ↦ toPlaneCLM (squeezeGenMat (((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, z k)) := by
      funext n
      have hzsum : ∑ k ∈ Finset.range n, squeezeGenMat (z k) =
          squeezeGenMat (∑ k ∈ Finset.range n, z k) := by
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, squeezeGenMat_add, ih]
      dsimp only [X]
      rw [← toPlaneCLM_sum, ← toPlaneCLM_smul, hzsum, Complex.real_smul, squeezeGenMat_smul]
    rw [heq]
    have hcont : Continuous (fun w : ℂ ↦ toPlaneCLM (squeezeGenMat w)) :=
      continuous_toPlaneCLM.comp (continuous_matrix fun i j ↦ by
        simp only [squeezeGenMat_apply]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop)
    simpa only [Function.comp_def, squeezeGenMat_zero, toPlaneCLM_zero] using
      (hcont.continuousAt (x := 0)).tendsto.comp hz_cesaro
  have htend_clm := tendsto_orderedProd_exp_of_cesaro_zero_real (2 * R) X hX_bound hX_cesaro τ
  have heq_prod : (fun N : ℕ ↦ orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℝ)) • X k))) =
      fun N : ℕ ↦ toPlaneCLM (orderedProd N
        (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k))) := by
    funext N; rw [toPlaneCLM_orderedProd]
    exact orderedProd_congr fun k _ ↦ by
      rw [squeezeMat_def, squeezeGenMat_smul, ← toPlaneCLM_smul, toPlaneCLM_exp]
  rw [heq_prod] at htend_clm
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp htend_clm)
  simpa [Real.norm_eq_abs, toPlaneCLM_sub, toPlaneCLM_one] using abs_apply_le_norm_toPlaneCLM
    (orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)) - 1) i j

/-- Wigner-function convergence of `squeezeProtocolA` under complex squeezing noise when
alternating generators are bounded and Cesàro-average to zero (Sec. 4.2, `main.tex:535–543`,
Eq. `(74)`). -/
theorem tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero (R : ℝ) (w : ℕ → ℂ)
    (hw_bound : ∀ k, ‖w k‖ ≤ R)
    (hw_cesaro : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k)
      atTop (𝓝 0))
    (τ : ℝ) (ρ : TraceClassEnd CVHilbert) (x p : ℝ) :
    Tendsto (fun N : ℕ ↦
        wignerOp (seqInterleaved (squeezeProtocolA N)
          (fun k : Fin N ↦ complexSqueezeChannel (((τ / (N : ℝ) : ℝ) : ℂ) * w k.val)) ρ) x p)
      atTop (𝓝 (wignerOp ρ x p)) := by
  let z : ℕ → ℂ := fun k ↦ (-1 : ℝ) ^ (k + 1) • w k
  have hz_bound : ∀ k, ‖z k‖ ≤ R := fun k ↦ by simpa [z, Complex.real_smul] using hw_bound k
  have htend_mat := tendsto_squeezeMat_orderedProd_of_cesaro_zero R z hz_bound hw_cesaro τ
  have htend_T : Tendsto (fun N : ℕ ↦
      (orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)))ᵀ)
      atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_one] using
      (continuous_id.matrix_transpose.continuousAt (x := 1)).tendsto.comp htend_mat
  have htend_vec : Tendsto (fun N : ℕ ↦
      (orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)))ᵀ *ᵥ ![x, p])
      atTop (𝓝 ![x, p]) := by
    simpa only [Function.comp_def, id_eq, Matrix.one_mulVec] using
      ((continuous_id.matrix_mulVec
        (continuous_const : Continuous fun _ : Matrix (Fin 2) (Fin 2) ℝ ↦ ![x, p])).continuousAt
          (x := 1)).tendsto.comp htend_T
  have htend_pair : Tendsto (fun N : ℕ ↦
      (((orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)))ᵀ *ᵥ ![x, p]) 0,
       ((orderedProd N (fun k ↦ squeezeMat (((τ / (N : ℝ) : ℝ) : ℂ) * z k)))ᵀ *ᵥ ![x, p]) 1))
      atTop (𝓝 (x, p)) :=
    ((continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp htend_vec).prodMk_nhds
      ((continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp htend_vec)
  refine (((continuous_wignerOp ρ).continuousAt (x := (x, p))).tendsto.comp htend_pair).congr
    fun N ↦ ?_
  rw [seqInterleaved_squeezeProtocolA_complex]
  have heq : (fun k : Fin N ↦ complexSqueezeChannel
      ((((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) * (((τ / (N : ℝ) : ℝ) : ℂ) * w k.val))) =
      fun k : Fin N ↦ complexSqueezeChannel (((τ / (N : ℝ) : ℝ) : ℂ) * z k.val) := by
    funext k; congr 1; simp only [z, Complex.real_smul]; ring
  rw [Function.comp_apply]; dsimp only
  rw [heq, wignerOp_seqCompose_complexSqueezeChannel_nat N
    (fun k ↦ (((τ / (N : ℝ) : ℝ) : ℂ) * z k)) ρ x p]

/-- Trace-norm continuity decoupling for `complexSqueezeChannel (s N) ρ` when `s N → 0`. -/
theorem tendsto_complexSqueezeChannel_of_tendsto_zero {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 0))
    (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦ complexSqueezeChannel (s N) ρ) atTop (𝓝 ρ) := by
  have hlim := ((continuous_complexSqueezeChannel_apply ρ).continuousAt (x := 0)).tendsto.comp hs
  simpa [Function.comp_def, complexSqueezeChannel_zero] using hlim

/-- Effective alternating Cesàro-mean trace-norm decoupling for complex squeezing. -/
theorem tendsto_complexSqueezeChannel_altCesaro_zero (w : ℕ → ℂ)
    (hw_cesaro : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k)
      atTop (𝓝 0))
    (τ : ℝ) (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦ complexSqueezeChannel
        (∑ k : Fin N, (((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) *
          (((τ / (N : ℝ) : ℝ) : ℂ) * w k.val)) ρ)
      atTop (𝓝 ρ) := by
  have hsum : ∀ N : ℕ, ∑ k : Fin N, (((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) *
      (((τ / (N : ℝ) : ℝ) : ℂ) * w k.val) =
      (τ : ℂ) * (((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) • w k) := fun N ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) * (((τ / (N : ℝ) : ℝ) : ℂ) * w k))]
    have hmul : ∀ k : ℕ, (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) * (((τ / (N : ℝ) : ℝ) : ℂ) * w k) =
        ((τ : ℂ) * ((N : ℝ)⁻¹ : ℂ)) * ((-1 : ℝ) ^ (k + 1) • w k) := fun k ↦ by
      simp only [Complex.real_smul, Complex.ofReal_div]; ring
    simp_rw [hmul, ← Finset.mul_sum, Complex.real_smul]
    push_cast; ring
  simp_rw [hsum]
  exact tendsto_complexSqueezeChannel_of_tendsto_zero
    (by simpa using hw_cesaro.const_mul (τ : ℂ)) ρ

end SymplecticTrotter

/-! ### Section 5: Combined `ℤ₄` & `ℤ₂ₘ` DD (`main.tex:548–579`, Eqs. `(75)–(80)`) -/

section CombinedGroupSummary

private lemma fin_val_zmod_finEquiv {N : ℕ} [NeZero N] (j : Fin N) :
    (ZMod.finEquiv N j).val = j.val := by
  cases N with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl

private lemma sum_multiplicative_zmod_eq_fin {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ g : Multiplicative (ZMod N), f (Multiplicative.toAdd g).val = ∑ j : Fin N, f j.val := by
  refine Fintype.sum_equiv
    (Multiplicative.toAdd.trans ((ZMod.finEquiv N).symm.toEquiv)) _ _ fun g ↦ ?_
  have hg := fin_val_zmod_finEquiv ((ZMod.finEquiv N).symm g.toAdd)
  simp only [RingEquiv.apply_symm_apply] at hg; exact congrArg f hg

/-- Explicit expansion of the `ℤ₄` sum `∑ g ∈ 𝒢, F(g)` over
`𝒢 = {1, R_{π/2}, R_π, R_{3π/2}}` (Sec. 4.3, `main.tex:553`, Eq. `(76)`). -/
theorem phaseRotZMod_two_sum_eq {M : Type*} [AddCommMonoid M]
    (F : (CVHilbert ≃ₗᵢ[ℂ] CVHilbert) → M) :
    ∑ g : Multiplicative (ZMod (2 * 2)), F (phaseRotZMod 2 g) =
      F 1 + F (phaseRotationOp (Real.pi / 2)) + F (phaseRotationOp Real.pi) +
        F (phaseRotationOp (3 * Real.pi / 2)) := by
  have heq : ∑ g : Multiplicative (ZMod (2 * 2)), F (phaseRotZMod 2 g) =
      ∑ j : Fin 4, F (phaseRotZMod 2 (Multiplicative.ofAdd (ZMod.finEquiv (2 * 2) j))) :=
    Fintype.sum_equiv
      (Multiplicative.toAdd.trans ((ZMod.finEquiv (2 * 2)).symm.toEquiv)) _ _ fun g ↦ by simp
  rw [heq, Fin.sum_univ_four, show ZMod.finEquiv (2 * 2) 0 = 0 from rfl,
    show ZMod.finEquiv (2 * 2) 1 = 1 from rfl, show ZMod.finEquiv (2 * 2) 2 = 2 from rfl,
    show ZMod.finEquiv (2 * 2) 3 = 3 from rfl, phaseRotZMod_two_zero, phaseRotZMod_two_one,
    phaseRotZMod_two_two, phaseRotZMod_two_three]

/-- `ℤ₄` group average over `Multiplicative (ZMod 4)` annihilates the combined quadratic
displacement-and-squeezing generator `quadNoiseGen α z` on every Hermite state `|n⟩`
(Sec. 4.3, `main.tex:557`, Eq. `(77)`). -/
theorem rotConjZMod_quadNoiseGen_average_zero (α z : ℂ) (n : ℕ) :
    ((Fintype.card (Multiplicative (ZMod 4)) : ℂ)⁻¹) •
      ∑ g : Multiplicative (ZMod 4),
        rotConjHermite (((Multiplicative.toAdd g).val : ℝ) * Real.pi / 2)
          (quadNoiseGen α z) n = 0 := by
  rw [sum_multiplicative_zmod_eq_fin (fun k : ℕ ↦
    rotConjHermite ((k : ℝ) * Real.pi / 2) (quadNoiseGen α z) n),
    show Fintype.card (Multiplicative (ZMod 4)) = 4 by simp]
  exact rotConjHermite_quadNoiseGen_average_zero α z n

/-- `ℤ₄` group average over `Multiplicative (ZMod 4)` annihilates `quadNoiseGen α z` on
finite Fock linear combinations. -/
theorem rotConjZMod_quadNoiseGen_fockSum_average_zero (α z : ℂ) (c : ℕ →₀ ℂ) :
    ((Fintype.card (Multiplicative (ZMod 4)) : ℂ)⁻¹) •
      ∑ g : Multiplicative (ZMod 4),
        rotConjFockSum (((Multiplicative.toAdd g).val : ℝ) * Real.pi / 2)
          (quadNoiseGen α z) c = 0 := by
  rw [sum_multiplicative_zmod_eq_fin (fun k : ℕ ↦
    rotConjFockSum ((k : ℝ) * Real.pi / 2) (quadNoiseGen α z) c),
    show Fintype.card (Multiplicative (ZMod 4)) = 4 by simp]
  exact rotConjFockSum_quadNoiseGen_average_zero α z c

/-- `ℤ₂ₘ` group average over `Multiplicative (ZMod (2 * m))` annihilates the degree-`m`
non-Gaussian polynomial noise generator `polyNoiseGen m b` on every Hermite state `|n⟩`
(Sec. 4.3, `main.tex:577`, Eq. `(80)`). -/
theorem rotConjZMod_polyNoiseGen_average_zero (m : ℕ) [NeZero m]
    (b : Fin m → ℂ) (n : ℕ) :
    ((Fintype.card (Multiplicative (ZMod (2 * m))) : ℂ)⁻¹) •
      ∑ g : Multiplicative (ZMod (2 * m)),
        rotConjHermite (((Multiplicative.toAdd g).val : ℝ) * Real.pi / m)
          (polyNoiseGen m b) n = 0 := by
  have hm : 0 < m := NeZero.pos m
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm.ne'⟩
  rw [sum_multiplicative_zmod_eq_fin (fun k : ℕ ↦
    rotConjHermite ((k : ℝ) * Real.pi / m) (polyNoiseGen m b) n), phaseRotZMod_card m]
  simpa using rotConjHermite_polyNoiseGen_average_zero hm b n

/-- `ℤ₂ₘ` group average over `Multiplicative (ZMod (2 * m))` annihilates `polyNoiseGen m b` on
finite Fock linear combinations (`main.tex:577`, Eq. `(80)`). -/
theorem rotConjZMod_polyNoiseGen_fockSum_average_zero (m : ℕ) [NeZero m]
    (b : Fin m → ℂ) (c : ℕ →₀ ℂ) :
    ((Fintype.card (Multiplicative (ZMod (2 * m))) : ℂ)⁻¹) •
      ∑ g : Multiplicative (ZMod (2 * m)),
        rotConjFockSum (((Multiplicative.toAdd g).val : ℝ) * Real.pi / m)
          (polyNoiseGen m b) c = 0 := by
  have hm : 0 < m := NeZero.pos m
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm.ne'⟩
  rw [sum_multiplicative_zmod_eq_fin (fun k : ℕ ↦
    rotConjFockSum ((k : ℝ) * Real.pi / m) (polyNoiseGen m b) c), phaseRotZMod_card m]
  simpa using rotConjFockSum_polyNoiseGen_average_zero hm b c

/-- A bounded operator on `CVHilbert` whose `phaseRotZMod m`-average vanishes on every Hermite
basis vector `|n⟩` has zero group average everywhere. -/
theorem groupAverageOp_phaseRotZMod_eq_zero_of_hermite (m : ℕ) [NeZero m]
    {A : CVHilbert →L[ℂ] CVHilbert}
    (hbasis : ∀ n : ℕ, groupAverageOp (phaseRotZMod m) A (TauCeti.hermiteFunctionLp ℂ n) = 0) :
    groupAverageOp (phaseRotZMod m) A = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hhas : HasSum (fun n : ℕ ↦ ((TauCeti.hermiteHilbertBasis ℂ).repr ψ n) •
      TauCeti.hermiteFunctionLp ℂ n) ψ := by
    simpa [TauCeti.coe_hermiteHilbertBasis] using (TauCeti.hermiteHilbertBasis ℂ).hasSum_repr ψ
  have hmap := (groupAverageOp (phaseRotZMod m) A).hasSum hhas
  simp_rw [map_smul, hbasis, smul_zero] at hmap
  exact hmap.unique hasSum_zero

/-- Combined `ℤ₂ₘ` (including Gaussian `ℤ₄` at `m = 2`) finite-group dynamical decoupling theorem:
any bounded anti-Hermitian generator `A : CVHilbert →L[ℂ] CVHilbert` with zero `phaseRotZMod m`
group average yields trace-norm convergence `‖ℰ_N(σ) - σ‖₁ → 0` for every trace-class `σ`. -/
theorem tendsto_finiteGroup_phaseRotZMod_dd_id (m : ℕ) [NeZero m]
    (e : Fin (Fintype.card (Multiplicative (ZMod (2 * m)))) ≃ Multiplicative (ZMod (2 * m)))
    {A : CVHilbert →L[ℂ] CVHilbert} (hA : ContinuousLinearMap.adjoint A = -A)
    (havg : groupAverageOp (phaseRotZMod m) A = 0) (τ : ℝ) (σ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦ TauCeti.unitaryConjCLM
        ((ddCycleOp (phaseRotZMod m) e A
          ((τ / ((N : ℝ) * (Fintype.card (Multiplicative (ZMod (2 * m))) : ℝ)) : ℝ) : ℂ)) ^ N)
        σ) atTop (𝓝 σ) :=
  tendsto_unitaryConjCLM_ddCycleOp_pow_apply_of_groupAverage_zero
    (phaseRotZMod m) e hA havg τ σ

end CombinedGroupSummary

end Papers.arxiv_2307_02059
