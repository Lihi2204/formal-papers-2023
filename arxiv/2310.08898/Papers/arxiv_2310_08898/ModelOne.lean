module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengsheng Liu, Caishi Wang, Jijun Zhao,
   "Stationary Measures of Space-Inhomogeneous Three-State Quantum Walks on Line: Revisited",
   arXiv:2310.08898 (v1), https://arxiv.org/abs/2310.08898v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08898.SingleDefect

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Model I: Space-Inhomogeneous Generalized Grover Walk

Formalizes Section 1 and Section 3.1 of Liu, Wang, and Zhao (`arXiv:2310.08898v1`): the
generalized Grover coin matrix $G^{(\phi)}$, unitarity of $G^{(\phi)}$ and specialization
$G^{(0)} = G$, the three-state Wójcik walk specialization,
Proposition 3.1 for the homogeneous walk $\mathcal{U}_{G^{(\phi)}}$, and the
repaired Theorem 3.2 together with its homogeneous limit at $\theta = 0$ for
the inhomogeneous walk $\mathcal{U}_{\mathfrak{U}^{(\phi)}}$.

## Main declarations

- `Papers.arxiv_2310_08898.defectPhase`, `defectFactor`: the point phase defect $v_x$ and
  phase factor $e^{i v_x}$.
- `Papers.arxiv_2310_08898.generalizedGroverMatrix`, `generalizedGroverUnit`, `groverMatrix`,
  `wojcikCoin`: the generalized Grover matrix $G^{(\phi)}$, standard Grover
  matrix $G$, and three-state Wójcik coin family.
- `Papers.arxiv_2310_08898.modelOneCoin`, `modelOneWalk`: the inhomogeneous coin family
  $\mathfrak{U}^{(\phi)} = \{e^{i v_x} G^{(\phi)} \mid x \in \mathbb{Z}\}$ and localized walk.
- `Papers.arxiv_2310_08898.generalizedGrover_lem22_params`, `prop_3_1_via_lemma_2_2`, `prop_3_1`,
  `prop_3_1_measure`: stationary measure formula `(3.2)` for the homogeneous walk
  $\mathcal{U}_{G^{(\phi)}}$.
- `Papers.arxiv_2310_08898.modelOneStationaryDensity`, `thr_3_2`, `thr_3_2_measure`,
  `thr_3_2_homogeneous_limit`: repaired stationary measure theorem for the inhomogeneous walk
  $\mathcal{U}_{\mathfrak{U}^{(\phi)}}$.

## Source correspondence

- `\label{eq-1-1}`, `\label{rem-3-1}`: `groverMatrix`, `generalizedGroverMatrix_zero`,
  `wojcikCoin`, `modelOneCoin_zero_eq_wojcikCoin`.
- `\label{eq-3-1}`: `defectPhase`, `defectFactor`, `generalizedGroverMatrix`, `modelOneCoin`,
  `modelOneWalk`.
- `\label{prop-3-1}`, `\label{eq-3-2}`: `generalizedGrover_lem22_params`, `prop31Measure`,
  `prop_3_1_via_lemma_2_2`, `prop_3_1`, `prop_3_1_measure`.
- `\label{thr-3-2}`, `\label{eq-3-3}`: `modelOneStationaryDensity`, `thr_3_2`, `thr_3_2_measure`,
  `thr_3_2_homogeneous_limit`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_08898/Counterexamples.lean`:
in `\label{thr-3-2}`, the spectral parameter $e^{i\tau} = -C / a_{13}$ is the reduced-matrix
eigenvalue of $\widetilde{\mathcal{U}_{G^{(\phi)}}}$ rather than an eigenvalue of the $3 \times 3$
matrix $G^{(\phi)}$, and the defect at $x = 0$ induces reflected/transmitted amplitude mixing
for $|x| \ge 1$ and modifies the central site weight at $x = 0$ when $\theta \in (0, 1)$.
-/

public section

namespace Papers.arxiv_2310_08898

open scoped BigOperators ENNReal Matrix

/-- The point phase defect $v_x$ equal to $2\pi\theta$ at $x = 0$ and $0$ for $x \ne 0$
(Section 3.1, lines 302–311). -/
noncomputable def defectPhase (θ : ℝ) (x : ℤ) : ℝ :=
  if x = 0 then 2 * Real.pi * θ else 0

@[simp]
theorem defectPhase_zero (θ : ℝ) : defectPhase θ 0 = 2 * Real.pi * θ := by
  simp [defectPhase]

theorem defectPhase_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) : defectPhase θ x = 0 := by
  simp [defectPhase, hx]

/-- The unit-modulus defect phase factor $e^{i v_x}$ (Section 3.1, line 301). -/
noncomputable def defectFactor (θ : ℝ) (x : ℤ) : ℂ :=
  Complex.exp (Complex.I * (defectPhase θ x : ℂ))

theorem defectFactor_def (θ : ℝ) (x : ℤ) :
    defectFactor θ x = Complex.exp (Complex.I * (defectPhase θ x : ℂ)) := by rfl

theorem defectFactor_zero (θ : ℝ) :
    defectFactor θ 0 = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  simp [defectFactor]

theorem defectFactor_norm (θ : ℝ) (x : ℤ) : ‖defectFactor θ x‖ = 1 := by
  rw [defectFactor, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem defectFactor_of_ne_zero (θ : ℝ) {x : ℤ} (hx : x ≠ 0) : defectFactor θ x = 1 := by
  simp [defectFactor, defectPhase, hx]

@[simp]
theorem defectFactor_zero_param (x : ℤ) : defectFactor 0 x = 1 := by
  simp [defectFactor, defectPhase]

/-- For $\theta \in (0, 1)$, the central defect factor $\eta = e^{2\pi i \theta}$ satisfies
$\eta \ne 1$. -/
theorem defectFactor_at_zero_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    defectFactor θ 0 ≠ 1 := by
  intro h1
  simp only [defectFactor, defectPhase, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat] at h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hθn : (θ : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hI
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    apply mul_left_cancel₀ hpi
    linear_combination hn
  have hθr : θ = (n : ℝ) := Complex.ofReal_inj.mp hθn
  have hn0 : (0 : ℝ) < (n : ℝ) := hθr ▸ hθ.1
  have hn1 : (n : ℝ) < 1 := hθr ▸ hθ.2
  have hn_pos : (0 : ℤ) < n := Int.cast_pos.mp hn0
  have hn_lt : n < 1 := by exact_mod_cast hn1
  omega

private theorem exp_neg_I_mul_ofReal (ϕ : ℝ) :
    Complex.exp (-Complex.I * (ϕ : ℂ)) = (Real.cos ϕ : ℂ) - Complex.I * (Real.sin ϕ : ℂ) := by
  have heq : -Complex.I * (ϕ : ℂ) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem norm_exp_neg_I_mul_ofReal (ϕ : ℝ) :
    ‖Complex.exp (-Complex.I * (ϕ : ℂ))‖ = 1 := by
  have heq : -Complex.I * (ϕ : ℂ) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- The generalized Grover coin matrix $G^{(\phi)}$. -/
noncomputable def generalizedGroverMatrix (ϕ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := (Real.cos ϕ : ℂ)
  let s : ℂ := (Real.sin ϕ : ℂ)
  (1 / 3 : ℂ) • Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -c
    | 0, 1 => 2 * c
    | 0, 2 => 2 * c - 3 * Complex.I * s
    | 1, 0 => 2 * c
    | 1, 1 => -c - 3 * Complex.I * s
    | 1, 2 => 2 * c
    | 2, 0 => 2 * c - 3 * Complex.I * s
    | 2, 1 => 2 * c
    | 2, 2 => -c

@[simp]
theorem generalizedGroverMatrix_00 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 0 0 = (1 / 3 : ℂ) * -(Real.cos ϕ : ℂ) := by rfl

@[simp]
theorem generalizedGroverMatrix_01 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 0 1 = (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_02 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 0 2 =
      (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ) - 3 * Complex.I * (Real.sin ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_10 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 1 0 = (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_11 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 1 1 =
      (1 / 3 : ℂ) * (-(Real.cos ϕ : ℂ) - 3 * Complex.I * (Real.sin ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_12 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 1 2 = (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_20 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 2 0 =
      (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ) - 3 * Complex.I * (Real.sin ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_21 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 2 1 = (1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ)) := by rfl

@[simp]
theorem generalizedGroverMatrix_22 (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 2 2 = (1 / 3 : ℂ) * -(Real.cos ϕ : ℂ) := by rfl

/-- The standard $3 \times 3$ Grover coin matrix $G = G^{(0)}$. -/
noncomputable def groverMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  generalizedGroverMatrix 0

@[simp]
theorem generalizedGroverMatrix_zero : generalizedGroverMatrix 0 = groverMatrix := by rfl

/-- Explicit entries of the standard Grover matrix $G$. -/
theorem groverMatrix_apply (i j : Fin 3) :
    groverMatrix i j = if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [groverMatrix] <;> norm_num

/-- Unitarity of the generalized Grover matrix $G^{(\phi)}$ for all $\phi \in \mathbb{R}$. -/
theorem generalizedGroverMatrix_isUnitary (ϕ : ℝ) :
    generalizedGroverMatrix ϕ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Unitary.mem_iff]
  have htrig : (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϕ
  have hstar_mul : star (generalizedGroverMatrix ϕ) * generalizedGroverMatrix ϕ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.mul_apply, Matrix.star_apply,
        Fin.sum_univ_three, Complex.conj_ofReal, map_ofNat]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]; linear_combination htrig
  have hmul_star : generalizedGroverMatrix ϕ * star (generalizedGroverMatrix ϕ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.mul_apply, Matrix.star_apply,
        Fin.sum_univ_three, Complex.conj_ofReal, map_ofNat]
    all_goals ring_nf
    all_goals rw [Complex.I_sq]; linear_combination htrig
  exact ⟨hstar_mul, hmul_star⟩

/-- The generalized Grover matrix $G^{(\phi)}$ packaged as an element of `Matrix.unitaryGroup`. -/
noncomputable def generalizedGroverUnit (ϕ : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨generalizedGroverMatrix ϕ, generalizedGroverMatrix_isUnitary ϕ⟩

@[simp]
theorem generalizedGroverUnit_coe (ϕ : ℝ) :
    (generalizedGroverUnit ϕ).1 = generalizedGroverMatrix ϕ := by rfl

/-- The Model I coin family $\mathfrak{U}^{(\phi)} = \{e^{i v_x} G^{(\phi)} \mid x \in \mathbb{Z}\}$
(Section 3.1, line 323). -/
noncomputable def modelOneCoin (θ ϕ : ℝ) : CoinFamily :=
  fun x ↦ phaseMulUnitary (defectFactor θ x) (defectFactor_norm θ x) (generalizedGroverUnit ϕ)

@[simp]
theorem modelOneCoin_apply (θ ϕ : ℝ) (x : ℤ) :
    (modelOneCoin θ ϕ x).1 = defectFactor θ x • generalizedGroverMatrix ϕ := by
  rw [modelOneCoin, phaseMulUnitary_coe, generalizedGroverUnit_coe]

/-- The three-state Wójcik walk coin family $U_x = e^{i v_x} G$ (Section 1, lines 77–95). -/
noncomputable def wojcikCoin (θ : ℝ) : CoinFamily :=
  fun x ↦ phaseMulUnitary (defectFactor θ x) (defectFactor_norm θ x) (generalizedGroverUnit 0)

/-- **Remark 3.1**: at $\phi = 0$, the Model I coin family specializes to the
three-state Wójcik walk coin family. -/
@[simp]
theorem modelOneCoin_zero_eq_wojcikCoin (θ : ℝ) :
    modelOneCoin θ 0 = wojcikCoin θ := by rfl

/-- Canonical localized `ThreeStateWalk` instance for Model I initialized at `(0, 0)`. -/
noncomputable def modelOneWalk (θ ϕ : ℝ) : ThreeStateWalk :=
  mkLocalizedWalk (modelOneCoin θ ϕ) 0 0

theorem modelOneCoin_eq_pointDefectCoin (θ ϕ : ℝ) :
    modelOneCoin θ ϕ =
      pointDefectCoin (generalizedGroverUnit ϕ) (defectFactor θ 0) (defectFactor_norm θ 0) := by
  ext x i j
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [pointDefectCoin_of_ne_zero _ _ _ hx, modelOneCoin_apply, defectFactor_of_ne_zero θ hx,
      one_smul, generalizedGroverUnit_coe]

private theorem ne_zero_of_re_ne_zero {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun hz ↦ h (by rw [hz, Complex.zero_re])

/-- When $\cos\phi \ne 0$, all nine entries of $G^{(\phi)}$ are nonzero. -/
theorem generalizedGrover_entries_ne_zero {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) (i j : Fin 3) :
    generalizedGroverMatrix ϕ i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    refine ne_zero_of_re_ne_zero ?_ <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hcos]

theorem generalizedGrover_sym (ϕ : ℝ) :
    IsSymmetricCentrosymmetric (generalizedGroverMatrix ϕ) := by
  rw [isSymmetricCentrosymmetric_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem generalizedGrover_reducedA (ϕ : ℝ) :
    generalizedGroverMatrix ϕ 0 0 - generalizedGroverMatrix ϕ 0 2 =
      -Complex.exp (-Complex.I * (ϕ : ℂ)) := by
  rw [exp_neg_I_mul_ofReal]
  simp only [generalizedGroverMatrix_00, generalizedGroverMatrix_02]
  ring

theorem generalizedGrover_reducedA_norm (ϕ : ℝ) :
    ‖generalizedGroverMatrix ϕ 0 0 - generalizedGroverMatrix ϕ 0 2‖ = 1 := by
  rw [generalizedGrover_reducedA, norm_neg, norm_exp_neg_I_mul_ofReal]

theorem generalizedGrover_entry11_norm_lt_one {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) :
    ‖generalizedGroverMatrix ϕ 1 1‖ < 1 := by
  have hnsq : Complex.normSq (generalizedGroverMatrix ϕ 1 1) =
      (1 / 9 : ℝ) * ((Real.cos ϕ) ^ 2 + 9 * (Real.sin ϕ) ^ 2) := by
    simp only [generalizedGroverMatrix_11, Complex.normSq_mul, Complex.normSq_div,
      Complex.normSq_one, Complex.normSq_ofNat]
    have hsub : Complex.normSq (-(Real.cos ϕ : ℂ) - 3 * Complex.I * (Real.sin ϕ : ℂ)) =
        (Real.cos ϕ) ^ 2 + 9 * (Real.sin ϕ) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.sub_im, Complex.neg_im, Complex.mul_im]
      ring
    rw [hsub]
    ring
  have hcos_pos : 0 < (Real.cos ϕ) ^ 2 := sq_pos_of_ne_zero hcos
  have htrig : (Real.cos ϕ) ^ 2 + (Real.sin ϕ) ^ 2 = 1 := Real.cos_sq_add_sin_sq ϕ
  have hlt : Complex.normSq (generalizedGroverMatrix ϕ 1 1) < 1 := by
    rw [hnsq]
    linarith
  rw [Complex.normSq_eq_norm_sq] at hlt
  nlinarith [norm_nonneg (generalizedGroverMatrix ϕ 1 1)]

theorem generalizedGrover_spectralParam_norm {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) :
    ‖-minorC (generalizedGroverMatrix ϕ) / generalizedGroverMatrix ϕ 0 2‖ = 1 := by
  have h02 : generalizedGroverMatrix ϕ 0 2 ≠ 0 := generalizedGrover_entries_ne_zero hcos 0 2
  have hC : -minorC (generalizedGroverMatrix ϕ) =
      -(1 / 3 : ℂ) * (2 * (Real.cos ϕ : ℂ) ^ 2 + 3 * (Real.sin ϕ : ℂ) ^ 2 +
        Complex.I * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ)) := by
    rw [minorC_def]
    simp only [generalizedGroverMatrix_01, generalizedGroverMatrix_12,
      generalizedGroverMatrix_02, generalizedGroverMatrix_11]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnum_nsq : Complex.normSq (-minorC (generalizedGroverMatrix ϕ)) =
      Complex.normSq (generalizedGroverMatrix ϕ 0 2) := by
    rw [hC, generalizedGroverMatrix_02]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_div, Complex.normSq_one,
      Complex.normSq_ofNat]
    congr 1
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.add_im, Complex.mul_im, Complex.sub_im, sq]
    have htrigr : Real.cos ϕ * Real.cos ϕ + Real.sin ϕ * Real.sin ϕ = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq ϕ
    linear_combination (4 * (Real.cos ϕ * Real.cos ϕ) + 9 * (Real.sin ϕ * Real.sin ϕ)) * htrigr
  have h02_nsq : Complex.normSq (generalizedGroverMatrix ϕ 0 2) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h02)
  have hnsq_div :
      Complex.normSq (-minorC (generalizedGroverMatrix ϕ) / generalizedGroverMatrix ϕ 0 2) = 1 := by
    rw [Complex.normSq_div, hnum_nsq, div_self h02_nsq]
  rw [Complex.normSq_eq_norm_sq] at hnsq_div
  nlinarith [norm_nonneg (-minorC (generalizedGroverMatrix ϕ) / generalizedGroverMatrix ϕ 0 2)]

theorem generalizedGrover_k_normSq {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) :
    Complex.normSq (generalizedGroverMatrix ϕ 0 2 / generalizedGroverMatrix ϕ 0 1) =
      1 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2 := by
  have hc : (Real.cos ϕ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hk : generalizedGroverMatrix ϕ 0 2 / generalizedGroverMatrix ϕ 0 1 =
      1 - (3 / 2 : ℂ) * (Real.tan ϕ : ℂ) * Complex.I := by
    simp only [generalizedGroverMatrix_02, generalizedGroverMatrix_01,
      Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hc]
  rw [hk, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

/-- Reduced-matrix parameter identities
$B/a_{11} = E/a_{33} = \tilde{a}_1 = \tilde{a}_2 = e^{-i\phi}$ in the proof of Proposition 3.1
(`\label{prop-3-1}`, line 352). -/
theorem generalizedGrover_lem22_params {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) :
    let G := generalizedGroverMatrix ϕ
    let lam := Complex.exp (-Complex.I * (ϕ : ℂ))
    minorB G / G 0 0 = lam ∧
      minorE G / G 2 2 = lam ∧
      reducedA1_lem22 G = lam ∧
      reducedA2_lem22 G = lam := by
  dsimp only
  have hc : (Real.cos ϕ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [exp_neg_I_mul_ofReal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minorB_def]
    simp only [generalizedGroverMatrix_00, generalizedGroverMatrix_11,
      generalizedGroverMatrix_01, generalizedGroverMatrix_10]
    field_simp
    ring
  · rw [minorE_def]
    simp only [generalizedGroverMatrix_11, generalizedGroverMatrix_22,
      generalizedGroverMatrix_12, generalizedGroverMatrix_21]
    field_simp
    ring
  · rw [reducedA1_lem22_def]
    simp only [generalizedGroverMatrix_02, generalizedGroverMatrix_00,
      generalizedGroverMatrix_12, generalizedGroverMatrix_10]
    field_simp
    ring
  · rw [reducedA2_lem22_def]
    simp only [generalizedGroverMatrix_20, generalizedGroverMatrix_10,
      generalizedGroverMatrix_22, generalizedGroverMatrix_12]
    field_simp
    ring

/-- Eigenvector used in Proposition 3.1 adapted to the shift convention of
`(2.3)`: $\Psi(x) = (\varphi(x-1),\, \frac{1}{2}(\varphi(x) + \varphi(x-1)),\, \varphi(x))^T$. -/
noncomputable def prop31Eigenvec (φ : ℤ → ℂ) : ConfigSpace :=
  fun x ↦ mkState (φ (x - 1)) ((1 / 2 : ℂ) * (φ x + φ (x - 1))) (φ x)

@[simp]
theorem prop31Eigenvec_apply (φ : ℤ → ℂ) (x : ℤ) :
    prop31Eigenvec φ x = mkState (φ (x - 1)) ((1 / 2 : ℂ) * (φ x + φ (x - 1))) (φ x) := by rfl

/-- Stationary measure formula `(3.2)` of Proposition 3.1. -/
noncomputable def prop31Measure (φ : ℤ → ℂ) : ℤ → ℝ :=
  fun x ↦ (5 / 4 : ℝ) * (‖φ x‖ ^ 2 + ‖φ (x - 1)‖ ^ 2) +
    (1 / 2 : ℝ) * (φ x * star (φ (x - 1))).re

@[simp]
theorem prop31Measure_apply (φ : ℤ → ℂ) (x : ℤ) :
    prop31Measure φ x = (5 / 4 : ℝ) * (‖φ x‖ ^ 2 + ‖φ (x - 1)‖ ^ 2) +
      (1 / 2 : ℝ) * (φ x * star (φ (x - 1))).re := by rfl

/-- When $\cos\phi \ne 0$, the Lemma 2.2 ansatz `eigenvecLem22Walk` for $G^{(\phi)}$ and
$\lambda = e^{-i\phi}$ simplifies to `prop31Eigenvec φ` (lines 358–367). -/
theorem prop31Eigenvec_eq_eigenvecLem22Walk {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) (φ : ℤ → ℂ) :
    eigenvecLem22Walk (generalizedGroverMatrix ϕ) (Complex.exp (-Complex.I * (ϕ : ℂ))) φ =
      prop31Eigenvec φ := by
  have hc : (Real.cos ϕ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hparams := generalizedGrover_lem22_params hcos
  have hlam0 : Complex.exp (-Complex.I * (ϕ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  ext x : 1
  rw [eigenvecLem22Walk_apply, hparams.2.2.2, inv_mul_cancel₀ hlam0, one_mul, prop31Eigenvec_apply,
    mkState_eq_iff]
  refine ⟨rfl, ?_, rfl⟩
  simp only [generalizedGroverMatrix_22, generalizedGroverMatrix_21, generalizedGroverMatrix_12,
    generalizedGroverMatrix_10]
  field_simp
  ring

private theorem positionDensity_prop31Eigenvec (φ : ℤ → ℂ) :
    positionDensity (prop31Eigenvec φ) = prop31Measure φ := by
  ext x
  simp only [positionDensity_apply, prop31Eigenvec_apply, mkState_norm_sq, prop31Measure_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_one,
    Complex.normSq_ofNat, Complex.normSq_add, RCLike.star_def]
  ring

/-- **Proposition 3.1 via Lemma 2.2** (`\label{prop-3-1}`, lines 350–378): when $\cos\phi \ne 0$
and $\varphi \ne 0$, applying `lemma_2_2_walkStep` to $G^{(\phi)}$ with $\lambda = e^{-i\phi}$
yields stationarity and nontriviality of `prop31Measure φ`. -/
theorem prop_3_1_via_lemma_2_2 {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) {φ : ℤ → ℂ} (hφ : φ ≠ 0) :
    prop31Measure φ ∈ StationaryDensities (fun _ : ℤ ↦ generalizedGroverUnit ϕ) ∧
      ∃ x : ℤ, 0 < prop31Measure φ x := by
  have hparams := generalizedGrover_lem22_params hcos
  have hnorm : ‖Complex.exp (-Complex.I * (ϕ : ℂ))‖ = 1 := norm_exp_neg_I_mul_ofReal ϕ
  have hsq : Complex.exp (-Complex.I * (ϕ : ℂ)) ^ 2 =
      reducedA1_lem22 (generalizedGroverMatrix ϕ) *
        reducedA2_lem22 (generalizedGroverMatrix ϕ) := by
    rw [hparams.2.2.1, hparams.2.2.2, sq]
  have hlem := lemma_2_2_walkStep (generalizedGroverUnit ϕ) (generalizedGrover_entries_ne_zero hcos)
    (Complex.exp (-Complex.I * (ϕ : ℂ))) hφ hparams.1.symm hparams.2.1.symm hnorm hsq
  rw [generalizedGroverUnit_coe, prop31Eigenvec_eq_eigenvecLem22Walk hcos φ,
    positionDensity_prop31Eigenvec φ] at hlem
  exact ⟨hlem.2.1, hlem.2.2⟩

/-- Direct eigenvector equation for `prop31Eigenvec φ` valid for all $\phi \in \mathbb{R}$
(including $\cos\phi = 0$). -/
theorem prop31_eigenvector (ϕ : ℝ) (φ : ℤ → ℂ) :
    walkStep (fun _ : ℤ ↦ generalizedGroverUnit ϕ) (prop31Eigenvec φ) =
      Complex.exp (-Complex.I * (ϕ : ℂ)) • prop31Eigenvec φ := by
  ext x : 1
  rw [walkStep_apply_coords, Pi.smul_apply]
  simp only [prop31Eigenvec_apply]
  rw [smul_mkState, exp_neg_I_mul_ofReal, mkState_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [applyMat_apply, Fin.sum_univ_three,
      mkState_apply_zero, mkState_apply_one, mkState_apply_two, generalizedGroverUnit_coe,
      generalizedGroverMatrix_00, generalizedGroverMatrix_01, generalizedGroverMatrix_02]
    ring
  · simp only [applyMat_apply, Fin.sum_univ_three,
      mkState_apply_zero, mkState_apply_one, mkState_apply_two, generalizedGroverUnit_coe,
      generalizedGroverMatrix_10, generalizedGroverMatrix_11, generalizedGroverMatrix_12]
    ring
  · simp only [applyMat_apply, Fin.sum_univ_three,
      mkState_apply_zero, mkState_apply_one, mkState_apply_two, generalizedGroverUnit_coe,
      generalizedGroverMatrix_20, generalizedGroverMatrix_21, generalizedGroverMatrix_22,
      add_sub_cancel_right]
    ring

/-- **Proposition 3.1**: for any $\phi \in \mathbb{R}$ and any nonzero
$\varphi \colon \mathbb{Z} \to \mathbb{C}$, the function `prop31Measure φ` is a
nontrivial stationary density of the homogeneous walk $\mathcal{U}_{G^{(\phi)}}$. -/
theorem prop_3_1 (ϕ : ℝ) {φ : ℤ → ℂ} (hφ : φ ≠ 0) :
    prop31Measure φ ∈ StationaryDensities (fun _ : ℤ ↦ generalizedGroverUnit ϕ) ∧
      ∃ x : ℤ, 0 < prop31Measure φ x := by
  have hnorm : ‖Complex.exp (-Complex.I * (ϕ : ℂ))‖ = 1 := norm_exp_neg_I_mul_ofReal ϕ
  have hdens := positionDensity_prop31Eigenvec φ
  refine ⟨?_, ?_⟩
  · rw [← hdens]
    exact eigenvector_mem_stationaryDensities _ _ _ hnorm (prop31_eigenvector ϕ φ)
  · obtain ⟨x, hx⟩ : ∃ x : ℤ, φ x ≠ 0 := Function.ne_iff.mp hφ
    refine ⟨x, ?_⟩
    rw [← hdens, positionDensity_apply, stateSpace_norm_sq]
    have h0 : 0 < ‖prop31Eigenvec φ x 2‖ ^ 2 := by
      simpa [prop31Eigenvec_apply] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    linarith [sq_nonneg ‖prop31Eigenvec φ x 0‖, sq_nonneg ‖prop31Eigenvec φ x 1‖]

/-- Measure-level formulation of Proposition 3.1 in `StationaryMeasures`. -/
theorem prop_3_1_measure (ϕ : ℝ) {φ : ℤ → ℂ} (hφ : φ ≠ 0) :
    (MeasureTheory.Measure.sum fun x : ℤ ↦
      ENNReal.ofReal (prop31Measure φ x) • MeasureTheory.Measure.dirac x) ∈
      StationaryMeasures (fun _ : ℤ ↦ generalizedGroverUnit ϕ) := by
  have hnonneg : ∀ x : ℤ, 0 ≤ prop31Measure φ x := by
    intro x
    rw [← positionDensity_prop31Eigenvec]
    exact positionDensity_nonneg _ x
  exact (stationaryMeasures_iff _ hnonneg).mp (prop_3_1 ϕ hφ).1

/-- Repaired stationary measure of Theorem 3.2 for the space-inhomogeneous
walk $\mathcal{U}_{\mathfrak{U}^{(\phi)}}$. -/
noncomputable def modelOneStationaryDensity (θ ϕ : ℝ) (φ₁ φ₃ : ℂ) : ℤ → ℝ :=
  let G := generalizedGroverMatrix ϕ
  let η := defectFactor θ 0
  let lam₀ := -minorC G / G 0 2
  let β := (G 0 0 - G 0 2) / lam₀
  let denom := lam₀ - η * G 1 1
  let y₀ := η * G 1 0 / denom * (φ₁ + φ₃)
  let u₁ := η * β * φ₁ + η * (1 - η) * G 0 2 / denom * (φ₁ + φ₃)
  let w₁ := β⁻¹ * φ₃
  let uₘ₁ := β⁻¹ * φ₁
  let wₘ₁ := η * β * φ₃ + η * (1 - η) * G 0 2 / denom * (φ₁ + φ₃)
  let c₁ := 2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2
  let c₂ := 2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2
  fun x ↦
    if x = 0 then
      ‖φ₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖φ₃‖ ^ 2
    else if 1 ≤ x then
      c₁ * (‖u₁‖ ^ 2 + ‖w₁‖ ^ 2) + c₂ * (β ^ (2 * (x - 1)) * u₁ * star w₁).re
    else
      c₁ * (‖uₘ₁‖ ^ 2 + ‖wₘ₁‖ ^ 2) + c₂ * (β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁).re

@[simp]
theorem modelOneStationaryDensity_zero (θ ϕ : ℝ) (φ₁ φ₃ : ℂ) :
    modelOneStationaryDensity θ ϕ φ₁ φ₃ 0 =
      let G := generalizedGroverMatrix ϕ
      let η := defectFactor θ 0
      let lam₀ := -minorC G / G 0 2
      ‖φ₁‖ ^ 2 + ‖η * G 1 0 / (lam₀ - η * G 1 1) * (φ₁ + φ₃)‖ ^ 2 + ‖φ₃‖ ^ 2 := by
  simp [modelOneStationaryDensity]

theorem modelOneStationaryDensity_of_one_le (θ ϕ : ℝ) (φ₁ φ₃ : ℂ) {x : ℤ} (hx : 1 ≤ x) :
    modelOneStationaryDensity θ ϕ φ₁ φ₃ x =
      let G := generalizedGroverMatrix ϕ
      let η := defectFactor θ 0
      let lam₀ := -minorC G / G 0 2
      let β := (G 0 0 - G 0 2) / lam₀
      let denom := lam₀ - η * G 1 1
      let u₁ := η * β * φ₁ + η * (1 - η) * G 0 2 / denom * (φ₁ + φ₃)
      let w₁ := β⁻¹ * φ₃
      (2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2) * (‖u₁‖ ^ 2 + ‖w₁‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2) * (β ^ (2 * (x - 1)) * u₁ * star w₁).re := by
  have hx0 : x ≠ 0 := by omega
  simp [modelOneStationaryDensity, hx0, hx]

theorem modelOneStationaryDensity_of_le_neg_one (θ ϕ : ℝ) (φ₁ φ₃ : ℂ) {x : ℤ} (hx : x ≤ -1) :
    modelOneStationaryDensity θ ϕ φ₁ φ₃ x =
      let G := generalizedGroverMatrix ϕ
      let η := defectFactor θ 0
      let lam₀ := -minorC G / G 0 2
      let β := (G 0 0 - G 0 2) / lam₀
      let denom := lam₀ - η * G 1 1
      let uₘ₁ := β⁻¹ * φ₁
      let wₘ₁ := η * β * φ₃ + η * (1 - η) * G 0 2 / denom * (φ₁ + φ₃)
      (2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2) * (‖uₘ₁‖ ^ 2 + ‖wₘ₁‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2) * (β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁).re := by
  have hx0 : x ≠ 0 := by omega
  have hxn : ¬(1 ≤ x) := by omega
  simp [modelOneStationaryDensity, hx0, hxn]

/-- **Theorem 3.2 (repaired)**: for any $\theta \in \mathbb{R}$, any
$\phi \in \mathbb{R}$ with $\cos\phi \ne 0$, and $\varphi_1, \varphi_3 \in \mathbb{C}$ with
$|\varphi_1| + |\varphi_3| > 0$, `modelOneStationaryDensity θ ϕ φ₁ φ₃` is a nontrivial stationary
density of $\mathcal{U}_{\mathfrak{U}^{(\phi)}}$ associated with the reduced-matrix eigenvalue
$e^{i\tau} = -C / a_{13}$. -/
theorem thr_3_2 (θ : ℝ) {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) {φ₁ φ₃ : ℂ} (hφ : 0 < ‖φ₁‖ + ‖φ₃‖) :
    modelOneStationaryDensity θ ϕ φ₁ φ₃ ∈ StationaryDensities (modelOneCoin θ ϕ) ∧
      0 < modelOneStationaryDensity θ ϕ φ₁ φ₃ 0 := by
  have hsd := single_defect_stationaryDensity (generalizedGroverUnit ϕ)
    (generalizedGrover_entries_ne_zero hcos) (generalizedGrover_sym ϕ)
    (generalizedGrover_entry11_norm_lt_one hcos) (generalizedGrover_spectralParam_norm hcos)
    (generalizedGrover_reducedA_norm ϕ) (defectFactor θ 0) (defectFactor_norm θ 0) φ₁ φ₃
  rw [generalizedGroverUnit_coe] at hsd
  have hk := generalizedGrover_k_normSq hcos
  have hc₁ : 1 + Complex.normSq (generalizedGroverMatrix ϕ 0 2 / generalizedGroverMatrix ϕ 0 1) =
      2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2 := by
    rw [hk]; ring
  have hc₂ : 2 * Complex.normSq (generalizedGroverMatrix ϕ 0 2 / generalizedGroverMatrix ϕ 0 1) =
      2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2 := by
    rw [hk]; ring
  rw [modelOneCoin_eq_pointDefectCoin]
  refine ⟨?_, ?_⟩
  · convert hsd using 1
    ext x
    dsimp only [modelOneStationaryDensity]
    split_ifs with hx0 hx1
    · rfl
    · rw [hc₁, hc₂]
    · rw [hc₁, hc₂]
  · rw [modelOneStationaryDensity_zero]
    have hpos : 0 < ‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2 := by
      rcases lt_or_ge 0 ‖φ₁‖ with h1 | h1
      · linarith [sq_pos_of_pos h1, sq_nonneg ‖φ₃‖]
      · have h3 : 0 < ‖φ₃‖ := by linarith
        linarith [sq_pos_of_pos h3, sq_nonneg ‖φ₁‖]
    dsimp only
    linarith [sq_nonneg ‖defectFactor θ 0 * generalizedGroverMatrix ϕ 1 0 /
      (-minorC (generalizedGroverMatrix ϕ) / generalizedGroverMatrix ϕ 0 2 -
        defectFactor θ 0 * generalizedGroverMatrix ϕ 1 1) * (φ₁ + φ₃)‖]

/-- Measure-level formulation of repaired Theorem 3.2 in
`StationaryMeasures`. -/
theorem thr_3_2_measure (θ : ℝ) {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) {φ₁ φ₃ : ℂ}
    (hφ : 0 < ‖φ₁‖ + ‖φ₃‖) :
    (MeasureTheory.Measure.sum fun x : ℤ ↦
      ENNReal.ofReal (modelOneStationaryDensity θ ϕ φ₁ φ₃ x) • MeasureTheory.Measure.dirac x) ∈
      StationaryMeasures (modelOneCoin θ ϕ) := by
  obtain ⟨hstat, _⟩ := thr_3_2 θ hcos hφ
  obtain ⟨Ψ, hΨ, _⟩ := (mem_stationaryDensities_iff _ _).mp hstat
  have hnonneg : ∀ x : ℤ, 0 ≤ modelOneStationaryDensity θ ϕ φ₁ φ₃ x := by
    intro x
    rw [← hΨ]
    exact positionDensity_nonneg Ψ x
  exact (stationaryMeasures_iff _ hnonneg).mp hstat

/-- In the defect-free limit $\theta = 0$ ($\eta = 1$), `modelOneStationaryDensity 0 ϕ φ₁ φ₃`
simplifies uniformly on all of $\mathbb{Z}$ to the homogeneous formula corresponding to `(3.3)`. -/
theorem thr_3_2_homogeneous_limit {ϕ : ℝ} (hcos : Real.cos ϕ ≠ 0) (φ₁ φ₃ : ℂ) (x : ℤ) :
    let G := generalizedGroverMatrix ϕ
    let β := (G 0 0 - G 0 2) / (-minorC G / G 0 2)
    modelOneStationaryDensity 0 ϕ φ₁ φ₃ x =
      (2 + (9 / 4 : ℝ) * (Real.tan ϕ) ^ 2) * (‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan ϕ) ^ 2) * (β ^ (2 * x) * φ₁ * star φ₃).re := by
  dsimp only
  set G := generalizedGroverMatrix ϕ
  set lam₀ : ℂ := -minorC G / G 0 2
  set β : ℂ := (G 0 0 - G 0 2) / lam₀
  have hlam_norm : ‖lam₀‖ = 1 := generalizedGrover_spectralParam_norm hcos
  have hã_norm : ‖G 0 0 - G 0 2‖ = 1 := generalizedGrover_reducedA_norm ϕ
  have hβ_norm : ‖β‖ = 1 := by rw [norm_div, hã_norm, hlam_norm, div_one]
  have hβ0 : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hβ_norm; norm_num at hβ_norm
  have hβ_star : star β = β⁻¹ := by
    have hmul : β * star β = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ_norm, one_pow,
        Complex.ofReal_one]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [modelOneStationaryDensity_of_le_neg_one 0 ϕ φ₁ φ₃ (by omega)]
    dsimp only [G, lam₀, β]
    simp only [defectFactor_zero_param, sub_self, mul_zero, zero_mul, zero_div, add_zero, one_mul]
    have hn1 : ‖β⁻¹ * φ₁‖ ^ 2 = ‖φ₁‖ ^ 2 := by rw [norm_mul, norm_inv, hβ_norm, inv_one, one_mul]
    have hn2 : ‖β * φ₃‖ ^ 2 = ‖φ₃‖ ^ 2 := by rw [norm_mul, hβ_norm, one_mul]
    have hcr : β ^ (2 * (x + 1)) * (β⁻¹ * φ₁) * star (β * φ₃) = β ^ (2 * x) * φ₁ * star φ₃ := by
      rw [star_mul, hβ_star]
      have hexp : β ^ (2 * (x + 1)) * β⁻¹ * β⁻¹ = β ^ (2 * x) := by
        have h1 : 2 * (x + 1) = 2 * x + 1 + 1 := by ring
        rw [h1, zpow_add_one₀ hβ0, mul_inv_cancel_right₀ hβ0, zpow_add_one₀ hβ0,
          mul_inv_cancel_right₀ hβ0]
      calc β ^ (2 * (x + 1)) * (β⁻¹ * φ₁) * (star φ₃ * β⁻¹)
        _ = (β ^ (2 * (x + 1)) * β⁻¹ * β⁻¹) * φ₁ * star φ₃ := by ring
        _ = β ^ (2 * x) * φ₁ * star φ₃ := by rw [hexp]
    rw [hn1, hn2, hcr]
  · rw [modelOneStationaryDensity_zero]
    dsimp only [G, lam₀, β]
    simp only [defectFactor_zero_param, one_mul, mul_zero, zpow_zero]
    have h01 : G 0 1 ≠ 0 := generalizedGrover_entries_ne_zero hcos 0 1
    have h02 : G 0 2 ≠ 0 := generalizedGrover_entries_ne_zero hcos 0 2
    have hsym : G 0 0 = G 2 2 ∧ G 0 1 = G 1 0 ∧ G 1 0 = G 1 2 ∧ G 1 2 = G 2 1 ∧ G 0 2 = G 2 0 :=
      (isSymmetricCentrosymmetric_iff G).mp (generalizedGrover_sym ϕ)
    have hy0 : G 1 0 / (lam₀ - G 1 1) = -(G 0 2 / G 0 1) := by
      have hlam_sub : lam₀ - G 1 1 = -(G 0 1 ^ 2) / G 0 2 := by
        dsimp [lam₀]
        rw [minorC_def, ← hsym.2.2.1, ← hsym.2.1]
        field_simp
        ring
      rw [hlam_sub, ← hsym.2.1]
      field_simp
    have hk := generalizedGrover_k_normSq hcos
    have hnorm_mk : ‖φ₁‖ ^ 2 + ‖-(G 0 2 / G 0 1) * (φ₁ + φ₃)‖ ^ 2 + ‖φ₃‖ ^ 2 =
        ‖mkState φ₁ (-(G 0 2 / G 0 1) * (φ₁ + φ₃)) φ₃‖ ^ 2 := (mkState_norm_sq _ _ _).symm
    rw [hy0, hnorm_mk, norm_sq_ansatz, hk]
    ring
  · rw [modelOneStationaryDensity_of_one_le 0 ϕ φ₁ φ₃ (by omega)]
    dsimp only [G, lam₀, β]
    simp only [defectFactor_zero_param, sub_self, mul_zero, zero_mul, zero_div, add_zero, one_mul]
    have hn1 : ‖β * φ₁‖ ^ 2 = ‖φ₁‖ ^ 2 := by rw [norm_mul, hβ_norm, one_mul]
    have hn2 : ‖β⁻¹ * φ₃‖ ^ 2 = ‖φ₃‖ ^ 2 := by rw [norm_mul, norm_inv, hβ_norm, inv_one, one_mul]
    have hcr : β ^ (2 * (x - 1)) * (β * φ₁) * star (β⁻¹ * φ₃) = β ^ (2 * x) * φ₁ * star φ₃ := by
      rw [star_mul, star_inv₀, hβ_star, inv_inv]
      have hexp : β ^ (2 * (x - 1)) * β * β = β ^ (2 * x) := by
        have h1 : 2 * x = 2 * (x - 1) + 1 + 1 := by ring
        rw [h1, zpow_add_one₀ hβ0, zpow_add_one₀ hβ0]
      calc β ^ (2 * (x - 1)) * (β * φ₁) * (star φ₃ * β)
        _ = (β ^ (2 * (x - 1)) * β * β) * φ₁ * star φ₃ := by ring
        _ = β ^ (2 * x) * φ₁ * star φ₃ := by rw [hexp]
    rw [hn1, hn2, hcr]

end Papers.arxiv_2310_08898
