module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.TauFunctions
public import Papers.arxiv_2302_05108.Multiphase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wavenumber-Velocity Parameterization and Explicit One- and Two-Phase Solutions (Section 3)

Formalizes Section 3 of Matsuno (`arXiv:2302.05108v1`):

- **Section 3.1 (`(3.1)`–`(3.5)`)**: the wavenumber-velocity parameterization `(k_j, v_j)` with
  `k_j = p_j - q_j`, `v_j = p_j + q_j`, equivalence of the admissibility conditions `(2.4)` and
  `(3.5)` (together with `p_1 = 0`), and the explicit expressions `(3.2)`–`(3.4)` for `|g_0|^2`,
  `\zeta_j`, `\delta_j`, `e^{A_{jl}}`, `F`, `G`, and `|u|^2`.
- **Remark 3.1 (`(3.6)`–`(3.9)`)**: the parallel `N`-phase parameterization and admissibility
  conditions for the defocusing nonlocal NLS equation `(1.2)`.
- **Section 3.2.1 (`(3.10)`–`(3.11)`)**: explicit one-phase solutions (`N = 1`) for both the
  focusing and defocusing nonlocal NLS equations, spatial periodicity with period `2\pi / k_1`,
  exact lower-half-plane zero locus `{\rm Im}\,z = -\rho` of `f(z, t)`, the defocusing velocity
  bounds `-2 < v_1 < 0`, and vanishing of the minimum modulus at `v_1 = -1`.
- **Section 3.2.2 (`(3.12)`–`(3.15)`)**: explicit two-phase solutions (`N = 2`), individual wave
  temporal periods `T_1`, `T_2`, and the exact recurrence time
  `T_R = 2\pi(k_2 - k_1) / (k_1 k_2 |v_2 - v_1|)` with spatial phase shift `\Delta x`.

## Main declarations

- `Papers.arxiv_2302_05108.WaveParams`, `IsAdmissibleWaveParams`: wavenumber-velocity parameter
  configuration and admissibility condition `(3.5)`.
- `Papers.arxiv_2302_05108.isAdmissibleWaveParams_iff`: equivalence of `(3.5)` (`p_1 = 0`) and
  `(2.4)`.
- `Papers.arxiv_2302_05108.g0NormSq_toNPhaseParams`, `matrixF_toNPhaseParams`,
  `matrixG_toNPhaseParams`: rewritten `N`-phase formulas `(3.3)`–`(3.4)`.
- `Papers.arxiv_2302_05108.IsAdmissibleDefocusingWaveParams`, `defocTauF`, `defocTauG`,
  `defocNPhaseSol`: defocusing `N`-phase parameterization `(3.6)`–`(3.9)`.
- `Papers.arxiv_2302_05108.onePhaseSol_eq`, `onePhaseSol_normSq_eq`,
  `onePhaseTauF_eq_zero_iff`, `defocOnePhaseSol_eq`, `defocOnePhaseSol_normSq_eq`: one-phase
  formulas `(3.10)`–`(3.11)` and complex zero locus.
- `Papers.arxiv_2302_05108.twoPhaseTauF_eq`, `twoPhaseTauG_eq`, `twoPhaseG0NormSq_eq`,
  `twoPhaseRecurrenceTime`, `twoPhaseRecurrenceShift`, `nPhaseSol_twoPhase_recurrence`:
  two-phase formulas `(3.12)`–`(3.15)` and recurrence time `T_R`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 3.1 (`(3.1)`–`(3.5)`), Remark 3.1 (`(3.6)`–`(3.9)`), Section 3.2.1 (`(3.10)`–`(3.11)`),
  and Section 3.2.2 (`(3.12)`–`(3.15)`).

## Formalization Notes

- Minor typographical slips in the source display formulas are corrected in the formal statements:
  `(3.4a)` prints `(1 - e^{-2 k_1 \rho}) / k_1` instead of `(e^{2 k_1 \rho} - 1) / k_1` (used
  correctly in `(3.10c)` and `(3.13c)`); `(3.10a)` omits the overall factor `k_1` coming from
  `|F| = (e^{-i k_1 \xi_1 + k_1 \rho} + 1) / k_1` (restored in `(3.10b)`); `(3.11c)` prints
  `v_2 - k_2` instead of `v_1 + k_1`; `(3.11d)` omits `e^{\cdot}` around `\tilde{\phi}_1`; and
  `(3.13b)` prints `v_1 - v_2 + k_1 - k_2` in the numerator instead of `v_2 - v_1 + k_1 - k_2`.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex

public section

noncomputable section

/-! ### Private algebraic and trigonometric helpers -/

private theorem normSq_exp_neg_I_mul_add_add_one (θ δ : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * (θ : ℂ) + (δ : ℂ)) + 1) =
      Real.exp (2 * δ) + 2 * Real.exp δ * Real.cos θ + 1 := by
  have hexp :
      Complex.exp (-Complex.I * (θ : ℂ) + (δ : ℂ)) =
        (Real.exp δ : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm (-Complex.I),
      show (θ : ℂ) * -Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast
    ring
  rw [hexp, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.one_re,
    Complex.add_im, Complex.mul_im, Complex.sub_im, zero_mul, Complex.one_im, mul_one]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have he2 : Real.exp (2 * δ) = Real.exp δ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  calc
    (Real.exp δ * Real.cos θ + 1) * (Real.exp δ * Real.cos θ + 1) +
        (Real.exp δ * (0 - (Real.sin θ + 0)) + 0 + 0) *
          (Real.exp δ * (0 - (Real.sin θ + 0)) + 0 + 0)
      = Real.exp δ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          2 * Real.exp δ * Real.cos θ + 1 := by ring
    _ = Real.exp (2 * δ) + 2 * Real.exp δ * Real.cos θ + 1 := by rw [hcs, he2]; ring

private theorem two_mul_exp_mul_cos_add_cosh (θ y : ℝ) :
    2 * Real.exp y * (Real.cos θ + Real.cosh y) =
      Real.exp (2 * y) + 2 * Real.exp y * Real.cos θ + 1 := by
  rw [Real.cosh_eq, two_mul y, Real.exp_add, Real.exp_neg]
  have hne : Real.exp y ≠ 0 := Real.exp_ne_zero y
  field_simp [hne]
  ring

private theorem one_lt_cosh_of_ne_zero {y : ℝ} (hy : y ≠ 0) : 1 < Real.cosh y := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_ne_one : Real.exp y ≠ 1 := by
    intro h
    apply hy
    rw [← Real.log_exp y, h, Real.log_one]
  have hsq : 0 < (Real.exp y - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne_one)
  have hdiff : (Real.exp y + (Real.exp y)⁻¹) / 2 - 1 = (Real.exp y - 1) ^ 2 / (2 * Real.exp y) := by
    field_simp [ne_of_gt hexp_pos]
    ring
  linarith [div_pos hsq (mul_pos two_pos hexp_pos)]

private theorem det_fin2_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

/-! ### Section 3.1: Wavenumber-velocity parameterization `(3.1)`–`(3.5)` -/

/-- Wavenumber-velocity parameter configuration `(k_j, v_j, x_{j0}, \rho, \chi)` `(3.1)`. -/
structure WaveParams (N : ℕ) where
  /-- Wavenumbers `k_j = p_j - q_j`. -/
  k : Fin N → ℝ
  /-- Phase velocities `v_j = p_j + q_j`. -/
  v : Fin N → ℝ
  /-- Spatial phase offsets `x_{j0}`. -/
  x0 : Fin N → ℝ
  /-- Positive soliton width/amplitude parameter `\rho > 0`. -/
  ρ : ℝ
  /-- Overall phase angle `\chi`. -/
  χ : ℝ

private theorem twoPhase_den_identities (W : WaveParams 2) :
    ((W.v 0 - W.v 0 + W.k 0 + W.k 0 : ℝ) : ℂ) = 2 * (W.k 0 : ℂ) ∧
    ((W.v 1 - W.v 1 + W.k 1 + W.k 1 : ℝ) : ℂ) = 2 * (W.k 1 : ℂ) ∧
    ((W.v 0 - W.v 1 + W.k 0 + W.k 1 : ℝ) : ℂ) *
        ((W.v 1 - W.v 0 + W.k 1 + W.k 0 : ℝ) : ℂ) =
      -(((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- Convert wavenumber-velocity parameters `(k_j, v_j)` to spectral parameters `(p_j, q_j)` via
`p_j = (v_j + k_j) / 2` and `q_j = (v_j - k_j) / 2` `(3.1)`. -/
@[expose] def WaveParams.toNPhaseParams {N : ℕ} (W : WaveParams N) : NPhaseParams N where
  p j := (W.v j + W.k j) / 2
  q j := (W.v j - W.k j) / 2
  ρ := W.ρ
  x0 := W.x0
  χ := W.χ

theorem WaveParams.toNPhaseParams_def {N : ℕ} (W : WaveParams N) :
    W.toNPhaseParams =
      { p := fun j ↦ (W.v j + W.k j) / 2
        q := fun j ↦ (W.v j - W.k j) / 2
        ρ := W.ρ
        x0 := W.x0
        χ := W.χ } := rfl

/-- Convert spectral parameters `(p_j, q_j)` to wavenumber-velocity parameters `(k_j, v_j)` via
`k_j = p_j - q_j` and `v_j = p_j + q_j` `(3.1)`. -/
@[expose] def NPhaseParams.toWaveParams {N : ℕ} (P : NPhaseParams N) : WaveParams N where
  k j := P.p j - P.q j
  v j := P.p j + P.q j
  x0 := P.x0
  ρ := P.ρ
  χ := P.χ

theorem NPhaseParams.toWaveParams_def {N : ℕ} (P : NPhaseParams N) :
    P.toWaveParams =
      { k := fun j ↦ P.p j - P.q j
        v := fun j ↦ P.p j + P.q j
        x0 := P.x0
        ρ := P.ρ
        χ := P.χ } := rfl

@[simp]
theorem WaveParams.toWaveParams_toNPhaseParams {N : ℕ} (W : WaveParams N) :
    W.toNPhaseParams.toWaveParams = W := by
  cases W
  rw [WaveParams.toNPhaseParams_def, NPhaseParams.toWaveParams_def]
  congr 1 <;> ext j <;> ring

@[simp]
theorem NPhaseParams.toNPhaseParams_toWaveParams {N : ℕ} (P : NPhaseParams N) :
    P.toWaveParams.toNPhaseParams = P := by
  cases P
  rw [NPhaseParams.toWaveParams_def, WaveParams.toNPhaseParams_def]
  congr 1 <;> ext j <;> ring

/-- Admissibility conditions `(3.5)` together with `p_1 = 0` (`v_1 = -k_1`):
`k_j > 0`, `\rho > 0`, `v_1 = -k_1 < 0`, `v_j > k_j > 0` for `j \ge 2`, and the interlacing order
`v_j + k_j < v_l - k_l` for `2 \le j < l`. -/
@[expose] def IsAdmissibleWaveParams {N : ℕ} [NeZero N] (W : WaveParams N) : Prop :=
  W.v 0 = -W.k 0 ∧
  0 < W.ρ ∧
  (∀ j : Fin N, 0 < W.k j) ∧
  (∀ j : Fin N, j ≠ 0 → W.k j < W.v j) ∧
  (∀ j l : Fin N, j ≠ 0 → j < l → W.v j + W.k j < W.v l - W.k l)

theorem IsAdmissibleWaveParams.v_zero_eq {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) : W.v 0 = -W.k 0 := hW.1

theorem IsAdmissibleWaveParams.rho_pos {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) : 0 < W.ρ := hW.2.1

theorem IsAdmissibleWaveParams.k_pos {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) (j : Fin N) : 0 < W.k j := hW.2.2.1 j

theorem IsAdmissibleWaveParams.v_zero_neg {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) : W.v 0 < 0 := by
  linarith [hW.v_zero_eq, hW.k_pos 0]

theorem IsAdmissibleWaveParams.k_lt_v {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) {j : Fin N} (hj : j ≠ 0) : W.k j < W.v j :=
  hW.2.2.2.1 j hj

theorem IsAdmissibleWaveParams.v_pos {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) {j : Fin N} (hj : j ≠ 0) : 0 < W.v j :=
  lt_trans (hW.k_pos j) (hW.k_lt_v hj)

theorem IsAdmissibleWaveParams.v_sub_k_lt {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) {j l : Fin N} (hj : j ≠ 0) (hjl : j < l) :
    W.v j - W.k j < W.v l - W.k l := by
  linarith [hW.k_pos j, hW.2.2.2.2 j l hj hjl]

/-- Equivalence between wavenumber-velocity admissibility `(3.5)` (`p_1 = 0`) and spectral
admissibility `(2.4)`. -/
theorem isAdmissibleWaveParams_iff {N : ℕ} [NeZero N] (W : WaveParams N) :
    IsAdmissibleWaveParams W ↔ IsAdmissibleNPhaseParams W.toNPhaseParams := by
  rw [WaveParams.toNPhaseParams_def, IsAdmissibleNPhaseParams_def]
  dsimp only [IsAdmissibleWaveParams]
  constructor
  · rintro ⟨hv0, hρ, hk, hkv, hord⟩
    refine ⟨?_, ?_, hρ, ?_, ?_⟩
    · linarith
    · linarith [hk 0]
    · intro j hj
      exact ⟨by linarith [hkv j hj], by linarith [hk j]⟩
    · intro j l hj hjl
      linarith [hord j l hj hjl]
  · rintro ⟨hp0, hq0, hρ, hqp, hord⟩
    refine ⟨by linarith, hρ, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst hj; linarith
      · linarith [(hqp j hj).2]
    · intro j hj
      linarith [(hqp j hj).1]
    · intro j l hj hjl
      linarith [hord j l hj hjl]

/-- Squared amplitude factor `|g_0|^2` `(3.4a)` in wavenumber-velocity variables (with the
corrected sign `(e^{2 k_1 \rho} - 1) / k_1`). -/
theorem g0NormSq_toNPhaseParams {N : ℕ} [NeZero N] {W : WaveParams N}
    (hv0 : W.v 0 = -W.k 0) (hk0 : W.k 0 ≠ 0) :
    g0NormSq W.toNPhaseParams =
      ((Real.exp (2 * W.k 0 * W.ρ) - 1) / W.k 0) *
        ∏ j : Fin (N - 1),
          (W.v ⟨j.1 + 1, by omega⟩ + W.k ⟨j.1 + 1, by omega⟩) /
            (W.v ⟨j.1 + 1, by omega⟩ - W.k ⟨j.1 + 1, by omega⟩) := by
  rw [g0NormSq_def, WaveParams.toNPhaseParams_def]
  dsimp only
  have hq0 : (W.v 0 - W.k 0) / 2 = -W.k 0 := by linarith
  rw [hq0]
  have hfront :
      (1 / -W.k 0) * (1 - Real.exp (-2 * -W.k 0 * W.ρ)) =
        (Real.exp (2 * W.k 0 * W.ρ) - 1) / W.k 0 := by
    have harg : -2 * -W.k 0 * W.ρ = 2 * W.k 0 * W.ρ := by ring
    rw [harg]
    field_simp [hk0]
    ring
  rw [hfront]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have herase : (Finset.univ.erase (0 : Fin (m + 1))) = Finset.univ.image Fin.succ := by
    ext j
    refine Fin.cases ?_ (fun j₀ ↦ ?_) j <;> simp
  rw [herase, Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsucc : (Fin.succ j : Fin (m + 1)) = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
  rw [hsucc]
  field_simp

/-- Phase variable `\theta_j(x, t) = k_j (x - v_j t - x_{j0})` `(3.4b)`. -/
theorem phaseTheta_toNPhaseParams {N : ℕ} (W : WaveParams N) (j : Fin N) (x t : ℂ) :
    phaseTheta W.toNPhaseParams j x t =
      (W.k j : ℂ) * (x - (W.v j : ℂ) * t - (W.x0 j : ℂ)) := by
  rw [phaseTheta_def, WaveParams.toNPhaseParams_def]
  dsimp only
  have hk : (W.v j + W.k j) / 2 - (W.v j - W.k j) / 2 = W.k j := by ring
  have hv : (W.v j + W.k j) / 2 + (W.v j - W.k j) / 2 = W.v j := by ring
  rw [hk, hv]

/-- Phase shift offset `\phi_j = k_1 \rho \delta_{j1}` `(3.4c)`. -/
theorem phiParam_toNPhaseParams {N : ℕ} [NeZero N] {W : WaveParams N}
    (hv0 : W.v 0 = -W.k 0) (j : Fin N) :
    phiParam W.toNPhaseParams j = if j = 0 then W.k 0 * W.ρ else 0 := by
  rw [phiParam_def, WaveParams.toNPhaseParams_def]
  dsimp only
  split_ifs with hj
  · subst hj; rw [hv0]; ring
  · rfl

/-- Total phase shift `\delta_j` `(3.4c)` in wavenumber-velocity variables. -/
theorem deltaParam_toNPhaseParams {N : ℕ} [NeZero N] {W : WaveParams N}
    (hv0 : W.v 0 = -W.k 0) (j : Fin N) :
    deltaParam W.toNPhaseParams j =
      (if j = 0 then W.k 0 * W.ρ else 0) +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, phaseShiftA W.toNPhaseParams j l := by
  rw [deltaParam_def, phiParam_toNPhaseParams hv0]

/-- Phase shift exponential `e^{A_{jl}}` `(3.4d)` in wavenumber-velocity variables. -/
theorem phaseShiftExp_toNPhaseParams {N : ℕ} (W : WaveParams N) (j l : Fin N) :
    phaseShiftExp W.toNPhaseParams j l =
      if j = l then 1 else
        ((W.v j - W.v l) ^ 2 - (W.k j - W.k l) ^ 2) /
          ((W.v j - W.v l) ^ 2 - (W.k j + W.k l) ^ 2) := by
  rw [phaseShiftExp_def, WaveParams.toNPhaseParams_def]
  dsimp only
  split_ifs with hjl
  · rfl
  · have hnum :
        ((W.v j + W.k j) / 2 - (W.v l + W.k l) / 2) *
          ((W.v j - W.k j) / 2 - (W.v l - W.k l) / 2) =
        ((W.v j - W.v l) ^ 2 - (W.k j - W.k l) ^ 2) / 4 := by ring
    have hden :
        ((W.v j + W.k j) / 2 - (W.v l - W.k l) / 2) *
          ((W.v j - W.k j) / 2 - (W.v l + W.k l) / 2) =
        ((W.v j - W.v l) ^ 2 - (W.k j + W.k l) ^ 2) / 4 := by ring
    rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

/-- Diagonal entry `\zeta_j(x, t) = \exp(-{\rm i} \theta_j + \delta_j) / k_j` `(3.4b)`. -/
theorem zetaEntry_toNPhaseParams {N : ℕ} [NeZero N] (W : WaveParams N) (j : Fin N) (x t : ℂ) :
    zetaEntry W.toNPhaseParams j x t =
      Complex.exp (-Complex.I * phaseTheta W.toNPhaseParams j x t +
        (deltaParam W.toNPhaseParams j : ℂ)) / (W.k j : ℂ) := by
  rw [zetaEntry_def, WaveParams.toNPhaseParams_def]
  dsimp only
  have hk : (W.v j + W.k j) / 2 - (W.v j - W.k j) / 2 = W.k j := by ring
  rw [hk]

/-- Tau-function matrix `F(x, t)` `(3.3a)` in wavenumber-velocity variables. -/
theorem matrixF_toNPhaseParams {N : ℕ} [NeZero N] (W : WaveParams N) (x t : ℂ) :
    matrixF W.toNPhaseParams x t =
      Matrix.of fun j l ↦
        (if j = l then zetaEntry W.toNPhaseParams j x t else 0) +
          2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ) := by
  ext j l
  rw [matrixF_def, WaveParams.toNPhaseParams_def]
  simp only [Matrix.of_apply]
  congr 1
  have hpq :
      ((W.v j + W.k j) / 2 - (W.v l - W.k l) / 2 : ℝ) =
        (W.v j - W.v l + W.k j + W.k l) / 2 := by ring
  rw [hpq]
  push_cast
  rw [one_div_div]

/-- Numerator matrix `G(x, t)` `(3.3b)` in wavenumber-velocity variables. -/
theorem matrixG_toNPhaseParams {N : ℕ} [NeZero N] (W : WaveParams N) (x t : ℂ) :
    matrixG W.toNPhaseParams x t =
      Matrix.of fun j l ↦
        if j = 0 then 1 else
          (if j = l then zetaEntry W.toNPhaseParams j x t else 0) +
            2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ) := by
  ext j l
  rw [matrixG_def, Matrix.updateRow_apply, matrixF_toNPhaseParams]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- Squared modulus identity `(3.2)` in wavenumber-velocity variables:
`|u|^2 = -\sum_{j=1}^N k_j - {\rm i}\partial_x \ln(f^*/f)`. -/
theorem nPhaseSol_normSq_toNPhaseParams {N : ℕ} [NeZero N] {W : WaveParams N}
    (hW : IsAdmissibleWaveParams W) {x t : ℝ} (hf0 : tauF W.toNPhaseParams x t ≠ 0) :
    star (nPhaseSol W.toNPhaseParams x t) * nPhaseSol W.toNPhaseParams x t =
      -(∑ j : Fin N, (W.k j : ℂ)) +
        Complex.I *
          ((deriv (fun y : ℝ ↦ tauF W.toNPhaseParams y t) x * star (tauF W.toNPhaseParams x t) -
            tauF W.toNPhaseParams x t * deriv (fun y : ℝ ↦ star (tauF W.toNPhaseParams y t)) x) /
            (tauF W.toNPhaseParams x t * star (tauF W.toNPhaseParams x t))) := by
  have hP : IsAdmissibleNPhaseParams W.toNPhaseParams := (isAdmissibleWaveParams_iff W).mp hW
  have hmu : (muTotal W.toNPhaseParams : ℂ) = ∑ j : Fin N, (W.k j : ℂ) := by
    rw [muTotal_def, WaveParams.toNPhaseParams_def]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstar_deriv :
      deriv (fun y : ℝ ↦ star (tauF W.toNPhaseParams y t)) x =
        star (deriv (fun y : ℝ ↦ tauF W.toNPhaseParams y t) x) := by
    have hd := hasDerivAt_tauF_x hP x t
    have hd_star :
        HasDerivAt (fun y : ℝ ↦ star (tauF W.toNPhaseParams y t))
          (star (-Complex.I * (muTotal W.toNPhaseParams : ℂ) * tauF W.toNPhaseParams x t -
            Complex.I *
              (borderedMatrix (matrixF W.toNPhaseParams x t) (fun _ ↦ 1) (fun _ ↦ 1)).det)) x :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hd
    rw [hd_star.deriv, hd.deriv]
  have hhir := hirota_star_tauF_tauF_eq hP x t
  rw [hstar_deriv] at hhir
  have hbil := (prop2_1_bilinear_eq2 (f := fun y : ℝ ↦ tauF W.toNPhaseParams y t)
    (g := fun y : ℝ ↦ tauG W.toNPhaseParams y t) (x := x)
    (fx := deriv (fun y : ℝ ↦ tauF W.toNPhaseParams y t) x)
    (muTotal W.toNPhaseParams) hf0).mpr hhir
  rw [nPhaseSol_def, hstar_deriv]
  rw [hmu] at hbil
  exact hbil

/-! ### Remark 3.1: Defocusing nonlocal NLS `N`-phase formulas `(3.6)`–`(3.9)` -/

/-- Parameter admissibility condition `(3.9)` for the defocusing nonlocal NLS equation `(1.2)`:
`k_j > 0`, `v_j + k_j < 0`, and `v_j - k_j + 2 > 0` for all `j`. -/
@[expose] def IsAdmissibleDefocusingWaveParams {N : ℕ} (W : WaveParams N) : Prop :=
  ∀ j : Fin N, 0 < W.k j ∧ W.v j + W.k j < 0 ∧ 0 < W.v j - W.k j + 2

theorem IsAdmissibleDefocusingWaveParams.k_pos {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) : 0 < W.k j := (hW j).1

theorem IsAdmissibleDefocusingWaveParams.v_add_k_neg {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) : W.v j + W.k j < 0 := (hW j).2.1

theorem IsAdmissibleDefocusingWaveParams.v_sub_k_add_two_pos {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) : 0 < W.v j - W.k j + 2 := (hW j).2.2

theorem IsAdmissibleDefocusingWaveParams.v_sub_k_neg {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) : W.v j - W.k j < 0 := by
  linarith [hW.k_pos j, hW.v_add_k_neg j]

theorem IsAdmissibleDefocusingWaveParams.v_bounds {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) : -2 < W.v j ∧ W.v j < 0 :=
  ⟨by linarith [hW.k_pos j, hW.v_sub_k_add_two_pos j],
    by linarith [hW.k_pos j, hW.v_add_k_neg j]⟩

theorem IsAdmissibleDefocusingWaveParams.exp_two_phi_arg_pos {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) :
    0 < ((W.v j + W.k j + 2) * (W.v j - W.k j)) /
          ((W.v j - W.k j + 2) * (W.v j + W.k j)) := by
  have h1 : 0 < W.v j + W.k j + 2 := by linarith [hW.k_pos j, hW.v_sub_k_add_two_pos j]
  have h2 : W.v j - W.k j < 0 := hW.v_sub_k_neg j
  have h3 : 0 < W.v j - W.k j + 2 := hW.v_sub_k_add_two_pos j
  have h4 : W.v j + W.k j < 0 := hW.v_add_k_neg j
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) (mul_neg_of_pos_of_neg h3 h4)

/-- Defocusing phase shift parameter `\tilde{\phi}_j` `(3.8c)`. -/
@[expose] def defocPhiParam {N : ℕ} (W : WaveParams N) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) *
    Real.log (((W.v j + W.k j + 2) * (W.v j - W.k j)) /
      ((W.v j - W.k j + 2) * (W.v j + W.k j)))

theorem defocPhiParam_def {N : ℕ} (W : WaveParams N) (j : Fin N) :
    defocPhiParam W j =
      (1 / 2 : ℝ) *
        Real.log (((W.v j + W.k j + 2) * (W.v j - W.k j)) /
          ((W.v j - W.k j + 2) * (W.v j + W.k j))) := rfl

theorem exp_two_mul_defocPhiParam {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) :
    Real.exp (2 * defocPhiParam W j) =
      ((W.v j + W.k j + 2) * (W.v j - W.k j)) /
        ((W.v j - W.k j + 2) * (W.v j + W.k j)) := by
  rw [defocPhiParam_def,
    show 2 * ((1 / 2 : ℝ) * Real.log _) = Real.log _ by ring]
  exact Real.exp_log (hW.exp_two_phi_arg_pos j)

/-- Defocusing numerator phase shift parameter `\tilde{\psi}_j` `(3.8c)`. -/
@[expose] def defocPsiParam {N : ℕ} (W : WaveParams N) (j : Fin N) : ℝ :=
  Real.log ((W.v j + W.k j) / (W.v j - W.k j)) + defocPhiParam W j

theorem defocPsiParam_def {N : ℕ} (W : WaveParams N) (j : Fin N) :
    defocPsiParam W j =
      Real.log ((W.v j + W.k j) / (W.v j - W.k j)) + defocPhiParam W j := rfl

theorem exp_defocPsiParam_sub_defocPhiParam {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) :
    Real.exp (defocPsiParam W j - defocPhiParam W j) = (W.v j + W.k j) / (W.v j - W.k j) := by
  rw [defocPsiParam_def, add_sub_cancel_right]
  exact Real.exp_log (div_pos_of_neg_of_neg (hW.v_add_k_neg j) (hW.v_sub_k_neg j))

theorem exp_defocPsiParam {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) (j : Fin N) :
    Real.exp (defocPsiParam W j) =
      ((W.v j + W.k j) / (W.v j - W.k j)) * Real.exp (defocPhiParam W j) := by
  rw [defocPsiParam_def, Real.exp_add,
    Real.exp_log (div_pos_of_neg_of_neg (hW.v_add_k_neg j) (hW.v_sub_k_neg j))]

/-- Defocusing total phase shift
`\tilde{\delta}_j = \tilde{\phi}_j + (1/2) \sum_{l \ne j} \tilde{A}_{jl}` `(3.8c)`–`(3.8d)`. -/
@[expose] def defocDeltaParam {N : ℕ} (W : WaveParams N) (j : Fin N) : ℝ :=
  defocPhiParam W j + (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, phaseShiftA W.toNPhaseParams j l

theorem defocDeltaParam_def {N : ℕ} (W : WaveParams N) (j : Fin N) :
    defocDeltaParam W j =
      defocPhiParam W j +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, phaseShiftA W.toNPhaseParams j l := rfl

/-- Defocusing diagonal exponential entry `\tilde{\zeta}_j(x, t)` `(3.8b)`. -/
@[expose] def defocZetaEntry {N : ℕ} (W : WaveParams N) (j : Fin N) (x t : ℂ) : ℂ :=
  Complex.exp (-Complex.I * phaseTheta W.toNPhaseParams j x t + (defocDeltaParam W j : ℂ)) /
    (W.k j : ℂ)

theorem defocZetaEntry_def {N : ℕ} (W : WaveParams N) (j : Fin N) (x t : ℂ) :
    defocZetaEntry W j x t =
      Complex.exp (-Complex.I * phaseTheta W.toNPhaseParams j x t + (defocDeltaParam W j : ℂ)) /
        (W.k j : ℂ) := rfl

/-- Defocusing denominator matrix `F(x, t)` `(3.7a)`. -/
@[expose] def defocMatrixF {N : ℕ} (W : WaveParams N) (x t : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l ↦
    (if j = l then defocZetaEntry W j x t else 0) +
      2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ)

theorem defocMatrixF_def {N : ℕ} (W : WaveParams N) (x t : ℂ) :
    defocMatrixF W x t =
      Matrix.of fun j l ↦
        (if j = l then defocZetaEntry W j x t else 0) +
          2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ) := rfl

/-- Defocusing numerator matrix `G(x, t)` `(3.7b)`. -/
@[expose] def defocMatrixG {N : ℕ} (W : WaveParams N) (x t : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j l ↦
    (if j = l then
      Complex.exp ((defocPsiParam W j - defocPhiParam W j : ℝ) : ℂ) * defocZetaEntry W j x t
    else 0) +
      2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ)

theorem defocMatrixG_def {N : ℕ} (W : WaveParams N) (x t : ℂ) :
    defocMatrixG W x t =
      Matrix.of fun j l ↦
        (if j = l then
          Complex.exp ((defocPsiParam W j - defocPhiParam W j : ℝ) : ℂ) * defocZetaEntry W j x t
        else 0) +
          2 / ((W.v j - W.v l + W.k j + W.k l : ℝ) : ℂ) := rfl

/-- Defocusing denominator tau-function `f(x, t) = \det F(x, t)` `(3.6)`. -/
@[expose] def defocTauF {N : ℕ} (W : WaveParams N) (x t : ℂ) : ℂ :=
  (defocMatrixF W x t).det

theorem defocTauF_def {N : ℕ} (W : WaveParams N) (x t : ℂ) :
    defocTauF W x t = (defocMatrixF W x t).det := rfl

/-- Defocusing squared amplitude factor `|g_0|^2 = \prod_{j=1}^N (v_j - k_j) / (v_j + k_j)`
`(3.8a)`. -/
@[expose] def defocG0NormSq {N : ℕ} (W : WaveParams N) : ℝ :=
  ∏ j : Fin N, ((W.v j - W.k j) / (W.v j + W.k j))

theorem defocG0NormSq_def {N : ℕ} (W : WaveParams N) :
    defocG0NormSq W = ∏ j : Fin N, ((W.v j - W.k j) / (W.v j + W.k j)) := rfl

theorem IsAdmissibleDefocusingWaveParams.defocG0NormSq_pos {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) : 0 < defocG0NormSq W := by
  rw [defocG0NormSq_def]
  exact Finset.prod_pos fun j _ ↦
    div_pos_of_neg_of_neg (hW.v_sub_k_neg j) (hW.v_add_k_neg j)

/-- Defocusing complex amplitude prefactor `g_0 = |g_0| e^{{\rm i}\chi}` `(3.8a)`. -/
@[expose] def defocG0Coeff {N : ℕ} (W : WaveParams N) : ℂ :=
  (Real.sqrt (defocG0NormSq W) : ℂ) * Complex.exp (Complex.I * (W.χ : ℂ))

theorem defocG0Coeff_def {N : ℕ} (W : WaveParams N) :
    defocG0Coeff W = (Real.sqrt (defocG0NormSq W) : ℂ) * Complex.exp (Complex.I * (W.χ : ℂ)) := rfl

theorem normSq_defocG0Coeff {N : ℕ} {W : WaveParams N}
    (hW : IsAdmissibleDefocusingWaveParams W) :
    Complex.normSq (defocG0Coeff W) = defocG0NormSq W := by
  rw [defocG0Coeff_def, map_mul, Complex.normSq_ofReal, mul_comm Complex.I,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    Real.mul_self_sqrt (le_of_lt hW.defocG0NormSq_pos)]

/-- Defocusing numerator tau-function `g(x, t) = g_0 \det G(x, t)` `(3.6)`. -/
@[expose] def defocTauG {N : ℕ} (W : WaveParams N) (x t : ℂ) : ℂ :=
  defocG0Coeff W * (defocMatrixG W x t).det

theorem defocTauG_def {N : ℕ} (W : WaveParams N) (x t : ℂ) :
    defocTauG W x t = defocG0Coeff W * (defocMatrixG W x t).det := rfl

/-- Defocusing `N`-phase solution `u(x, t) = g(x, t) / f(x, t)` `(3.6)`. -/
@[expose] def defocNPhaseSol {N : ℕ} (W : WaveParams N) (x t : ℂ) : ℂ :=
  defocTauG W x t / defocTauF W x t

theorem defocNPhaseSol_def {N : ℕ} (W : WaveParams N) (x t : ℂ) :
    defocNPhaseSol W x t = defocTauG W x t / defocTauF W x t := rfl

/-! ### Section 3.2.1: One-phase solution (`N = 1`, `(3.10)`–`(3.11)`) -/

/-- One-phase denominator tau-function `f(x, t)` for `N = 1`. -/
theorem onePhaseTauF_eq {W : WaveParams 1} (hv0 : W.v 0 = -W.k 0) (x t : ℂ) :
    tauF W.toNPhaseParams x t =
      (Complex.exp (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
        ((W.k 0 * W.ρ : ℝ) : ℂ)) + 1) / (W.k 0 : ℂ) := by
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext a; fin_cases a; simp
  rw [tauF_def, Matrix.det_fin_one, matrixF_toNPhaseParams, Matrix.of_apply,
    zetaEntry_toNPhaseParams, phaseTheta_toNPhaseParams, deltaParam_toNPhaseParams hv0, herase]
  simp only [↓reduceIte, Finset.sum_empty, mul_zero, add_zero]
  have hv_cancel : ((W.v 0 - W.v 0 + W.k 0 + W.k 0 : ℝ) : ℂ) = 2 * (W.k 0 : ℂ) := by
    push_cast; ring
  rw [hv_cancel]
  ring

/-- Explicit focusing one-phase solution `(3.10a)` (with the `k_1` factor from `|F|`):
`u(x, t) = k_1 g_0 / (e^{-{\rm i} k_1 \xi_1 + k_1 \rho} + 1)`. -/
theorem onePhaseSol_eq {W : WaveParams 1} (hv0 : W.v 0 = -W.k 0) (hk0 : W.k 0 ≠ 0) (x t : ℂ) :
    nPhaseSol W.toNPhaseParams x t =
      ((W.k 0 : ℂ) * g0Coeff W.toNPhaseParams) /
        (Complex.exp (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
          ((W.k 0 * W.ρ : ℝ) : ℂ)) + 1) := by
  rw [nPhaseSol_def, tauG_def, matrixG_def, Matrix.det_fin_one, Matrix.updateRow_self,
    onePhaseTauF_eq hv0]
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  field_simp [hk0c]

/-- Squared modulus `(3.10b)` of the focusing one-phase solution:
`|u(x, t)|^2 = k_1 \sinh(k_1 \rho) / (\cos(k_1 \xi_1) + \cosh(k_1 \rho))`. -/
theorem onePhaseSol_normSq_eq {W : WaveParams 1} (hW : IsAdmissibleWaveParams W) (x t : ℝ) :
    Complex.normSq (nPhaseSol W.toNPhaseParams x t) =
      W.k 0 * Real.sinh (W.k 0 * W.ρ) /
        (Real.cos (W.k 0 * (x - W.v 0 * t - W.x0 0)) + Real.cosh (W.k 0 * W.ρ)) := by
  have hk0_pos : 0 < W.k 0 := hW.k_pos 0
  have hk0_ne : W.k 0 ≠ 0 := ne_of_gt hk0_pos
  have hP : IsAdmissibleNPhaseParams W.toNPhaseParams := (isAdmissibleWaveParams_iff W).mp hW
  rw [onePhaseSol_eq hW.v_zero_eq hk0_ne, map_div₀, map_mul, Complex.normSq_ofReal,
    normSq_g0Coeff hP, g0NormSq_toNPhaseParams hW.v_zero_eq hk0_ne]
  have hprod0 : (∏ j : Fin (1 - 1), (W.v ⟨j.1 + 1, by omega⟩ + W.k ⟨j.1 + 1, by omega⟩) /
      (W.v ⟨j.1 + 1, by omega⟩ - W.k ⟨j.1 + 1, by omega⟩)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ absurd j.isLt (by omega)
  rw [hprod0, mul_one]
  set θ : ℝ := W.k 0 * (x - W.v 0 * t - W.x0 0)
  have harg :
      -Complex.I * (W.k 0 : ℂ) * ((x : ℂ) - (W.v 0 : ℂ) * (t : ℂ) - (W.x0 0 : ℂ)) +
        ((W.k 0 * W.ρ : ℝ) : ℂ) =
      -Complex.I * (θ : ℂ) + ((W.k 0 * W.ρ : ℝ) : ℂ) := by
    dsimp [θ]; push_cast; ring
  rw [harg, normSq_exp_neg_I_mul_add_add_one, ← two_mul_exp_mul_cos_add_cosh, Real.sinh_eq]
  have hcos_cosh : 0 < Real.cos θ + Real.cosh (W.k 0 * W.ρ) := by
    have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have h2 : 1 < Real.cosh (W.k 0 * W.ρ) :=
      one_lt_cosh_of_ne_zero (ne_of_gt (mul_pos hk0_pos hW.rho_pos))
    linarith
  have hexp_ne : Real.exp (W.k 0 * W.ρ) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp (2 * (W.k 0 * W.ρ)) = Real.exp (W.k 0 * W.ρ) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [show 2 * W.k 0 * W.ρ = 2 * (W.k 0 * W.ρ) by ring, h2, Real.exp_neg]
  field_simp [hk0_ne, ne_of_gt hcos_cosh, hexp_ne]

/-- Spatial periodicity of the focusing one-phase solution with period `2\pi / k_1`. -/
theorem onePhaseSol_periodic_x {W : WaveParams 1} (hv0 : W.v 0 = -W.k 0) (hk0 : W.k 0 ≠ 0)
    (x t : ℂ) :
    nPhaseSol W.toNPhaseParams (x + ((2 * Real.pi / W.k 0 : ℝ) : ℂ)) t =
      nPhaseSol W.toNPhaseParams x t := by
  rw [onePhaseSol_eq hv0 hk0, onePhaseSol_eq hv0 hk0]
  congr 2
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hshift :
      -Complex.I * (W.k 0 : ℂ) *
          (x + ((2 * Real.pi / W.k 0 : ℝ) : ℂ) - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
        ((W.k 0 * W.ρ : ℝ) : ℂ) =
      (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
        ((W.k 0 * W.ρ : ℝ) : ℂ)) + (-2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hk0c]
    ring
  rw [hshift, Complex.exp_add,
    show -2 * (Real.pi : ℂ) * Complex.I = (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact complex zero characterization of the one-phase tau-function `f(z, t)`:
`f(z, t) = 0` if and only if `z = v_1 t + x_{10} + (2n + 1)\pi / k_1 - {\rm i}\rho` for some
`n \in \mathbb{Z}`, so all complex zeros lie on the line `{\rm Im}\,z = -\rho` in the lower
half-plane (`Remark 2.2` / Section 3.2.1). -/
theorem onePhaseTauF_eq_zero_iff {W : WaveParams 1} (hW : IsAdmissibleWaveParams W)
    (z : ℂ) (t : ℝ) :
    tauF W.toNPhaseParams z (t : ℂ) = 0 ↔
      ∃ n : ℤ,
        z = ((W.v 0 * t + W.x0 0 + (2 * (n : ℝ) + 1) * Real.pi / W.k 0 : ℝ) : ℂ) -
          (W.ρ : ℂ) * Complex.I := by
  have hk0_ne : W.k 0 ≠ 0 := ne_of_gt (hW.k_pos 0)
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0_ne
  rw [onePhaseTauF_eq hW.v_zero_eq, div_eq_zero_iff, or_iff_left hk0c,
    add_eq_zero_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m - 1, ?_⟩
    have hm' :
        -Complex.I * (W.k 0 : ℂ) * (z - (W.v 0 : ℂ) * (t : ℂ) - (W.x0 0 : ℂ)) =
          ((2 * (m : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I -
            ((W.k 0 * W.ρ : ℝ) : ℂ) := by
      push_cast at hm ⊢
      linear_combination hm
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk0c)
    calc
      -Complex.I * (W.k 0 : ℂ) * z
        = (-Complex.I * (W.k 0 : ℂ) * (z - (W.v 0 : ℂ) * (t : ℂ) - (W.x0 0 : ℂ))) +
            (-Complex.I * (W.k 0 : ℂ) * ((W.v 0 : ℂ) * (t : ℂ) + (W.x0 0 : ℂ))) := by ring
      _ = (((2 * (m : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I -
            ((W.k 0 * W.ρ : ℝ) : ℂ)) +
            (-Complex.I * (W.k 0 : ℂ) * ((W.v 0 : ℂ) * (t : ℂ) + (W.x0 0 : ℂ))) := by rw [hm']
      _ = -Complex.I * (W.k 0 : ℂ) *
            (((W.v 0 * t + W.x0 0 +
              (2 * ((-m - 1 : ℤ) : ℝ) + 1) * Real.pi / W.k 0 : ℝ) : ℂ) -
              (W.ρ : ℂ) * Complex.I) := by
            push_cast
            field_simp [hk0c]
            linear_combination -(W.ρ : ℂ) * (W.k 0 : ℂ) * Complex.I_mul_I
  · rintro ⟨n, rfl⟩
    refine ⟨-n - 1, ?_⟩
    push_cast
    field_simp [hk0c]
    linear_combination (W.ρ : ℂ) * (W.k 0 : ℂ) * Complex.I_mul_I

theorem onePhaseTauF_zero_im_eq {W : WaveParams 1} (hW : IsAdmissibleWaveParams W)
    {z : ℂ} {t : ℝ} (hz : tauF W.toNPhaseParams z (t : ℂ) = 0) :
    z.im = -W.ρ ∧ z.im < 0 := by
  obtain ⟨n, rfl⟩ := (onePhaseTauF_eq_zero_iff hW z t).mp hz
  simp [hW.rho_pos]

/-- Explicit defocusing one-phase solution `(3.11a)`:
`u(x, t) = g_0 (e^{-i k_1 \xi_1 + \tilde{\psi}_1} + 1) /`
`(e^{-i k_1 \xi_1 + \tilde{\phi}_1} + 1)`. -/
theorem defocOnePhaseSol_eq {W : WaveParams 1} (hk0 : W.k 0 ≠ 0) (x t : ℂ) :
    defocNPhaseSol W x t =
      defocG0Coeff W *
        ((Complex.exp (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
          (defocPsiParam W 0 : ℂ)) + 1) /
        (Complex.exp (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
          (defocPhiParam W 0 : ℂ)) + 1)) := by
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext a; fin_cases a; simp
  rw [defocNPhaseSol_def, defocTauG_def, defocTauF_def, Matrix.det_fin_one, Matrix.det_fin_one,
    defocMatrixG_def, defocMatrixF_def, Matrix.of_apply, Matrix.of_apply, defocZetaEntry_def,
    phaseTheta_toNPhaseParams, defocDeltaParam_def, herase]
  simp only [↓reduceIte, Finset.sum_empty, mul_zero, add_zero]
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hv_cancel : ((W.v 0 - W.v 0 + W.k 0 + W.k 0 : ℝ) : ℂ) = 2 * (W.k 0 : ℂ) := by
    push_cast; ring
  have hexp_psi :
      Complex.exp ((defocPsiParam W 0 - defocPhiParam W 0 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ))) +
            (defocPhiParam W 0 : ℂ)) =
        Complex.exp (-Complex.I * (W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ)) +
          (defocPsiParam W 0 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hv_cancel, mul_div_assoc', hexp_psi]
  field_simp [hk0c]

/-- Squared modulus `(3.11b)` of the defocusing one-phase solution:
`|u(x, t)|^2 = 1 - k_1 \sinh(\tilde{\phi}_1) / (\cos(k_1 \xi_1) + \cosh(\tilde{\phi}_1))`. -/
theorem defocOnePhaseSol_normSq_eq {W : WaveParams 1}
    (hW : IsAdmissibleDefocusingWaveParams W) (x t : ℝ) :
    Complex.normSq (defocNPhaseSol W x t) =
      1 - W.k 0 * Real.sinh (defocPhiParam W 0) /
        (Real.cos (W.k 0 * (x - W.v 0 * t - W.x0 0)) + Real.cosh (defocPhiParam W 0)) := by
  have hk0_pos : 0 < W.k 0 := hW.k_pos 0
  have hk0_ne : W.k 0 ≠ 0 := ne_of_gt hk0_pos
  have hv_sub_ne : W.v 0 - W.k 0 ≠ 0 := ne_of_lt (hW.v_sub_k_neg 0)
  have hv_add_ne : W.v 0 + W.k 0 ≠ 0 := ne_of_lt (hW.v_add_k_neg 0)
  have hv_sub2_ne : W.v 0 - W.k 0 + 2 ≠ 0 := ne_of_gt (hW.v_sub_k_add_two_pos 0)
  rw [defocOnePhaseSol_eq hk0_ne, map_mul, map_div₀, normSq_defocG0Coeff hW, defocG0NormSq_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  set θ : ℝ := W.k 0 * (x - W.v 0 * t - W.x0 0)
  have harg_psi :
      -Complex.I * (W.k 0 : ℂ) * ((x : ℂ) - (W.v 0 : ℂ) * (t : ℂ) - (W.x0 0 : ℂ)) +
        (defocPsiParam W 0 : ℂ) =
      -Complex.I * (θ : ℂ) + (defocPsiParam W 0 : ℂ) := by
    dsimp [θ]; push_cast; ring
  have harg_phi :
      -Complex.I * (W.k 0 : ℂ) * ((x : ℂ) - (W.v 0 : ℂ) * (t : ℂ) - (W.x0 0 : ℂ)) +
        (defocPhiParam W 0 : ℂ) =
      -Complex.I * (θ : ℂ) + (defocPhiParam W 0 : ℂ) := by
    dsimp [θ]; push_cast; ring
  rw [harg_psi, harg_phi, normSq_exp_neg_I_mul_add_add_one, normSq_exp_neg_I_mul_add_add_one]
  have hphi_ne : defocPhiParam W 0 ≠ 0 := by
    intro h0
    have he := exp_two_mul_defocPhiParam hW 0
    rw [h0, mul_zero, Real.exp_zero] at he
    have hcross : (W.v 0 - W.k 0 + 2) * (W.v 0 + W.k 0) =
        (W.v 0 + W.k 0 + 2) * (W.v 0 - W.k 0) := by
      field_simp [hv_sub2_ne, hv_add_ne] at he
      linarith
    linarith
  have hcos_cosh : 0 < Real.cos θ + Real.cosh (defocPhiParam W 0) := by
    have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have h2 : 1 < Real.cosh (defocPhiParam W 0) := one_lt_cosh_of_ne_zero hphi_ne
    linarith
  have he_phi : Real.exp (2 * defocPhiParam W 0) =
      ((W.v 0 + W.k 0 + 2) * (W.v 0 - W.k 0)) /
        ((W.v 0 - W.k 0 + 2) * (W.v 0 + W.k 0)) := exp_two_mul_defocPhiParam hW 0
  have he_psi : Real.exp (defocPsiParam W 0) =
      ((W.v 0 + W.k 0) / (W.v 0 - W.k 0)) * Real.exp (defocPhiParam W 0) := exp_defocPsiParam hW 0
  have he2_psi : Real.exp (2 * defocPsiParam W 0) = Real.exp (defocPsiParam W 0) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have he2_phi : Real.exp (2 * defocPhiParam W 0) = Real.exp (defocPhiParam W 0) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hexp_ne : Real.exp (defocPhiParam W 0) ≠ 0 := Real.exp_ne_zero _
  rw [he2_psi, he_psi, ← two_mul_exp_mul_cos_add_cosh, Real.sinh_eq, Real.exp_neg]
  have hsq_phi : Real.exp (defocPhiParam W 0) ^ 2 =
      ((W.v 0 + W.k 0 + 2) * (W.v 0 - W.k 0)) /
        ((W.v 0 - W.k 0 + 2) * (W.v 0 + W.k 0)) := by
    rw [← he2_phi, he_phi]
  have hden_ne :
      (Real.exp (2 * defocPhiParam W 0) +
        2 * Real.exp (defocPhiParam W 0) * Real.cos θ + 1) ≠ 0 := by
    rw [← two_mul_exp_mul_cos_add_cosh]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hexp_ne) (ne_of_gt hcos_cosh)
  rw [he2_phi] at hden_ne
  set e : ℝ := Real.exp (defocPhiParam W 0)
  have hc_eq : 2 * e * (Real.cos θ + Real.cosh (defocPhiParam W 0)) =
      e ^ 2 + 2 * e * Real.cos θ + 1 := by
    rw [← he2_phi]
    exact two_mul_exp_mul_cos_add_cosh θ (defocPhiParam W 0)
  field_simp [hv_sub_ne, hv_add_ne, hv_sub2_ne, ne_of_gt hcos_cosh, hexp_ne, hden_ne]
  rw [show e * 2 * (Real.cos θ + Real.cosh (defocPhiParam W 0)) =
    2 * e * (Real.cos θ + Real.cosh (defocPhiParam W 0)) by ring, hc_eq]
  have hcross :
      ((W.v 0 - W.k 0) * (W.v 0 + W.k 0) * (1 - W.k 0) - (W.v 0 + W.k 0) ^ 2) * e ^ 2 +
        ((W.v 0 - W.k 0) * (W.v 0 + W.k 0) * (1 + W.k 0) - (W.v 0 - W.k 0) ^ 2) = 0 := by
    rw [hsq_phi]
    field_simp [hv_sub_ne, hv_add_ne, hv_sub2_ne]
    ring
  linear_combination -hcross

/-- When `v_1 = -1` (so `0 < k_1 < 1`), the defocusing one-phase solution attains the minimum
modulus `0` at phase `k_1 \xi_1 = \pi` (`\cos(k_1 \xi_1) = -1`) regardless of `k_1`. -/
theorem defocOnePhaseSol_eq_zero_at_pi_of_v_eq_neg_one {W : WaveParams 1}
    (hW : IsAdmissibleDefocusingWaveParams W) (hv0 : W.v 0 = -1) (t : ℝ) :
    defocNPhaseSol W ((W.v 0 * t + W.x0 0 + Real.pi / W.k 0 : ℝ) : ℂ) (t : ℂ) = 0 := by
  have hk0_pos : 0 < W.k 0 := hW.k_pos 0
  have hk0_ne : W.k 0 ≠ 0 := ne_of_gt hk0_pos
  have hk0_lt_one : W.k 0 < 1 := by linarith [hW.v_add_k_neg 0]
  rw [← Complex.normSq_eq_zero, defocOnePhaseSol_normSq_eq hW]
  have htheta :
      W.k 0 * (W.v 0 * t + W.x0 0 + Real.pi / W.k 0 - W.v 0 * t - W.x0 0) = Real.pi := by
    have hdiff : W.v 0 * t + W.x0 0 + Real.pi / W.k 0 - W.v 0 * t - W.x0 0 = Real.pi / W.k 0 := by
      ring
    rw [hdiff, mul_div_cancel₀ _ hk0_ne]
  rw [htheta, Real.cos_pi, Real.sinh_eq, Real.cosh_eq]
  have hexp_sq : Real.exp (2 * defocPhiParam W 0) = ((1 + W.k 0) / (1 - W.k 0)) ^ 2 := by
    rw [exp_two_mul_defocPhiParam hW 0, hv0]
    have hnum : (-1 + W.k 0 + 2) * (-1 - W.k 0) = -(1 + W.k 0) ^ 2 := by ring
    have hden : (-1 - W.k 0 + 2) * (-1 + W.k 0) = -(1 - W.k 0) ^ 2 := by ring
    rw [hnum, hden, neg_div_neg_eq, div_pow]
  have hexp : Real.exp (defocPhiParam W 0) = (1 + W.k 0) / (1 - W.k 0) := by
    have h2 : Real.exp (defocPhiParam W 0) ^ 2 = ((1 + W.k 0) / (1 - W.k 0)) ^ 2 := by
      rw [← hexp_sq, two_mul, Real.exp_add, sq]
    nlinarith [Real.exp_pos (defocPhiParam W 0),
      show 0 < (1 + W.k 0) / (1 - W.k 0) from div_pos (by linarith) (by linarith)]
  rw [Real.exp_neg, hexp]
  have h1mk : 1 - W.k 0 ≠ 0 := ne_of_gt (by linarith)
  have h1pk : 1 + W.k 0 ≠ 0 := ne_of_gt (by linarith)
  field_simp [hk0_ne, h1mk, h1pk]
  ring
  rw [← mul_pow, mul_inv_cancel₀ hk0_ne, one_pow, sub_self]

/-! ### Section 3.2.2: Two-phase solution (`N = 2`, `(3.12)`–`(3.15)`) -/

/-- Explicit two-phase denominator tau-function `(3.13a)` for `N = 2`:
`f = \zeta_1 \zeta_2 + \zeta_1 / k_2 + \zeta_2 / k_1 +`
`(1 / (k_1 k_2)) ((v_1 - v_2)^2 - (k_1 - k_2)^2) / ((v_1 - v_2)^2 - (k_1 + k_2)^2)`. -/
theorem twoPhaseTauF_eq {W : WaveParams 2} (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0)
    (hden : (W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 ≠ 0) (x t : ℂ) :
    tauF W.toNPhaseParams x t =
      zetaEntry W.toNPhaseParams 0 x t * zetaEntry W.toNPhaseParams 1 x t +
        zetaEntry W.toNPhaseParams 0 x t / (W.k 1 : ℂ) +
        zetaEntry W.toNPhaseParams 1 x t / (W.k 0 : ℂ) +
        (1 / ((W.k 0 : ℂ) * (W.k 1 : ℂ))) *
          ((((W.v 0 - W.v 1) ^ 2 - (W.k 0 - W.k 1) ^ 2 : ℝ) : ℂ) /
            (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ)) := by
  rw [tauF_def, det_fin2_eq, matrixF_toNPhaseParams]
  simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hk1c : (W.k 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk1
  obtain ⟨h00, h11, hprod_den⟩ := twoPhase_den_identities W
  have hdenc : (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  rw [h00, h11, div_mul_div_comm, hprod_den]
  push_cast at hdenc ⊢
  field_simp [hk0c, hk1c, hdenc]
  ring

/-- Explicit two-phase determinant `\det G` `(3.13b)` for `N = 2` (correcting the printed sign
of `v_1 - v_2` to `v_2 - v_1` in the numerator):
`\det G = \zeta_2 + (1 / k_2) (v_2 - v_1 + k_1 - k_2) / (v_2 - v_1 + k_1 + k_2)`. -/
theorem twoPhaseMatrixG_det_eq {W : WaveParams 2} (hk1 : W.k 1 ≠ 0)
    (hden : W.v 1 - W.v 0 + W.k 0 + W.k 1 ≠ 0) (x t : ℂ) :
    (matrixG W.toNPhaseParams x t).det =
      zetaEntry W.toNPhaseParams 1 x t +
        (1 / (W.k 1 : ℂ)) *
          (((W.v 1 - W.v 0 + W.k 0 - W.k 1 : ℝ) : ℂ) /
            ((W.v 1 - W.v 0 + W.k 0 + W.k 1 : ℝ) : ℂ)) := by
  rw [det_fin2_eq, matrixG_toNPhaseParams]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_add]
  have hk1c : (W.k 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk1
  have h11 := (twoPhase_den_identities W).2.1
  have hdenc : ((W.v 1 - W.v 0 + W.k 0 + W.k 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  rw [h11]
  push_cast at hdenc ⊢
  have h10 : ((W.v 1 : ℂ) - (W.v 0 : ℂ) + (W.k 1 : ℂ) + (W.k 0 : ℂ)) =
      ((W.v 1 : ℂ) - (W.v 0 : ℂ) + (W.k 0 : ℂ) + (W.k 1 : ℂ)) := by ring
  rw [h10]
  field_simp [hk1c, hdenc]
  ring

/-- Explicit two-phase numerator tau-function `g(x, t) = g_0 \det G(x, t)` `(3.12a)`, `(3.13b)`. -/
theorem twoPhaseTauG_eq {W : WaveParams 2} (hk1 : W.k 1 ≠ 0)
    (hden : W.v 1 - W.v 0 + W.k 0 + W.k 1 ≠ 0) (x t : ℂ) :
    tauG W.toNPhaseParams x t =
      g0Coeff W.toNPhaseParams *
        (zetaEntry W.toNPhaseParams 1 x t +
          (1 / (W.k 1 : ℂ)) *
            (((W.v 1 - W.v 0 + W.k 0 - W.k 1 : ℝ) : ℂ) /
              ((W.v 1 - W.v 0 + W.k 0 + W.k 1 : ℝ) : ℂ))) := by
  rw [tauG_def, twoPhaseMatrixG_det_eq hk1 hden]

/-- Explicit two-phase squared amplitude factor `|g_0|^2` `(3.13c)`:
`|g_0|^2 = (v_2 + k_2) (e^{2 k_1 \rho} - 1) / (k_1 (v_2 - k_2))`. -/
theorem twoPhaseG0NormSq_eq {W : WaveParams 2} (hv0 : W.v 0 = -W.k 0) (hk0 : W.k 0 ≠ 0) :
    g0NormSq W.toNPhaseParams =
      ((W.v 1 + W.k 1) / (W.k 0 * (W.v 1 - W.k 1))) * (Real.exp (2 * W.k 0 * W.ρ) - 1) := by
  rw [g0NormSq_toNPhaseParams hv0 hk0]
  simp only [Nat.reduceSub, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero,
    zero_add, Finset.prod_singleton, Fin.mk_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Individual wave temporal period `T_j = 2\pi / (k_j |v_j|)` (Section 3.2.2). -/
@[expose] def waveTemporalPeriod {N : ℕ} (W : WaveParams N) (j : Fin N) : ℝ :=
  2 * Real.pi / (W.k j * |W.v j|)

theorem waveTemporalPeriod_def {N : ℕ} (W : WaveParams N) (j : Fin N) :
    waveTemporalPeriod W j = 2 * Real.pi / (W.k j * |W.v j|) := rfl

/-- Advancing `t` by the `j`-th wave temporal period `T_j = 2\pi / (k_j |v_j|)` leaves `\zeta_j`
(and `\tilde{\zeta}_j`) invariant. -/
theorem zetaEntry_add_waveTemporalPeriod {N : ℕ} [NeZero N] (W : WaveParams N) (j : Fin N)
    (hk : W.k j ≠ 0) (hv : W.v j ≠ 0) (x t : ℂ) :
    zetaEntry W.toNPhaseParams j x (t + (waveTemporalPeriod W j : ℂ)) =
      zetaEntry W.toNPhaseParams j x t := by
  rw [zetaEntry_toNPhaseParams, zetaEntry_toNPhaseParams,
    phaseTheta_toNPhaseParams, phaseTheta_toNPhaseParams, waveTemporalPeriod_def]
  congr 1
  have hkc : (W.k j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hvc : (W.v j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · have habs : |W.v j| = -W.v j := abs_of_neg hv_neg
    rw [habs]
    have hshift :
        -Complex.I * ((W.k j : ℂ) *
            (x - (W.v j : ℂ) * (t + ((2 * Real.pi / (W.k j * -W.v j) : ℝ) : ℂ)) -
              (W.x0 j : ℂ))) +
          (deltaParam W.toNPhaseParams j : ℂ) =
        (-Complex.I * ((W.k j : ℂ) * (x - (W.v j : ℂ) * t - (W.x0 j : ℂ))) +
          (deltaParam W.toNPhaseParams j : ℂ)) +
          ((-1 : ℤ) * (2 * Real.pi * Complex.I)) := by
      push_cast
      field_simp [hkc, hvc]
      ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have habs : |W.v j| = W.v j := abs_of_pos hv_pos
    rw [habs]
    have hshift :
        -Complex.I * ((W.k j : ℂ) *
            (x - (W.v j : ℂ) * (t + ((2 * Real.pi / (W.k j * W.v j) : ℝ) : ℂ)) -
              (W.x0 j : ℂ))) +
          (deltaParam W.toNPhaseParams j : ℂ) =
        (-Complex.I * ((W.k j : ℂ) * (x - (W.v j : ℂ) * t - (W.x0 j : ℂ))) +
          (deltaParam W.toNPhaseParams j : ℂ)) +
          ((1 : ℤ) * (2 * Real.pi * Complex.I)) := by
      push_cast
      field_simp [hkc, hvc]
      ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact two-phase recurrence time `T_R = 2\pi (k_2 - k_1) / (k_1 k_2 |v_2 - v_1|)`
(Section 3.2.2). -/
@[expose] def twoPhaseRecurrenceTime (W : WaveParams 2) : ℝ :=
  2 * Real.pi * (W.k 1 - W.k 0) / (W.k 0 * W.k 1 * |W.v 1 - W.v 0|)

theorem twoPhaseRecurrenceTime_def (W : WaveParams 2) :
    twoPhaseRecurrenceTime W =
      2 * Real.pi * (W.k 1 - W.k 0) / (W.k 0 * W.k 1 * |W.v 1 - W.v 0|) := rfl

/-- Accompanying spatial phase shift `\Delta x = 2\pi (k_2 v_2 - k_1 v_1) / (k_1 k_2 |v_2 - v_1|)`
solving `\theta_1(x + \Delta x, t + T_R) - \theta_1(x, t) = \pm 2\pi` and
`\theta_2(x + \Delta x, t + T_R) - \theta_2(x, t) = \pm 2\pi`. -/
@[expose] def twoPhaseRecurrenceShift (W : WaveParams 2) : ℝ :=
  2 * Real.pi * (W.k 1 * W.v 1 - W.k 0 * W.v 0) / (W.k 0 * W.k 1 * |W.v 1 - W.v 0|)

theorem twoPhaseRecurrenceShift_def (W : WaveParams 2) :
    twoPhaseRecurrenceShift W =
      2 * Real.pi * (W.k 1 * W.v 1 - W.k 0 * W.v 0) / (W.k 0 * W.k 1 * |W.v 1 - W.v 0|) := rfl

private theorem twoPhase_phase_increments (W : WaveParams 2)
    (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0) (hv : W.v 0 ≠ W.v 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      W.k 0 * (twoPhaseRecurrenceShift W - W.v 0 * twoPhaseRecurrenceTime W) =
        2 * Real.pi * (s : ℝ) ∧
      W.k 1 * (twoPhaseRecurrenceShift W - W.v 1 * twoPhaseRecurrenceTime W) =
        2 * Real.pi * (s : ℝ) := by
  have hv_sub_ne : W.v 1 - W.v 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  rcases lt_or_gt_of_ne hv_sub_ne with hv_neg | hv_pos
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [twoPhaseRecurrenceShift_def, twoPhaseRecurrenceTime_def, abs_of_neg hv_neg]
      push_cast
      field_simp [hk0, hk1, hv_sub_ne]
      ring
    · rw [twoPhaseRecurrenceShift_def, twoPhaseRecurrenceTime_def, abs_of_neg hv_neg]
      push_cast
      field_simp [hk0, hk1, hv_sub_ne]
      ring
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [twoPhaseRecurrenceShift_def, twoPhaseRecurrenceTime_def, abs_of_pos hv_pos]
      push_cast
      field_simp [hk0, hk1, hv_sub_ne]
      ring
    · rw [twoPhaseRecurrenceShift_def, twoPhaseRecurrenceTime_def, abs_of_pos hv_pos]
      push_cast
      field_simp [hk0, hk1, hv_sub_ne]
      ring

/-- Exact recurrence property of the two-phase solution at `t + T_R` with spatial phase shift
`\Delta x`: `u(x + \Delta x, t + T_R) = u(x, t)`, hence
`|u(x + \Delta x, t + T_R)|^2 = |u(x, t)|^2` (Section 3.2.2). -/
theorem nPhaseSol_twoPhase_recurrence (W : WaveParams 2)
    (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0) (hv : W.v 0 ≠ W.v 1) (x t : ℂ) :
    nPhaseSol W.toNPhaseParams
        (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
      nPhaseSol W.toNPhaseParams x t := by
  obtain ⟨s, _, hs0, hs1⟩ := twoPhase_phase_increments W hk0 hk1 hv
  have hzeta (j : Fin 2) :
      zetaEntry W.toNPhaseParams j
          (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
        zetaEntry W.toNPhaseParams j x t := by
    rw [zetaEntry_toNPhaseParams, zetaEntry_toNPhaseParams,
      phaseTheta_toNPhaseParams, phaseTheta_toNPhaseParams]
    congr 1
    fin_cases j
    · simp only [Fin.zero_eta]
      have hs0c :
          (W.k 0 : ℂ) * ((twoPhaseRecurrenceShift W : ℂ) -
            (W.v 0 : ℂ) * (twoPhaseRecurrenceTime W : ℂ)) =
          2 * (Real.pi : ℂ) * (s : ℂ) := by
        exact_mod_cast hs0
      have harg :
          -Complex.I * ((W.k 0 : ℂ) *
              (x + (twoPhaseRecurrenceShift W : ℂ) -
                (W.v 0 : ℂ) * (t + (twoPhaseRecurrenceTime W : ℂ)) - (W.x0 0 : ℂ))) +
            (deltaParam W.toNPhaseParams 0 : ℂ) =
          (-Complex.I * ((W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ))) +
            (deltaParam W.toNPhaseParams 0 : ℂ)) +
            ((-s : ℤ) * (2 * Real.pi * Complex.I)) := by
        push_cast
        linear_combination -Complex.I * hs0c
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp only [Fin.mk_one]
      have hs1c :
          (W.k 1 : ℂ) * ((twoPhaseRecurrenceShift W : ℂ) -
            (W.v 1 : ℂ) * (twoPhaseRecurrenceTime W : ℂ)) =
          2 * (Real.pi : ℂ) * (s : ℂ) := by
        exact_mod_cast hs1
      have harg :
          -Complex.I * ((W.k 1 : ℂ) *
              (x + (twoPhaseRecurrenceShift W : ℂ) -
                (W.v 1 : ℂ) * (t + (twoPhaseRecurrenceTime W : ℂ)) - (W.x0 1 : ℂ))) +
            (deltaParam W.toNPhaseParams 1 : ℂ) =
          (-Complex.I * ((W.k 1 : ℂ) * (x - (W.v 1 : ℂ) * t - (W.x0 1 : ℂ))) +
            (deltaParam W.toNPhaseParams 1 : ℂ)) +
            ((-s : ℤ) * (2 * Real.pi * Complex.I)) := by
        push_cast
        linear_combination -Complex.I * hs1c
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hF :
      matrixF W.toNPhaseParams
          (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
        matrixF W.toNPhaseParams x t := by
    ext j l
    rw [matrixF_toNPhaseParams, matrixF_toNPhaseParams]
    simp only [Matrix.of_apply, hzeta]
  rw [nPhaseSol_def, nPhaseSol_def, tauG_def, tauG_def, tauF_def, tauF_def,
    matrixG_def, matrixG_def, hF]

theorem normSq_nPhaseSol_twoPhase_recurrence (W : WaveParams 2)
    (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0) (hv : W.v 0 ≠ W.v 1) (x t : ℝ) :
    Complex.normSq (nPhaseSol W.toNPhaseParams
        ((x + twoPhaseRecurrenceShift W : ℝ) : ℂ) ((t + twoPhaseRecurrenceTime W : ℝ) : ℂ)) =
      Complex.normSq (nPhaseSol W.toNPhaseParams (x : ℂ) (t : ℂ)) := by
  have h := nPhaseSol_twoPhase_recurrence W hk0 hk1 hv (x : ℂ) (t : ℂ)
  push_cast at h ⊢
  rw [h]

/-- Explicit defocusing two-phase denominator tau-function `(3.15a)` for `N = 2`. -/
theorem defocTwoPhaseTauF_eq {W : WaveParams 2} (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0)
    (hden : (W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 ≠ 0) (x t : ℂ) :
    defocTauF W x t =
      defocZetaEntry W 0 x t * defocZetaEntry W 1 x t +
        defocZetaEntry W 0 x t / (W.k 1 : ℂ) +
        defocZetaEntry W 1 x t / (W.k 0 : ℂ) +
        (1 / ((W.k 0 : ℂ) * (W.k 1 : ℂ))) *
          ((((W.v 0 - W.v 1) ^ 2 - (W.k 0 - W.k 1) ^ 2 : ℝ) : ℂ) /
            (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ)) := by
  rw [defocTauF_def, det_fin2_eq, defocMatrixF_def]
  simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have hk1c : (W.k 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk1
  obtain ⟨h00, h11, hprod_den⟩ := twoPhase_den_identities W
  have hdenc : (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  rw [h00, h11, div_mul_div_comm, hprod_den]
  push_cast at hdenc ⊢
  field_simp [hk0c, hk1c, hdenc]
  ring

/-- Explicit defocusing two-phase determinant `\det G` `(3.15b)` for `N = 2`. -/
theorem defocTwoPhaseMatrixG_det_eq {W : WaveParams 2}
    (hW : IsAdmissibleDefocusingWaveParams W)
    (hden : (W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 ≠ 0) (x t : ℂ) :
    (defocMatrixG W x t).det =
      (((W.v 0 + W.k 0) * (W.v 1 + W.k 1) : ℝ) : ℂ) /
          (((W.v 0 - W.k 0) * (W.v 1 - W.k 1) : ℝ) : ℂ) *
        (defocZetaEntry W 0 x t * defocZetaEntry W 1 x t) +
      ((W.v 0 + W.k 0 : ℝ) : ℂ) / ((W.v 0 - W.k 0 : ℝ) : ℂ) *
        (defocZetaEntry W 0 x t / (W.k 1 : ℂ)) +
      ((W.v 1 + W.k 1 : ℝ) : ℂ) / ((W.v 1 - W.k 1 : ℝ) : ℂ) *
        (defocZetaEntry W 1 x t / (W.k 0 : ℂ)) +
      (1 / ((W.k 0 : ℂ) * (W.k 1 : ℂ))) *
        ((((W.v 0 - W.v 1) ^ 2 - (W.k 0 - W.k 1) ^ 2 : ℝ) : ℂ) /
          (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ)) := by
  have hk0c : (W.k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hW.k_pos 0))
  have hk1c : (W.k 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hW.k_pos 1))
  have hv0_ne : ((W.v 0 - W.k 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_lt (hW.v_sub_k_neg 0))
  have hv1_ne : ((W.v 1 - W.k 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_lt (hW.v_sub_k_neg 1))
  rw [det_fin2_eq, defocMatrixG_def]
  simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  have ha0 :
      Complex.exp ((defocPsiParam W 0 - defocPhiParam W 0 : ℝ) : ℂ) =
        ((W.v 0 + W.k 0 : ℝ) : ℂ) / ((W.v 0 - W.k 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, exp_defocPsiParam_sub_defocPhiParam hW 0]
    push_cast; rfl
  have ha1 :
      Complex.exp ((defocPsiParam W 1 - defocPhiParam W 1 : ℝ) : ℂ) =
        ((W.v 1 + W.k 1 : ℝ) : ℂ) / ((W.v 1 - W.k 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, exp_defocPsiParam_sub_defocPhiParam hW 1]
    push_cast; rfl
  obtain ⟨h00, h11, hprod_den⟩ := twoPhase_den_identities W
  have hdenc : (((W.v 0 - W.v 1) ^ 2 - (W.k 0 + W.k 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  rw [ha0, ha1, h00, h11, div_mul_div_comm, hprod_den]
  push_cast at hv0_ne hv1_ne hdenc ⊢
  field_simp [hk0c, hk1c, hv0_ne, hv1_ne, hdenc]
  ring

/-- Explicit defocusing two-phase squared amplitude factor `|g_0|^2` `(3.15c)`:
`|g_0|^2 = ((v_1 - k_1)(v_2 - k_2)) / ((v_1 + k_1)(v_2 + k_2))`. -/
theorem defocTwoPhaseG0NormSq_eq (W : WaveParams 2) :
    defocG0NormSq W =
      ((W.v 0 - W.k 0) * (W.v 1 - W.k 1)) / ((W.v 0 + W.k 0) * (W.v 1 + W.k 1)) := by
  rw [defocG0NormSq_def, Fin.prod_univ_two, div_mul_div_comm]

/-- Exact recurrence property of the defocusing two-phase solution `(3.14)` at `t + T_R` with
spatial phase shift `\Delta x` (Section 3.2.2, Figure 3). -/
theorem defocNPhaseSol_twoPhase_recurrence (W : WaveParams 2)
    (hk0 : W.k 0 ≠ 0) (hk1 : W.k 1 ≠ 0) (hv : W.v 0 ≠ W.v 1) (x t : ℂ) :
    defocNPhaseSol W
        (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
      defocNPhaseSol W x t := by
  obtain ⟨s, _, hs0, hs1⟩ := twoPhase_phase_increments W hk0 hk1 hv
  have hzeta (j : Fin 2) :
      defocZetaEntry W j
          (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
        defocZetaEntry W j x t := by
    rw [defocZetaEntry_def, defocZetaEntry_def,
      phaseTheta_toNPhaseParams, phaseTheta_toNPhaseParams]
    congr 1
    fin_cases j
    · simp only [Fin.zero_eta]
      have hs0c :
          (W.k 0 : ℂ) * ((twoPhaseRecurrenceShift W : ℂ) -
            (W.v 0 : ℂ) * (twoPhaseRecurrenceTime W : ℂ)) =
          2 * (Real.pi : ℂ) * (s : ℂ) := by
        exact_mod_cast hs0
      have harg :
          -Complex.I * ((W.k 0 : ℂ) *
              (x + (twoPhaseRecurrenceShift W : ℂ) -
                (W.v 0 : ℂ) * (t + (twoPhaseRecurrenceTime W : ℂ)) - (W.x0 0 : ℂ))) +
            (defocDeltaParam W 0 : ℂ) =
          (-Complex.I * ((W.k 0 : ℂ) * (x - (W.v 0 : ℂ) * t - (W.x0 0 : ℂ))) +
            (defocDeltaParam W 0 : ℂ)) +
            ((-s : ℤ) * (2 * Real.pi * Complex.I)) := by
        push_cast
        linear_combination -Complex.I * hs0c
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · simp only [Fin.mk_one]
      have hs1c :
          (W.k 1 : ℂ) * ((twoPhaseRecurrenceShift W : ℂ) -
            (W.v 1 : ℂ) * (twoPhaseRecurrenceTime W : ℂ)) =
          2 * (Real.pi : ℂ) * (s : ℂ) := by
        exact_mod_cast hs1
      have harg :
          -Complex.I * ((W.k 1 : ℂ) *
              (x + (twoPhaseRecurrenceShift W : ℂ) -
                (W.v 1 : ℂ) * (t + (twoPhaseRecurrenceTime W : ℂ)) - (W.x0 1 : ℂ))) +
            (defocDeltaParam W 1 : ℂ) =
          (-Complex.I * ((W.k 1 : ℂ) * (x - (W.v 1 : ℂ) * t - (W.x0 1 : ℂ))) +
            (defocDeltaParam W 1 : ℂ)) +
            ((-s : ℤ) * (2 * Real.pi * Complex.I)) := by
        push_cast
        linear_combination -Complex.I * hs1c
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hF :
      defocMatrixF W
          (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
        defocMatrixF W x t := by
    ext j l
    rw [defocMatrixF_def, defocMatrixF_def]
    simp only [Matrix.of_apply, hzeta]
  have hG :
      defocMatrixG W
          (x + (twoPhaseRecurrenceShift W : ℂ)) (t + (twoPhaseRecurrenceTime W : ℂ)) =
        defocMatrixG W x t := by
    ext j l
    rw [defocMatrixG_def, defocMatrixG_def]
    simp only [Matrix.of_apply, hzeta]
  rw [defocNPhaseSol_def, defocNPhaseSol_def, defocTauG_def, defocTauG_def,
    defocTauF_def, defocTauF_def, hF, hG]

end

end

end Papers.arxiv_2302_05108
