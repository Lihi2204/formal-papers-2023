module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_04183.BoussinesqHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Wave Mode Expansion, Spatial Diagonalization, and Modal Energy Evolution

Formalizes the wave mode decomposition `α = (σ, k)` for two-dimensional internal gravity waves
in the Boussinesq approximation (`eq:lin eigen`, `eq:omega`, `eq:energy z`, `eq:z`, `eq:PM z`,
`eq: energy cont`), including:
- Branch signs `σ ∈ {+1, -1}` (right-going and left-going waves) and the dispersion relation
  `ω_{(σ, k)} = σ N cos θ_k = σ N k_x / ‖k‖`, its oddness in `k`, and degree-`0` homogeneity.
- Linear eigenvector problem `-i ω_α D e_α = N² [[0, 1], [1, 0]] ∂_x e_α` and `D`-orthonormality,
  plus spatial Fourier eigenfunctions `e_α(x) = (1 / L) e_α exp(i k · x)` on `[0, L]²` for periodic
  lattice wavevectors `k ∈ (2π ℤ / L)²`.
- Reality condition `Z_{(σ, -k)} = Z_{(σ, k)}^*`, finite-mode real smooth periodic fields
  `(ψ, η) : PeriodicScalar2D L × PeriodicScalar2D L`, trigonometric orthogonality on `[0, L]²`,
  exact diagonalization of energy `E = ∑_α |Z_α|²` (`eq:energy z`), and exact diagonalization of
  pseudomomentum `P = (1 / 2) ∑_α s_α |Z_α|²` (`eq:PM z`, together with a single-mode witness
  showing the `1 / 2` factor relative to `eq:pm` and `eq:energy z`).
- Exact modal energy evolution `dE_α/dt = ∑_{β, γ} V_α^{β γ} Re(Z_α^* Z_β^* Z_γ^*)` for the
  quadratic amplitude ODE `Z_{α, t} + i ω_α Z_α = (1/2) ∑_{β, γ} V_α^{β γ} Z_β^* Z_γ^*`.

## Main declarations
- `Papers.arxiv_2311_04183.WaveBranch`, `Papers.arxiv_2311_04183.WaveMode2D`: wave branch
  `σ = ±1` and mode multi-index `α = (σ, k)` with `k ∈ EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2311_04183.boussinesqDispersion`, `Papers.arxiv_2311_04183.horizontalSlowness`,
  `Papers.arxiv_2311_04183.verticalSlowness`: dispersion relation `ω_α` (`eq:omega`) and
  horizontal/vertical slownesses `s_α = k_x / ω_α`, `s_α^z = k_z / ω_α`.
- `Papers.arxiv_2311_04183.boussinesqEigenvector`,
  `Papers.arxiv_2311_04183.boussinesq_linear_eigenproblem`,
  `Papers.arxiv_2311_04183.boussinesq_eigenvector_orthonormal`: linear spectral problem
  (`eq:lin eigen`) and `D`-orthogonality.
- `Papers.arxiv_2311_04183.IsPeriodicWavevector`,
  `Papers.arxiv_2311_04183.modalPsiField`, `Papers.arxiv_2311_04183.modalEtaField`,
  `Papers.arxiv_2311_04183.boussinesqEnergy_modal_eq`,
  `Papers.arxiv_2311_04183.boussinesqPseudomomentum_modal_eq`: spatial Fourier wave expansion
  on `[0, L]²` diagonalizing `boussinesqEnergy` (`eq:energy z`) and `boussinesqPseudomomentum`
  (`eq:PM z`).
- `Papers.arxiv_2311_04183.modal_energy_deriv`: exact modal energy time derivative
  (`eq: energy cont`).

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 270–311:
  `eq:lin eigen`, `eq:omega`, `eq:energy z`, `eq:z`, `eq:PM z`, and `eq: energy cont`.

## Formalization Notes
- In `eq:PM z` (`main.tex` line 300), the printed formula `P = ∑_α s_α Z_α Z_α^*` omits a factor
  of `1 / 2` relative to `E = ∑_α Z_α Z_α^*` (`eq:energy z`), `P = ∫ η Δψ = ⟪D φ, C D φ⟫`
  (`eq:pm`, where `C = -(1 / (2 N²)) [[0, 1], [1, 0]]`), and `s_α = k_x / ω_α`: because
  `C D e_α = (s_α / 2) e_α`, `⟪D e_α, C D e_α⟫ = s_α / 2` when `⟪e_α, D e_α⟫ = 1`. Proved in
  `boussinesqPseudomomentum_modal_eq` and witnessed on a non-degenerate periodic mode in
  `boussinesqPseudomomentum_printed_sum_discrepancy` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2311_04183

open Complex

/-- Wave propagation branch `σ ∈ {+1, -1}` distinguishing right-going (`+1`) and left-going (`-1`)
internal gravity waves (`main.tex` line 278). -/
inductive WaveBranch where
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Numerical sign `σ ∈ {+1, -1}` associated with a `WaveBranch`. -/
def WaveBranch.sign : WaveBranch → ℝ
  | .plus => 1
  | .minus => -1

@[simp]
lemma WaveBranch.sign_plus : WaveBranch.plus.sign = 1 := by
  unfold WaveBranch.sign; rfl

@[simp]
lemma WaveBranch.sign_minus : WaveBranch.minus.sign = -1 := by
  unfold WaveBranch.sign; rfl

@[simp]
lemma WaveBranch.sign_sq (σ : WaveBranch) : σ.sign ^ 2 = 1 := by
  cases σ <;> norm_num

@[simp]
lemma WaveBranch.sign_mul_self (σ : WaveBranch) : σ.sign * σ.sign = 1 := by
  cases σ <;> norm_num

lemma WaveBranch.sign_ne_zero (σ : WaveBranch) : σ.sign ≠ 0 := by
  cases σ <;> norm_num

/-- Wave mode multi-index `α = (σ, k)` in the vertical `xz`-plane (`EuclideanSpace ℝ (Fin 2)`). -/
structure WaveMode2D where
  /-- Branch choice `σ = ±1`. -/
  branch : WaveBranch
  /-- Two-dimensional wave vector `k = (k_x, k_z)`. -/
  k : EuclideanSpace ℝ (Fin 2)

/-- Wavenumber modulus `K_α = ‖k_α‖`. -/
noncomputable def WaveMode2D.wavenumber (α : WaveMode2D) : ℝ :=
  ‖α.k‖

lemma WaveMode2D.wavenumber_def (α : WaveMode2D) : α.wavenumber = ‖α.k‖ := by
  unfold WaveMode2D.wavenumber; rfl

/-- Horizontal wavenumber component `k_x`. -/
noncomputable def WaveMode2D.kx (α : WaveMode2D) : ℝ :=
  α.k 0

lemma WaveMode2D.kx_def (α : WaveMode2D) : α.kx = α.k 0 := by
  unfold WaveMode2D.kx; rfl

/-- Vertical wavenumber component `k_z`. -/
noncomputable def WaveMode2D.kz (α : WaveMode2D) : ℝ :=
  α.k 1

lemma WaveMode2D.kz_def (α : WaveMode2D) : α.kz = α.k 1 := by
  unfold WaveMode2D.kz; rfl

/-- Cosine of propagation angle `cos θ_k = k_x / K`. -/
noncomputable def WaveMode2D.cosAngle (α : WaveMode2D) : ℝ :=
  α.kx / α.wavenumber

lemma WaveMode2D.cosAngle_def (α : WaveMode2D) : α.cosAngle = α.kx / α.wavenumber := by
  unfold WaveMode2D.cosAngle; rfl

/-- Sine of propagation angle `sin θ_k = k_z / K`. -/
noncomputable def WaveMode2D.sinAngle (α : WaveMode2D) : ℝ :=
  α.kz / α.wavenumber

lemma WaveMode2D.sinAngle_def (α : WaveMode2D) : α.sinAngle = α.kz / α.wavenumber := by
  unfold WaveMode2D.sinAngle; rfl

lemma WaveMode2D.wavenumber_nonneg (α : WaveMode2D) : 0 ≤ α.wavenumber :=
  norm_nonneg α.k

lemma WaveMode2D.wavenumber_pos {α : WaveMode2D} (hk : α.k ≠ 0) : 0 < α.wavenumber :=
  norm_pos_iff.mpr hk

lemma WaveMode2D.wavenumber_sq (α : WaveMode2D) :
    α.wavenumber ^ 2 = α.kx ^ 2 + α.kz ^ 2 := by
  unfold wavenumber kx kz
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma WaveMode2D.cosAngle_sq_add_sinAngle_sq {α : WaveMode2D} (hk : α.k ≠ 0) :
    α.cosAngle ^ 2 + α.sinAngle ^ 2 = 1 := by
  have hK : α.wavenumber ≠ 0 := (α.wavenumber_pos hk).ne'
  unfold cosAngle sinAngle
  rw [div_pow, div_pow, ← add_div, ← α.wavenumber_sq]
  exact div_self (pow_ne_zero 2 hK)

/-- Internal gravity wave dispersion relation `ω_{(σ, k)} = σ N cos θ_k = σ N k_x / ‖k‖`
(`eq:omega`). -/
noncomputable def boussinesqDispersion (N : ℝ) (α : WaveMode2D) : ℝ :=
  α.branch.sign * N * α.cosAngle

lemma boussinesqDispersion_def (N : ℝ) (α : WaveMode2D) :
    boussinesqDispersion N α = α.branch.sign * N * α.cosAngle := by
  unfold boussinesqDispersion; rfl

/-- Horizontal slowness `s_α = k_x / ω_α` (`main.tex` line 302). -/
noncomputable def horizontalSlowness (N : ℝ) (α : WaveMode2D) : ℝ :=
  α.kx / boussinesqDispersion N α

lemma horizontalSlowness_def (N : ℝ) (α : WaveMode2D) :
    horizontalSlowness N α = α.kx / boussinesqDispersion N α := by
  unfold horizontalSlowness; rfl

/-- Vertical slowness `s_α^z = k_z / ω_α` (`main.tex` line 365). -/
noncomputable def verticalSlowness (N : ℝ) (α : WaveMode2D) : ℝ :=
  α.kz / boussinesqDispersion N α

lemma verticalSlowness_def (N : ℝ) (α : WaveMode2D) :
    verticalSlowness N α = α.kz / boussinesqDispersion N α := by
  unfold verticalSlowness; rfl

lemma boussinesqDispersion_ne_zero {N : ℝ} (hN : N ≠ 0) {α : WaveMode2D}
    (hk : α.k ≠ 0) (hkx : α.kx ≠ 0) :
    boussinesqDispersion N α ≠ 0 := by
  have hK : α.wavenumber ≠ 0 := (α.wavenumber_pos hk).ne'
  unfold boussinesqDispersion WaveMode2D.cosAngle
  exact mul_ne_zero (mul_ne_zero α.branch.sign_ne_zero hN) (div_ne_zero hkx hK)

/-- Explicit evaluation of horizontal slowness: `s_α = σ K / N` when `N ≠ 0`, `k ≠ 0`,
and `k_x ≠ 0` (`main.tex` line 447). -/
theorem horizontalSlowness_eq {N : ℝ} (hN : N ≠ 0) {α : WaveMode2D}
    (hk : α.k ≠ 0) (hkx : α.kx ≠ 0) :
    horizontalSlowness N α = α.branch.sign * α.wavenumber / N := by
  have hK : α.wavenumber ≠ 0 := (α.wavenumber_pos hk).ne'
  have hs : α.branch.sign ≠ 0 := α.branch.sign_ne_zero
  unfold horizontalSlowness boussinesqDispersion WaveMode2D.cosAngle
  field_simp [hN, hK, hkx, hs]
  simp

/-- Normalized linear mode amplitude vector `e_α = (1 / (√2 K)) (1, -σ K / N)^T`
satisfying `⟪e_α, D e_α⟫ = 1` and `-i ω_α D e_α = i k_x N² [[0, 1], [1, 0]] e_α`. -/
noncomputable def boussinesqEigenvector (N : ℝ) (α : WaveMode2D) : ℂ × ℂ :=
  (((1 / (Real.sqrt 2 * α.wavenumber) : ℝ) : ℂ),
   ((-(α.branch.sign / (Real.sqrt 2 * N)) : ℝ) : ℂ))

lemma boussinesqEigenvector_def (N : ℝ) (α : WaveMode2D) :
    boussinesqEigenvector N α =
      (((1 / (Real.sqrt 2 * α.wavenumber) : ℝ) : ℂ),
       ((-(α.branch.sign / (Real.sqrt 2 * N)) : ℝ) : ℂ)) := by
  unfold boussinesqEigenvector; rfl

/-- Linear eigenvalue relation (`eq:lin eigen`) for Fourier modes `e_α exp(i k · x)`:
`-i ω_α D e_α = i k_x N² [[0, 1], [1, 0]] e_α` where `D = diag(K², N²)`. -/
theorem boussinesq_linear_eigenproblem {N : ℝ} (hN : N ≠ 0) {α : WaveMode2D} (hk : α.k ≠ 0) :
    let e := boussinesqEigenvector N α
    let ω : ℂ := (boussinesqDispersion N α : ℂ)
    let K : ℂ := (α.wavenumber : ℂ)
    let kx : ℂ := (α.kx : ℂ)
    let Nc : ℂ := (N : ℂ)
    (-I * ω * (K ^ 2 * e.1) = I * kx * Nc ^ 2 * e.2) ∧
    (-I * ω * (Nc ^ 2 * e.2) = I * kx * Nc ^ 2 * e.1) := by
  have hK : α.wavenumber ≠ 0 := (α.wavenumber_pos hk).ne'
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hKc : (α.wavenumber : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hsc : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt
  have hsign2 : (α.branch.sign : ℂ) ^ 2 = 1 := by exact_mod_cast α.branch.sign_sq
  dsimp only
  simp only [boussinesqEigenvector, boussinesqDispersion, WaveMode2D.cosAngle]
  push_cast
  constructor
  · field_simp [hNc, hKc, hsc]
  · field_simp [hNc, hKc, hsc]
    rw [hsign2]
    ring

/-- `D`-orthonormality of the linear wave eigenvectors (`eq:energy z`):
for `D = diag(K², N²)`, `⟪e_{(σ, k)}, D e_{(σ', k)}⟫ = δ_{σ, σ'}`. -/
theorem boussinesq_eigenvector_orthonormal {N : ℝ} (hN : N ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : k ≠ 0) (σ σ' : WaveBranch) :
    let α : WaveMode2D := ⟨σ, k⟩
    let α' : WaveMode2D := ⟨σ', k⟩
    let e := boussinesqEigenvector N α
    let e' := boussinesqEigenvector N α'
    let K : ℂ := (α.wavenumber : ℂ)
    let Nc : ℂ := (N : ℂ)
    star e.1 * (K ^ 2 * e'.1) + star e.2 * (Nc ^ 2 * e'.2) =
      if σ = σ' then 1 else 0 := by
  have hK : (⟨σ, k⟩ : WaveMode2D).wavenumber ≠ 0 :=
    ((⟨σ, k⟩ : WaveMode2D).wavenumber_pos hk).ne'
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hKc : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hsc : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt
  dsimp only
  simp only [boussinesqEigenvector, WaveMode2D.wavenumber, Complex.star_def, Complex.conj_ofReal]
  cases σ <;> cases σ' <;> simp only [WaveBranch.sign_plus, WaveBranch.sign_minus, reduceCtorEq,
    ↓reduceIte]
  · push_cast
    field_simp [hNc, hKc, hsc]
    linear_combination -hsq2
  · push_cast
    field_simp [hNc, hKc, hsc]
    ring
  · push_cast
    field_simp [hNc, hKc, hsc]
    ring
  · push_cast
    field_simp [hNc, hKc, hsc]
    linear_combination -hsq2

/-- Reality condition (`main.tex` line 282): if `Z(-k) = star Z(k)` and `e(-k) = star e(k)`,
then the wave pair `Z(k) e(k) + Z(-k) e(-k)` is purely real (`im = 0`). -/
theorem reality_pair_im_eq_zero (Z e : ℂ) :
    (Z * e + star Z * star e).im = 0 := by
  have h : star Z * star e = star (Z * e) := (star_mul' Z e).symm
  rw [h, Complex.add_im, Complex.star_def, Complex.conj_im]
  ring

/-- Modal wave energy `E_α = Re(Z_α Z_α^*) = |Z_α|²` (`eq:energy z`). -/
def modalEnergy (Z : ℂ) : ℝ :=
  (Z * star Z).re

@[simp]
lemma modalEnergy_nonneg (Z : ℂ) : 0 ≤ modalEnergy Z := by
  simp [modalEnergy, Complex.mul_conj, Complex.normSq_nonneg]

@[simp]
lemma modalEnergy_zero : modalEnergy 0 = 0 := by
  simp [modalEnergy]

lemma modalEnergy_eq_zero_iff (Z : ℂ) : modalEnergy Z = 0 ↔ Z = 0 := by
  simp [modalEnergy, Complex.mul_conj]

/-- Exact modal wave energy evolution (`eq: energy cont`, line 310):
if `Z_α(t)` has derivative `Z'_α` satisfying the three-wave amplitude equation
`Z'_α + i ω_α Z_α = ∑_{(β, γ) ∈ S} (1/2) V_α^{βγ} Z_β^* Z_γ^*` with real `ω_α` and `V_α^{βγ}`,
then `dE_α/dt = ∑_{(β, γ) ∈ S} V_α^{βγ} Re(Z_α^* Z_β^* Z_γ^*)`. -/
theorem modal_energy_deriv {ι : Type*} (S : Finset (ι × ι)) (ω : ℝ) (V : ι × ι → ℝ)
    {Z : ℝ → ℂ} {Z' : ℂ} {t : ℝ} (hZ : HasDerivAt Z Z' t)
    (Z_mode : ι → ℂ)
    (hode : Z' + I * (ω : ℂ) * Z t =
      ∑ p ∈ S, ((1 / 2 : ℝ) : ℂ) * (V p : ℂ) * star (Z_mode p.1) * star (Z_mode p.2)) :
    HasDerivAt (fun s ↦ modalEnergy (Z s))
      (∑ p ∈ S, V p * (star (Z t) * star (Z_mode p.1) * star (Z_mode p.2)).re) t := by
  have hmod : (fun s ↦ modalEnergy (Z s)) = fun s ↦ (Z s).re * (Z s).re + (Z s).im * (Z s).im := by
    ext s
    simp [modalEnergy, Complex.mul_conj, Complex.normSq_apply]
  have hZre : HasDerivAt (fun s ↦ (Z s).re) Z'.re t := by
    have hc := (Complex.reCLM.hasFDerivAt.comp t hZ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using hc
  have hZim : HasDerivAt (fun s ↦ (Z s).im) Z'.im t := by
    have hc := (Complex.imCLM.hasFDerivAt.comp t hZ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.imCLM_apply] using hc
  have hre : HasDerivAt (fun s ↦ (Z s).re * (Z s).re + (Z s).im * (Z s).im)
      ((Z'.re * (Z t).re + (Z t).re * Z'.re) + (Z'.im * (Z t).im + (Z t).im * Z'.im)) t :=
    HasDerivAt.add (hZre.mul hZre) (hZim.mul hZim)
  have hZ'_eq : Z' =
      -I * (ω : ℂ) * Z t +
        ∑ p ∈ S, ((1 / 2 : ℝ) : ℂ) * (V p : ℂ) * star (Z_mode p.1) * star (Z_mode p.2) := by
    linear_combination hode
  have hval : (Z'.re * (Z t).re + (Z t).re * Z'.re) + (Z'.im * (Z t).im + (Z t).im * Z'.im) =
      ∑ p ∈ S, V p * (star (Z t) * star (Z_mode p.1) * star (Z_mode p.2)).re := by
    have hconj_id :
        (Z'.re * (Z t).re + (Z t).re * Z'.re) + (Z'.im * (Z t).im + (Z t).im * Z'.im) =
        2 * (Z' * star (Z t)).re := by
      simp [Complex.mul_re]
      ring
    rw [hconj_id, hZ'_eq, add_mul, Complex.add_re]
    have hlin_zero : (-I * (ω : ℂ) * Z t * star (Z t)).re = 0 := by
      have hmul : -I * (ω : ℂ) * Z t * star (Z t) =
          ((-(ω * Complex.normSq (Z t)) : ℝ) : ℂ) * I := by
        rw [mul_assoc (-I * (ω : ℂ)), Complex.star_def, Complex.mul_conj]
        push_cast
        ring
      rw [hmul]
      simp
    rw [hlin_zero, zero_add, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hterm : ((1 / 2 : ℝ) : ℂ) * (V p : ℂ) * star (Z_mode p.1) * star (Z_mode p.2) *
        star (Z t) =
        (((1 / 2 : ℝ) * V p : ℝ) : ℂ) * (star (Z t) * star (Z_mode p.1) * star (Z_mode p.2)) := by
      push_cast
      ring
    rw [hterm, Complex.re_ofReal_mul]
    ring
  rw [hmod]
  exact hre.congr_deriv hval

/-- Oddness of `boussinesqDispersion` under wavevector negation `k ↦ -k` within each branch
(`main.tex` lines 280–283): `ω_{(σ, -k)} = -ω_{(σ, k)}`. -/
theorem boussinesqDispersion_neg_k (N : ℝ) (σ : WaveBranch) (k : EuclideanSpace ℝ (Fin 2)) :
    boussinesqDispersion N ⟨σ, -k⟩ = -boussinesqDispersion N ⟨σ, k⟩ := by
  unfold boussinesqDispersion WaveMode2D.cosAngle WaveMode2D.kx WaveMode2D.wavenumber
  simp only [PiLp.neg_apply, norm_neg]
  ring

/-- Degree-`0` homogeneity of `boussinesqDispersion` under positive wavenumber scaling
`k ↦ λ k` (`λ > 0`, `main.tex` line 375). -/
theorem boussinesqDispersion_homogeneous (N : ℝ) (α : WaveMode2D) {lam : ℝ} (hlam : 0 < lam) :
    boussinesqDispersion N ⟨α.branch, lam • α.k⟩ = boussinesqDispersion N α := by
  unfold boussinesqDispersion WaveMode2D.cosAngle WaveMode2D.kx WaveMode2D.wavenumber
  rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hlam.le,
    mul_div_mul_left _ _ hlam.ne']

/-- Periodic lattice wavevector predicate `k ∈ (2π ℤ / L)²` on the box `[0, L]²`
(`main.tex` line 277). -/
def IsPeriodicWavevector (L : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ m n : ℤ, k 0 = 2 * Real.pi * (m : ℝ) / L ∧ k 1 = 2 * Real.pi * (n : ℝ) / L

lemma IsPeriodicWavevector_def (L : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    IsPeriodicWavevector L k ↔
      ∃ m n : ℤ, k 0 = 2 * Real.pi * (m : ℝ) / L ∧ k 1 = 2 * Real.pi * (n : ℝ) / L := by
  unfold IsPeriodicWavevector; rfl

lemma IsPeriodicWavevector.neg {L : ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    (hk : IsPeriodicWavevector L k) : IsPeriodicWavevector L (-k) := by
  rcases hk with ⟨m, n, hm, hn⟩
  refine ⟨-m, -n, ?_, ?_⟩
  · simp only [PiLp.neg_apply, hm, Int.cast_neg]
    ring
  · simp only [PiLp.neg_apply, hn, Int.cast_neg]
    ring

lemma IsPeriodicWavevector.sub {L : ℝ} {k₁ k₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : IsPeriodicWavevector L k₁) (h2 : IsPeriodicWavevector L k₂) :
    IsPeriodicWavevector L (k₁ - k₂) := by
  rcases h1 with ⟨m₁, n₁, hm₁, hn₁⟩
  rcases h2 with ⟨m₂, n₂, hm₂, hn₂⟩
  refine ⟨m₁ - m₂, n₁ - n₂, ?_, ?_⟩
  · simp only [PiLp.sub_apply, hm₁, hm₂, Int.cast_sub]
    ring
  · simp only [PiLp.sub_apply, hn₁, hn₂, Int.cast_sub]
    ring

lemma IsPeriodicWavevector.add {L : ℝ} {k₁ k₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : IsPeriodicWavevector L k₁) (h2 : IsPeriodicWavevector L k₂) :
    IsPeriodicWavevector L (k₁ + k₂) := by
  rcases h1 with ⟨m₁, n₁, hm₁, hn₁⟩
  rcases h2 with ⟨m₂, n₂, hm₂, hn₂⟩
  refine ⟨m₁ + m₂, n₁ + n₂, ?_, ?_⟩
  · simp only [PiLp.add_apply, hm₁, hm₂, Int.cast_add]
    ring
  · simp only [PiLp.add_apply, hn₁, hn₂, Int.cast_add]
    ring

/-- Reality characterization for conjugate wavevector pairs (`main.tex` line 282):
for real amplitude `c ≠ 0` (such as components of `boussinesqEigenvector`), a Fourier pair
`c (Z_+ exp(i θ) + Z_- exp(-i θ))` has vanishing imaginary part for all phases `θ ∈ ℝ`
if and only if `Z_- = star Z_+`. -/
theorem reality_condition_iff {c : ℝ} (hc : c ≠ 0) (Z_pos Z_neg : ℂ) :
    (∀ θ : ℝ,
      ((c : ℂ) * (Z_pos * Complex.exp ((θ : ℂ) * I) +
        Z_neg * Complex.exp ((-θ : ℝ) * I))).im = 0) ↔
    Z_neg = star Z_pos := by
  constructor
  · intro h
    have h0 := h 0
    have hpi := h (Real.pi / 2)
    simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    have hexp1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp1, hexp2] at hpi
    simp only [Complex.im_ofReal_mul, mul_eq_zero, hc, false_or] at h0 hpi
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, mul_one, mul_zero, mul_neg] at h0 hpi
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
      linarith
    · simp only [Complex.star_def, Complex.conj_im]
      linarith
  · rintro rfl θ
    have hexp_conj : Complex.exp (((-θ : ℝ) : ℂ) * I) = star (Complex.exp ((θ : ℂ) * I)) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp
    rw [hexp_conj, Complex.im_ofReal_mul, reality_pair_im_eq_zero]
    ring

private lemma contDiff_phase (k : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ k 0 * p.1 + k 1 * p.2) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)

private lemma hasDerivAt_phase_x (k : EuclideanSpace ℝ (Fin 2)) (x z : ℝ) :
    HasDerivAt (fun t ↦ k 0 * t + k 1 * z) (k 0) x := by
  simpa using ((hasDerivAt_id x).const_mul (k 0)).add_const (k 1 * z)

private lemma hasDerivAt_phase_z (k : EuclideanSpace ℝ (Fin 2)) (x z : ℝ) :
    HasDerivAt (fun t ↦ k 0 * x + k 1 * t) (k 1) z := by
  simpa using ((hasDerivAt_id z).const_mul (k 1)).const_add (k 0 * x)

/-- Real trigonometric basis function `cos(k · x)` on `[0, L]²` for a periodic wavevector `k`. -/
noncomputable def periodicCosMode {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) : PeriodicScalar2D L where
  val p := Real.cos (k 0 * p.1 + k 1 * p.2)
  smooth := Real.contDiff_cos.comp (contDiff_phase k)
  periodicX x z := by
    rcases hk with ⟨m, _, hm, _⟩
    have harg : k 0 * (x + L) + k 1 * z = (k 0 * x + k 1 * z) + m * (2 * Real.pi) := by
      rw [hm]
      field_simp [hL]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  periodicZ x z := by
    rcases hk with ⟨_, n, _, hn⟩
    have harg : k 0 * x + k 1 * (z + L) = (k 0 * x + k 1 * z) + n * (2 * Real.pi) := by
      rw [hn]
      field_simp [hL]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- Real trigonometric basis function `sin(k · x)` on `[0, L]²` for a periodic wavevector `k`. -/
noncomputable def periodicSinMode {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) : PeriodicScalar2D L where
  val p := Real.sin (k 0 * p.1 + k 1 * p.2)
  smooth := Real.contDiff_sin.comp (contDiff_phase k)
  periodicX x z := by
    rcases hk with ⟨m, _, hm, _⟩
    have harg : k 0 * (x + L) + k 1 * z = (k 0 * x + k 1 * z) + m * (2 * Real.pi) := by
      rw [hm]
      field_simp [hL]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  periodicZ x z := by
    rcases hk with ⟨_, n, _, hn⟩
    have harg : k 0 * x + k 1 * (z + L) = (k 0 * x + k 1 * z) + n * (2 * Real.pi) := by
      rw [hn]
      field_simp [hL]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]

/-- Real part `Re(Z exp(i k · x)) = Re(Z) cos(k · x) - Im(Z) sin(k · x)` of a single spatial
Fourier mode as a `PeriodicScalar2D L`. -/
noncomputable def periodicFourierRe {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) (c : ℝ) (Z : ℂ) : PeriodicScalar2D L :=
  ((periodicCosMode hL k hk).smul (c * Z.re)).add
    ((periodicSinMode hL k hk).smul (-c * Z.im))

@[simp]
lemma periodicFourierRe_apply {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) (c : ℝ) (Z : ℂ) (p : ℝ × ℝ) :
    (periodicFourierRe hL k hk c Z).val p =
      c * (Z.re * Real.cos (k 0 * p.1 + k 1 * p.2) -
        Z.im * Real.sin (k 0 * p.1 + k 1 * p.2)) := by
  unfold periodicFourierRe periodicCosMode periodicSinMode
  simp only [PeriodicScalar2D.add_apply, PeriodicScalar2D.smul_apply]
  ring

lemma periodicFourierRe_eq_re_cexp {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) (c : ℝ) (Z : ℂ) (p : ℝ × ℝ) :
    (periodicFourierRe hL k hk c Z).val p =
      ((c : ℂ) * Z * Complex.exp (((k 0 * p.1 + k 1 * p.2 : ℝ) : ℂ) * I)).re := by
  rw [periodicFourierRe_apply, mul_assoc (c : ℂ), Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma partialX_periodicFourierRe {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) (c : ℝ) (Z : ℂ) (p : ℝ × ℝ) :
    partialX (periodicFourierRe hL k hk c Z).val p =
      -k 0 * c * (Z.re * Real.sin (k 0 * p.1 + k 1 * p.2) +
        Z.im * Real.cos (k 0 * p.1 + k 1 * p.2)) := by
  have hdcos : HasDerivAt (fun x ↦ Real.cos (k 0 * x + k 1 * p.2))
      (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 0) p.1 :=
    (hasDerivAt_phase_x k p.1 p.2).cos
  have hdsin : HasDerivAt (fun x ↦ Real.sin (k 0 * x + k 1 * p.2))
      (Real.cos (k 0 * p.1 + k 1 * p.2) * k 0) p.1 :=
    (hasDerivAt_phase_x k p.1 p.2).sin
  have hd : HasDerivAt (fun x ↦ (periodicFourierRe hL k hk c Z).val (x, p.2))
      (c * (Z.re * (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 0) -
        Z.im * (Real.cos (k 0 * p.1 + k 1 * p.2) * k 0))) p.1 := by
    have hfn : (fun x ↦ (periodicFourierRe hL k hk c Z).val (x, p.2)) =
        fun x ↦ c * (Z.re * Real.cos (k 0 * x + k 1 * p.2) -
          Z.im * Real.sin (k 0 * x + k 1 * p.2)) := by
      ext x; exact periodicFourierRe_apply hL k hk c Z (x, p.2)
    rw [hfn]
    exact ((hdcos.const_mul Z.re).sub (hdsin.const_mul Z.im)).const_mul c
  rw [partialX_def, hd.deriv]
  ring

private lemma laplacian2D_periodicFourierRe {L : ℝ} (hL : L ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hk : IsPeriodicWavevector L k) (c : ℝ) (Z : ℂ) (p : ℝ × ℝ) :
    laplacian2D (periodicFourierRe hL k hk c Z).val p =
      -‖k‖ ^ 2 * (periodicFourierRe hL k hk c Z).val p := by
  have hfnx : partialX (periodicFourierRe hL k hk c Z).val =
      fun q : ℝ × ℝ ↦ -k 0 * c * (Z.re * Real.sin (k 0 * q.1 + k 1 * q.2) +
        Z.im * Real.cos (k 0 * q.1 + k 1 * q.2)) :=
    funext (partialX_periodicFourierRe hL k hk c Z)
  have hdxx : HasDerivAt (fun x ↦ partialX (periodicFourierRe hL k hk c Z).val (x, p.2))
      (-k 0 * c * (Z.re * (Real.cos (k 0 * p.1 + k 1 * p.2) * k 0) +
        Z.im * (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 0))) p.1 := by
    rw [hfnx]
    exact (((hasDerivAt_phase_x k p.1 p.2).sin.const_mul Z.re).add
      ((hasDerivAt_phase_x k p.1 p.2).cos.const_mul Z.im)).const_mul (-k 0 * c)
  have hdz_pt : ∀ q : ℝ × ℝ, partialZ (periodicFourierRe hL k hk c Z).val q =
      -k 1 * c * (Z.re * Real.sin (k 0 * q.1 + k 1 * q.2) +
        Z.im * Real.cos (k 0 * q.1 + k 1 * q.2)) := by
    intro q
    have hd : HasDerivAt (fun z ↦ (periodicFourierRe hL k hk c Z).val (q.1, z))
        (c * (Z.re * (-Real.sin (k 0 * q.1 + k 1 * q.2) * k 1) -
          Z.im * (Real.cos (k 0 * q.1 + k 1 * q.2) * k 1))) q.2 := by
      have hfn : (fun z ↦ (periodicFourierRe hL k hk c Z).val (q.1, z)) =
          fun z ↦ c * (Z.re * Real.cos (k 0 * q.1 + k 1 * z) -
            Z.im * Real.sin (k 0 * q.1 + k 1 * z)) := by
        ext z; exact periodicFourierRe_apply hL k hk c Z (q.1, z)
      rw [hfn]
      exact (((hasDerivAt_phase_z k q.1 q.2).cos.const_mul Z.re).sub
        ((hasDerivAt_phase_z k q.1 q.2).sin.const_mul Z.im)).const_mul c
    rw [partialZ_def, hd.deriv]
    ring
  have hfnz : partialZ (periodicFourierRe hL k hk c Z).val =
      fun q : ℝ × ℝ ↦ -k 1 * c * (Z.re * Real.sin (k 0 * q.1 + k 1 * q.2) +
        Z.im * Real.cos (k 0 * q.1 + k 1 * q.2)) := funext hdz_pt
  have hdzz : HasDerivAt (fun z ↦ partialZ (periodicFourierRe hL k hk c Z).val (p.1, z))
      (-k 1 * c * (Z.re * (Real.cos (k 0 * p.1 + k 1 * p.2) * k 1) +
        Z.im * (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 1))) p.2 := by
    rw [hfnz]
    exact (((hasDerivAt_phase_z k p.1 p.2).sin.const_mul Z.re).add
      ((hasDerivAt_phase_z k p.1 p.2).cos.const_mul Z.im)).const_mul (-k 1 * c)
  have hnorm : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 :=
    (⟨.plus, k⟩ : WaveMode2D).wavenumber_sq
  rw [laplacian2D_def, partialX_def, partialZ_def, hdxx.deriv, hdzz.deriv,
    periodicFourierRe_apply, hnorm]
  ring

private lemma boxIntegral_cosMode_eq {L : ℝ} (hL : L ≠ 0) {k : EuclideanSpace ℝ (Fin 2)}
    (hk : IsPeriodicWavevector L k) :
    (periodicCosMode hL k hk).boxIntegral = if k = 0 then L ^ 2 else 0 := by
  split_ifs with hk0
  · subst hk0
    rw [PeriodicScalar2D.boxIntegral_def]
    simp only [periodicCosMode, PiLp.zero_apply, zero_mul, add_zero, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · by_cases hkx : k 0 ≠ 0
    · have hderiv : ∀ p : ℝ × ℝ,
          ((periodicSinMode hL k hk).smul (1 / k 0)).dx.val p =
            (periodicCosMode hL k hk).val p := by
        intro p
        rw [PeriodicScalar2D.dx_apply, partialX_def]
        have hd : HasDerivAt
            (fun x ↦ (1 / k 0) * Real.sin (k 0 * x + k 1 * p.2))
            ((1 / k 0) * (Real.cos (k 0 * p.1 + k 1 * p.2) * k 0)) p.1 :=
          (hasDerivAt_phase_x k p.1 p.2).sin.const_mul (1 / k 0)
        have hfn : (fun x ↦ ((periodicSinMode hL k hk).smul (1 / k 0)).val (x, p.2)) =
            fun x ↦ (1 / k 0) * Real.sin (k 0 * x + k 1 * p.2) := by
          ext x; simp [periodicSinMode]
        rw [hfn, hd.deriv]
        dsimp only [periodicCosMode]
        field_simp [hkx]
      have heq : ((periodicSinMode hL k hk).smul (1 / k 0)).dx = periodicCosMode hL k hk := by
        ext p; exact hderiv p
      rw [← heq]
      exact ((periodicSinMode hL k hk).smul (1 / k 0)).boxIntegral_dx_eq_zero
    · push Not at hkx
      have hkz : k 1 ≠ 0 := by
        intro hkz
        apply hk0
        ext i
        fin_cases i
        · exact hkx
        · exact hkz
      have hderiv : ∀ p : ℝ × ℝ,
          ((periodicSinMode hL k hk).smul (1 / k 1)).dz.val p =
            (periodicCosMode hL k hk).val p := by
        intro p
        rw [PeriodicScalar2D.dz_apply, partialZ_def]
        have hd : HasDerivAt
            (fun z ↦ (1 / k 1) * Real.sin (k 0 * p.1 + k 1 * z))
            ((1 / k 1) * (Real.cos (k 0 * p.1 + k 1 * p.2) * k 1)) p.2 :=
          (hasDerivAt_phase_z k p.1 p.2).sin.const_mul (1 / k 1)
        have hfn : (fun z ↦ ((periodicSinMode hL k hk).smul (1 / k 1)).val (p.1, z)) =
            fun z ↦ (1 / k 1) * Real.sin (k 0 * p.1 + k 1 * z) := by
          ext z; simp [periodicSinMode]
        rw [hfn, hd.deriv]
        dsimp only [periodicCosMode]
        field_simp [hkz]
      have heq : ((periodicSinMode hL k hk).smul (1 / k 1)).dz = periodicCosMode hL k hk := by
        ext p; exact hderiv p
      rw [← heq]
      exact ((periodicSinMode hL k hk).smul (1 / k 1)).boxIntegral_dz_eq_zero

private lemma boxIntegral_sinMode_eq_zero {L : ℝ} (hL : L ≠ 0) {k : EuclideanSpace ℝ (Fin 2)}
    (hk : IsPeriodicWavevector L k) :
    (periodicSinMode hL k hk).boxIntegral = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [PeriodicScalar2D.boxIntegral_def]
    simp [periodicSinMode]
  · by_cases hkx : k 0 ≠ 0
    · have hderiv : ∀ p : ℝ × ℝ,
          ((periodicCosMode hL k hk).smul (-1 / k 0)).dx.val p =
            (periodicSinMode hL k hk).val p := by
        intro p
        rw [PeriodicScalar2D.dx_apply, partialX_def]
        have hd : HasDerivAt
            (fun x ↦ (-1 / k 0) * Real.cos (k 0 * x + k 1 * p.2))
            ((-1 / k 0) * (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 0)) p.1 :=
          (hasDerivAt_phase_x k p.1 p.2).cos.const_mul (-1 / k 0)
        have hfn : (fun x ↦ ((periodicCosMode hL k hk).smul (-1 / k 0)).val (x, p.2)) =
            fun x ↦ (-1 / k 0) * Real.cos (k 0 * x + k 1 * p.2) := by
          ext x; simp [periodicCosMode]
        rw [hfn, hd.deriv]
        dsimp only [periodicSinMode]
        field_simp [hkx]
      have heq : ((periodicCosMode hL k hk).smul (-1 / k 0)).dx = periodicSinMode hL k hk := by
        ext p; exact hderiv p
      rw [← heq]
      exact ((periodicCosMode hL k hk).smul (-1 / k 0)).boxIntegral_dx_eq_zero
    · push Not at hkx
      have hkz : k 1 ≠ 0 := by
        intro hkz
        apply hk0
        ext i
        fin_cases i
        · exact hkx
        · exact hkz
      have hderiv : ∀ p : ℝ × ℝ,
          ((periodicCosMode hL k hk).smul (-1 / k 1)).dz.val p =
            (periodicSinMode hL k hk).val p := by
        intro p
        rw [PeriodicScalar2D.dz_apply, partialZ_def]
        have hd : HasDerivAt
            (fun z ↦ (-1 / k 1) * Real.cos (k 0 * p.1 + k 1 * z))
            ((-1 / k 1) * (-Real.sin (k 0 * p.1 + k 1 * p.2) * k 1)) p.2 :=
          (hasDerivAt_phase_z k p.1 p.2).cos.const_mul (-1 / k 1)
        have hfn : (fun z ↦ ((periodicCosMode hL k hk).smul (-1 / k 1)).val (p.1, z)) =
            fun z ↦ (-1 / k 1) * Real.cos (k 0 * p.1 + k 1 * z) := by
          ext z; simp [periodicCosMode]
        rw [hfn, hd.deriv]
        dsimp only [periodicSinMode]
        field_simp [hkz]
      have heq : ((periodicCosMode hL k hk).smul (-1 / k 1)).dz = periodicSinMode hL k hk := by
        ext p; exact hderiv p
      rw [← heq]
      exact ((periodicCosMode hL k hk).smul (-1 / k 1)).boxIntegral_dz_eq_zero

private lemma boxIntegral_fourierRe_mul {L : ℝ} (hL : L ≠ 0)
    {k₁ k₂ : EuclideanSpace ℝ (Fin 2)}
    (hk₁ : IsPeriodicWavevector L k₁) (hk₂ : IsPeriodicWavevector L k₂)
    (c₁ c₂ : ℝ) (Z₁ Z₂ : ℂ) :
    ((periodicFourierRe hL k₁ hk₁ c₁ Z₁).mul (periodicFourierRe hL k₂ hk₂ c₂ Z₂)).boxIntegral =
      (L ^ 2 / 2) * c₁ * c₂ *
        ((if k₁ = k₂ then (Z₁ * star Z₂).re else 0) +
         (if k₁ + k₂ = 0 then (Z₁ * Z₂).re else 0)) := by
  let F := (periodicFourierRe hL k₁ hk₁ c₁ Z₁).mul (periodicFourierRe hL k₂ hk₂ c₂ Z₂)
  let A_cos := (periodicCosMode hL (k₁ - k₂) (hk₁.sub hk₂)).smul
    ((1 / 2 : ℝ) * c₁ * c₂ * (Z₁.re * Z₂.re + Z₁.im * Z₂.im))
  let B_cos := (periodicCosMode hL (k₁ + k₂) (hk₁.add hk₂)).smul
    ((1 / 2 : ℝ) * c₁ * c₂ * (Z₁.re * Z₂.re - Z₁.im * Z₂.im))
  let A_sin := (periodicSinMode hL (k₁ - k₂) (hk₁.sub hk₂)).smul
    ((1 / 2 : ℝ) * c₁ * c₂ * (Z₁.re * Z₂.im - Z₁.im * Z₂.re))
  let B_sin := (periodicSinMode hL (k₁ + k₂) (hk₁.add hk₂)).smul
    (-(1 / 2 : ℝ) * c₁ * c₂ * (Z₁.re * Z₂.im + Z₁.im * Z₂.re))
  have hpoint : F = (A_cos.add B_cos).add (A_sin.add B_sin) := by
    ext p
    dsimp only [F, A_cos, B_cos, A_sin, B_sin]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.add_apply,
      PeriodicScalar2D.smul_apply, periodicFourierRe_apply, periodicCosMode, periodicSinMode]
    set θ₁ := k₁ 0 * p.1 + k₁ 1 * p.2
    set θ₂ := k₂ 0 * p.1 + k₂ 1 * p.2
    have hsub_arg : (k₁ - k₂) 0 * p.1 + (k₁ - k₂) 1 * p.2 = θ₁ - θ₂ := by
      simp only [PiLp.sub_apply, θ₁, θ₂]; ring
    have hadd_arg : (k₁ + k₂) 0 * p.1 + (k₁ + k₂) 1 * p.2 = θ₁ + θ₂ := by
      simp only [PiLp.add_apply, θ₁, θ₂]; ring
    rw [hsub_arg, hadd_arg]
    have hcc := Real.two_mul_cos_mul_cos θ₁ θ₂
    have hss := Real.two_mul_sin_mul_sin θ₁ θ₂
    have hsc := Real.two_mul_sin_mul_cos θ₁ θ₂
    have hcs := Real.two_mul_sin_mul_cos θ₂ θ₁
    have hsin_neg : Real.sin (θ₂ - θ₁) = -Real.sin (θ₁ - θ₂) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hadd_comm : θ₂ + θ₁ = θ₁ + θ₂ := add_comm θ₂ θ₁
    rw [hsin_neg, hadd_comm] at hcs
    linear_combination
      (1 / 2 : ℝ) * c₁ * c₂ * Z₁.re * Z₂.re * hcc +
      (1 / 2 : ℝ) * c₁ * c₂ * Z₁.im * Z₂.im * hss -
      (1 / 2 : ℝ) * c₁ * c₂ * Z₁.im * Z₂.re * hsc -
      (1 / 2 : ℝ) * c₁ * c₂ * Z₁.re * Z₂.im * hcs
  have hint : F.boxIntegral =
      A_cos.boxIntegral + B_cos.boxIntegral + A_sin.boxIntegral + B_sin.boxIntegral := by
    rw [hpoint]
    simp only [PeriodicScalar2D.boxIntegral_of_add]
    ring
  rw [hint]
  dsimp only [A_cos, B_cos, A_sin, B_sin]
  simp only [PeriodicScalar2D.boxIntegral_smul, boxIntegral_cosMode_eq hL,
    boxIntegral_sinMode_eq_zero hL, sub_eq_zero]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  split_ifs <;> ring

private def zeroPeriodicScalar (L : ℝ) : PeriodicScalar2D L where
  val _ := 0
  smooth := contDiff_const
  periodicX _ _ := rfl
  periodicZ _ _ := rfl

private lemma finset_sum_periodic {ι : Type*} {L : ℝ} (S : Finset ι)
    (F : {a // a ∈ S} → PeriodicScalar2D L) :
    ∃ G : PeriodicScalar2D L,
      (∀ p, G.val p = ∑ a : {a // a ∈ S}, (F a).val p) ∧
      G.boxIntegral = ∑ a : {a // a ∈ S}, (F a).boxIntegral := by
  classical
  have hgen : ∀ (T : Finset {a // a ∈ S}),
      ∃ G : PeriodicScalar2D L,
        (∀ p, G.val p = ∑ x ∈ T, (F x).val p) ∧
        G.boxIntegral = ∑ x ∈ T, (F x).boxIntegral := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨zeroPeriodicScalar L, fun _ ↦ by simp [zeroPeriodicScalar], ?_⟩
      rw [PeriodicScalar2D.boxIntegral_def]
      simp [zeroPeriodicScalar]
    | @insert x t hx ih =>
      rcases ih with ⟨Gt, hGt_val, hGt_int⟩
      refine ⟨(F x).add Gt, fun p ↦ ?_, ?_⟩
      · rw [PeriodicScalar2D.add_apply, hGt_val p, Finset.sum_insert hx]
      · rw [PeriodicScalar2D.boxIntegral_of_add, hGt_int, Finset.sum_insert hx]
  exact hgen Finset.univ

/-- Real stream-function field `ψ(x) = ∑_{α ∈ S} Re(Z_α e_{α, ψ}(x))` on `[0, L]²`
associated to a finite conjugate-symmetric wave-mode amplitude family `Z`, where
`e_α(x) = (1 / L) boussinesqEigenvector N α * exp(i k_α · x)` (`main.tex` lines 270–289). -/
noncomputable def modalPsiField {L : ℝ} (hL : L ≠ 0)
    (S : Finset WaveMode2D) (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (Z : WaveMode2D → ℂ) : PeriodicScalar2D L :=
  Classical.choose (finset_sum_periodic S fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2) (1 / (L * Real.sqrt 2 * α.1.wavenumber)) (Z α.1))

lemma modalPsiField_apply {L : ℝ} (hL : L ≠ 0)
    (S : Finset WaveMode2D) (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (Z : WaveMode2D → ℂ) (p : ℝ × ℝ) :
    (modalPsiField hL S hper Z).val p =
      ∑ α : {α // α ∈ S},
        (periodicFourierRe hL α.1.k (hper α.1 α.2)
          (1 / (L * Real.sqrt 2 * α.1.wavenumber)) (Z α.1)).val p :=
  (Classical.choose_spec (finset_sum_periodic S fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (1 / (L * Real.sqrt 2 * α.1.wavenumber)) (Z α.1))).1 p

/-- Real buoyancy-displacement field `η(x) = ∑_{α ∈ S} Re(Z_α e_{α, η}(x))` on `[0, L]²`
associated to a finite conjugate-symmetric wave-mode amplitude family `Z`
(`main.tex` lines 270–289). -/
noncomputable def modalEtaField {L : ℝ} (hL : L ≠ 0) (N : ℝ)
    (S : Finset WaveMode2D) (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (Z : WaveMode2D → ℂ) : PeriodicScalar2D L :=
  Classical.choose (finset_sum_periodic S fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2) (-(α.1.branch.sign / (L * Real.sqrt 2 * N))) (Z α.1))

lemma modalEtaField_apply {L : ℝ} (hL : L ≠ 0) (N : ℝ)
    (S : Finset WaveMode2D) (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (Z : WaveMode2D → ℂ) (p : ℝ × ℝ) :
    (modalEtaField hL N S hper Z).val p =
      ∑ α : {α // α ∈ S},
        (periodicFourierRe hL α.1.k (hper α.1 α.2)
          (-(α.1.branch.sign / (L * Real.sqrt 2 * N))) (Z α.1)).val p :=
  (Classical.choose_spec (finset_sum_periodic S fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (-(α.1.branch.sign / (L * Real.sqrt 2 * N))) (Z α.1))).1 p

private lemma laplacian2D_finset_sum {ι : Type*} {L : ℝ} (T : Finset ι)
    (F : ι → PeriodicScalar2D L) (p : ℝ × ℝ) :
    laplacian2D (fun q ↦ ∑ a ∈ T, (F a).val q) p =
      ∑ a ∈ T, laplacian2D (F a).val p := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [laplacian2D_def, partialX_def, partialZ_def]
  | @insert a s ha ih =>
    obtain ⟨Gs, hGs_val, _⟩ := finset_sum_periodic s (fun x ↦ F x.1)
    have hGs_sum : ∀ q, Gs.val q = ∑ b ∈ s, (F b).val q := by
      intro q
      rw [hGs_val q]
      exact (Finset.sum_attach s fun b ↦ (F b).val q)
    have hfn : (fun q ↦ ∑ b ∈ insert a s, (F b).val q) =
        fun q ↦ (F a).val q + Gs.val q := by
      ext q; rw [Finset.sum_insert ha, hGs_sum q]
    have hGs_eq : Gs.val = fun q ↦ ∑ b ∈ s, (F b).val q := funext hGs_sum
    rw [hfn, laplacian2D_def]
    have hdx_add : partialX (fun q ↦ (F a).val q + Gs.val q) =
        fun q ↦ (F a).dx.val q + Gs.dx.val q := by
      ext q
      rw [PeriodicScalar2D.dx_apply, PeriodicScalar2D.dx_apply]
      exact partialX_add (F a).differentiable Gs.differentiable q
    have hdz_add : partialZ (fun q ↦ (F a).val q + Gs.val q) =
        fun q ↦ (F a).dz.val q + Gs.dz.val q := by
      ext q
      rw [PeriodicScalar2D.dz_apply, PeriodicScalar2D.dz_apply]
      exact partialZ_add (F a).differentiable Gs.differentiable q
    rw [hdx_add, hdz_add,
      partialX_add (F a).dx.differentiable Gs.dx.differentiable p,
      partialZ_add (F a).dz.differentiable Gs.dz.differentiable p]
    have hlap_Gs : partialX (Gs.dx.val) p + partialZ (Gs.dz.val) p =
        laplacian2D (fun q ↦ ∑ b ∈ s, (F b).val q) p := by
      have hx1 : Gs.dx.val = partialX Gs.val := funext Gs.dx_apply
      have hz1 : Gs.dz.val = partialZ Gs.val := funext Gs.dz_apply
      rw [hx1, hz1, ← hGs_eq, laplacian2D_def]
    have hlap_Fa : partialX ((F a).dx.val) p + partialZ ((F a).dz.val) p =
        laplacian2D (F a).val p := by
      have hx1 : (F a).dx.val = partialX (F a).val := funext (F a).dx_apply
      have hz1 : (F a).dz.val = partialZ (F a).val := funext (F a).dz_apply
      rw [hx1, hz1, laplacian2D_def]
    rw [Finset.sum_insert ha, ← ih, ← hlap_Gs, ← hlap_Fa]
    ring

/-- Opposite-wavevector conjugate partner `(σ, -k)` of a mode `α = (σ, k)`. -/
noncomputable def WaveMode2D.conjPartner (α : WaveMode2D) : WaveMode2D :=
  ⟨α.branch, -α.k⟩

@[simp]
lemma WaveMode2D.conjPartner_involutive (α : WaveMode2D) :
    α.conjPartner.conjPartner = α := by
  cases α
  simp [WaveMode2D.conjPartner]

/-- Exact modal diagonalization of total Boussinesq energy (`eq:energy z`, line 287):
for a finite mode set `S` closed under `(σ, k) ↦ (σ, -k)` with `k ≠ 0` on `[0, L]²` (`L ≠ 0`,
`N ≠ 0`) and amplitudes satisfying the reality condition `Z_{(σ, -k)} = star (Z_{(σ, k)})`,
the PDE energy `boussinesqEnergy N ψ η` equals `∑_{α ∈ S} modalEnergy (Z α)`. -/
theorem boussinesqEnergy_modal_eq {L : ℝ} (hL : L ≠ 0) {N : ℝ} (hN : N ≠ 0)
    (S : Finset WaveMode2D)
    (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (hk_ne : ∀ α ∈ S, α.k ≠ 0)
    (hclosed : ∀ α ∈ S, α.conjPartner ∈ S)
    (Z : WaveMode2D → ℂ)
    (hreal : ∀ α ∈ S, Z α.conjPartner = star (Z α)) :
    boussinesqEnergy N (modalPsiField hL S hper Z) (modalEtaField hL N S hper Z) =
      ∑ α ∈ S, modalEnergy (Z α) := by
  classical
  let ψF : {α // α ∈ S} → PeriodicScalar2D L := fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (1 / (L * Real.sqrt 2 * α.1.wavenumber)) (Z α.1)
  let ηF : {α // α ∈ S} → PeriodicScalar2D L := fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (-(α.1.branch.sign / (L * Real.sqrt 2 * N))) (Z α.1)
  let ψ := modalPsiField hL S hper Z
  let η := modalEtaField hL N S hper Z
  let U : Finset {α // α ∈ S} := Finset.univ
  have hψ_fn : ψ.val = fun q ↦ ∑ α ∈ U, (ψF α).val q :=
    funext (modalPsiField_apply hL S hper Z)
  have hη_fn : η.val = fun q ↦ ∑ α ∈ U, (ηF α).val q :=
    funext (modalEtaField_apply hL N S hper Z)
  let pairTerm : {α // α ∈ S} → {α // α ∈ S} → PeriodicScalar2D L := fun α β ↦
    (((ψF α).mul (ψF β)).smul (α.1.wavenumber ^ 2)).add
      (((ηF α).mul (ηF β)).smul (N ^ 2))
  obtain ⟨G_all, hG_val, hG_int⟩ :=
    finset_sum_periodic (U ×ˢ U) (fun p ↦ pairTerm p.1.1 p.1.2)
  have hG_sum_val : ∀ p : ℝ × ℝ, G_all.val p = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).val p := by
    intro p
    rw [hG_val p]
    calc (∑ a : {x // x ∈ U ×ˢ U}, (pairTerm a.1.1 a.1.2).val p)
        = ∑ q ∈ (U ×ˢ U).attach, (pairTerm q.1.1 q.1.2).val p := by
            simp [Finset.univ_eq_attach]
      _ = ∑ q ∈ U ×ˢ U, (pairTerm q.1 q.2).val p :=
            Finset.sum_attach (U ×ˢ U) (fun q ↦ (pairTerm q.1 q.2).val p)
      _ = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).val p :=
            Finset.sum_product U U (fun q ↦ (pairTerm q.1 q.2).val p)
  have hG_sum_int : G_all.boxIntegral = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).boxIntegral := by
    rw [hG_int]
    calc (∑ a : {x // x ∈ U ×ˢ U}, (pairTerm a.1.1 a.1.2).boxIntegral)
        = ∑ q ∈ (U ×ˢ U).attach, (pairTerm q.1.1 q.1.2).boxIntegral := by
            simp [Finset.univ_eq_attach]
      _ = ∑ q ∈ U ×ˢ U, (pairTerm q.1 q.2).boxIntegral :=
            Finset.sum_attach (U ×ˢ U) (fun q ↦ (pairTerm q.1 q.2).boxIntegral)
      _ = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).boxIntegral :=
            Finset.sum_product U U (fun q ↦ (pairTerm q.1 q.2).boxIntegral)
  have hpoint : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ.val p + N ^ 2 * (η.val p) ^ 2 = G_all.val p := by
    intro p
    rw [hG_sum_val p, hψ_fn, laplacian2D_finset_sum U ψF p, hη_fn]
    have hlap_each : ∀ β ∈ U,
        laplacian2D (ψF β).val p = -β.1.wavenumber ^ 2 * (ψF β).val p := by
      intro β _
      dsimp only [ψF, WaveMode2D.wavenumber]
      exact laplacian2D_periodicFourierRe hL β.1.k (hper β.1 β.2) _ (Z β.1) p
    rw [Finset.sum_congr rfl fun β hβ ↦ hlap_each β hβ]
    have h1 : -(∑ α ∈ U, (ψF α).val p) * (∑ β ∈ U, -β.1.wavenumber ^ 2 * (ψF β).val p) =
        ∑ α ∈ U, ∑ β ∈ U, β.1.wavenumber ^ 2 * ((ψF α).val p * (ψF β).val p) := by
      rw [neg_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    have h1_symm : ∑ α ∈ U, ∑ β ∈ U, β.1.wavenumber ^ 2 * ((ψF α).val p * (ψF β).val p) =
        ∑ α ∈ U, ∑ β ∈ U, α.1.wavenumber ^ 2 * ((ψF α).val p * (ψF β).val p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    have h2 : N ^ 2 * (∑ α ∈ U, (ηF α).val p) ^ 2 =
        ∑ α ∈ U, ∑ β ∈ U, N ^ 2 * ((ηF α).val p * (ηF β).val p) := by
      have hsq : (∑ α ∈ U, (ηF α).val p) ^ 2 =
          ∑ α ∈ U, ∑ β ∈ U, (ηF α).val p * (ηF β).val p := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [hsq, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    rw [h1, h1_symm, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp [pairTerm, PeriodicScalar2D.add_apply, PeriodicScalar2D.smul_apply,
      PeriodicScalar2D.mul_apply]
  have hint_eq : boussinesqEnergy N ψ η = G_all.boxIntegral := by
    rw [boussinesqEnergy_def, PeriodicScalar2D.boxIntegral_def]
    congr 1 with x; congr 1 with z; exact hpoint (x, z)
  rw [hint_eq, hG_sum_int]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpair_eval : ∀ α β : {α // α ∈ S},
      (pairTerm α β).boxIntegral =
        (1 / 4 : ℝ) * (1 + α.1.branch.sign * β.1.branch.sign) *
          ((if α.1.k = β.1.k then (Z α.1 * star (Z β.1)).re else 0) +
           (if α.1.k + β.1.k = 0 then (Z α.1 * Z β.1).re else 0)) := by
    intro α β
    have hKα : α.1.wavenumber ≠ 0 := (α.1.wavenumber_pos (hk_ne α.1 α.2)).ne'
    dsimp only [pairTerm, ψF, ηF]
    rw [PeriodicScalar2D.boxIntegral_of_add, PeriodicScalar2D.boxIntegral_smul,
      PeriodicScalar2D.boxIntegral_smul,
      boxIntegral_fourierRe_mul hL (hper α.1 α.2) (hper β.1 β.2),
      boxIntegral_fourierRe_mul hL (hper α.1 α.2) (hper β.1 β.2)]
    by_cases hk_eq : α.1.k = β.1.k
    · have hk_sum : α.1.k + β.1.k ≠ 0 := by
        intro hsum
        apply hk_ne α.1 α.2
        rw [← hk_eq] at hsum
        have h2 : (2 : ℝ) • α.1.k = 0 := by rw [two_smul]; exact hsum
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hK_eq : β.1.wavenumber = α.1.wavenumber := by
        unfold WaveMode2D.wavenumber; rw [hk_eq]
      have hk_sum' : β.1.k + β.1.k ≠ 0 := by rwa [hk_eq] at hk_sum
      simp only [hk_eq, hk_sum', ↓reduceIte, hK_eq]
      field_simp [hL, hN, hKα, hsqrt]
      rw [hsq2]
      ring
    · by_cases hk_sum : α.1.k + β.1.k = 0
      · have hβk : β.1.k = -α.1.k := eq_neg_of_add_eq_zero_right hk_sum
        have hK_eq : β.1.wavenumber = α.1.wavenumber := by
          unfold WaveMode2D.wavenumber; rw [hβk, norm_neg]
        simp only [hk_eq, hk_sum, ↓reduceIte, hK_eq]
        field_simp [hL, hN, hKα, hsqrt]
        rw [hsq2]
        ring
      · simp only [hk_eq, hk_sum, ↓reduceIte]
        ring
  have hinner_sum : ∀ α : {α // α ∈ S},
      (∑ β ∈ U, (pairTerm α β).boxIntegral) = modalEnergy (Z α.1) := by
    intro α
    have hrew : (∑ β ∈ U, (pairTerm α β).boxIntegral) =
        ∑ β ∈ S, (1 / 4 : ℝ) * (1 + α.1.branch.sign * β.branch.sign) *
          ((if α.1.k = β.k then (Z α.1 * star (Z β)).re else 0) +
           (if α.1.k + β.k = 0 then (Z α.1 * Z β).re else 0)) := by
      rw [Finset.sum_congr rfl fun β _ ↦ hpair_eval α β]
      simpa [U, Finset.univ_eq_attach] using Finset.sum_attach S fun β ↦
        (1 / 4 : ℝ) * (1 + α.1.branch.sign * β.branch.sign) *
          ((if α.1.k = β.k then (Z α.1 * star (Z β)).re else 0) +
           (if α.1.k + β.k = 0 then (Z α.1 * Z β).re else 0))
    rw [hrew]
    have hα_conj : α.1.conjPartner ∈ S := hclosed α.1 α.2
    have hneq_partner : α.1.conjPartner ≠ α.1 := by
      intro heq
      apply hk_ne α.1 α.2
      have hk_neg : -α.1.k = α.1.k := congrArg WaveMode2D.k heq
      have h2 : (2 : ℝ) • α.1.k = 0 := by
        rw [two_smul]
        calc α.1.k + α.1.k = α.1.k + -α.1.k := by rw [hk_neg]
          _ = 0 := add_neg_cancel α.1.k
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hrest : ∀ β ∈ S, β ≠ α.1 → β ≠ α.1.conjPartner →
        (1 / 4 : ℝ) * (1 + α.1.branch.sign * β.branch.sign) *
          ((if α.1.k = β.k then (Z α.1 * star (Z β)).re else 0) +
           (if α.1.k + β.k = 0 then (Z α.1 * Z β).re else 0)) = 0 := by
      intro β _ hβ1 hβ2
      by_cases hbr : α.1.branch = β.branch
      · have hk1 : α.1.k ≠ β.k := by
          intro hkeq
          apply hβ1
          rcases α with ⟨⟨b1, k1⟩, _⟩; cases β
          dsimp only at hbr hkeq; subst hbr hkeq; rfl
        have hk2 : α.1.k + β.k ≠ 0 := by
          intro hksum
          apply hβ2
          have hbk : β.k = -α.1.k := eq_neg_of_add_eq_zero_right hksum
          rcases α with ⟨⟨b1, k1⟩, _⟩; cases β
          dsimp only [WaveMode2D.conjPartner] at hbr hbk ⊢
          subst hbr hbk; rfl
        simp only [hk1, hk2, ↓reduceIte]
        ring
      · have hsign : 1 + α.1.branch.sign * β.branch.sign = 0 := by
          cases h1 : α.1.branch <;> cases h2 : β.branch
          · exact absurd (h1.trans h2.symm) hbr
          · norm_num
          · norm_num
          · exact absurd (h1.trans h2.symm) hbr
        rw [hsign]
        ring
    have hsub : ({α.1, α.1.conjPartner} : Finset WaveMode2D) ⊆ S := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact α.2
      · exact hα_conj
    rw [← Finset.sum_subset hsub (fun β hβ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hrest β hβ hnot.1 hnot.2)]
    rw [Finset.sum_pair hneq_partner.symm]
    have hsum_self : α.1.k + α.1.k ≠ 0 := by
      intro hs
      apply hk_ne α.1 α.2
      have h2 : (2 : ℝ) • α.1.k = 0 := by rw [two_smul]; exact hs
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hneq_k : α.1.k ≠ α.1.conjPartner.k := by
      intro hk_eq
      apply hsum_self
      have h1 := congrArg (fun v ↦ α.1.k + v) hk_eq
      dsimp only [WaveMode2D.conjPartner] at h1
      rw [add_neg_cancel] at h1
      exact h1
    have hsum_partner : α.1.k + α.1.conjPartner.k = 0 := by
      simp [WaveMode2D.conjPartner]
    have hbr_partner : α.1.conjPartner.branch = α.1.branch := rfl
    simp only [hsum_self, hneq_k, hsum_partner, ↓reduceIte, hbr_partner,
      α.1.branch.sign_mul_self, hreal α.1 α.2]
    unfold modalEnergy
    ring
  rw [Finset.sum_congr rfl fun α _ ↦ hinner_sum α]
  simpa [U, Finset.univ_eq_attach] using Finset.sum_attach S fun α ↦ modalEnergy (Z α)

/-- Exact modal diagonalization of Boussinesq pseudomomentum (`eq:PM z`, line 300, with the
exact `1 / 2` factor from `eq:pm` `C = -(1 / (2 N²)) [[0, 1], [1, 0]]`):
for a finite conjugate-closed mode set `S` with `k ≠ 0`, `k_x ≠ 0` (`L ≠ 0`, `N ≠ 0`) and
`Z_{(σ, -k)} = star (Z_{(σ, k)})`,
`boussinesqPseudomomentum ψ η = (1 / 2) * ∑_{α ∈ S} horizontalSlowness N α * modalEnergy (Z α)`. -/
theorem boussinesqPseudomomentum_modal_eq {L : ℝ} (hL : L ≠ 0) {N : ℝ} (hN : N ≠ 0)
    (S : Finset WaveMode2D)
    (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k)
    (hk_ne : ∀ α ∈ S, α.k ≠ 0)
    (hkx_ne : ∀ α ∈ S, α.kx ≠ 0)
    (hclosed : ∀ α ∈ S, α.conjPartner ∈ S)
    (Z : WaveMode2D → ℂ)
    (hreal : ∀ α ∈ S, Z α.conjPartner = star (Z α)) :
    boussinesqPseudomomentum (modalPsiField hL S hper Z) (modalEtaField hL N S hper Z) =
      (1 / 2 : ℝ) * ∑ α ∈ S, horizontalSlowness N α * modalEnergy (Z α) := by
  classical
  let ψF : {α // α ∈ S} → PeriodicScalar2D L := fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (1 / (L * Real.sqrt 2 * α.1.wavenumber)) (Z α.1)
  let ηF : {α // α ∈ S} → PeriodicScalar2D L := fun α ↦
    periodicFourierRe hL α.1.k (hper α.1 α.2)
      (-(α.1.branch.sign / (L * Real.sqrt 2 * N))) (Z α.1)
  let ψ := modalPsiField hL S hper Z
  let η := modalEtaField hL N S hper Z
  let U : Finset {α // α ∈ S} := Finset.univ
  have hψ_fn : ψ.val = fun q ↦ ∑ α ∈ U, (ψF α).val q :=
    funext (modalPsiField_apply hL S hper Z)
  have hη_fn : η.val = fun q ↦ ∑ α ∈ U, (ηF α).val q :=
    funext (modalEtaField_apply hL N S hper Z)
  let pairTerm : {α // α ∈ S} → {α // α ∈ S} → PeriodicScalar2D L := fun α β ↦
    ((ηF α).mul (ψF β)).smul (-β.1.wavenumber ^ 2)
  obtain ⟨G_all, hG_val, hG_int⟩ :=
    finset_sum_periodic (U ×ˢ U) (fun p ↦ pairTerm p.1.1 p.1.2)
  have hG_sum_val : ∀ p : ℝ × ℝ, G_all.val p = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).val p := by
    intro p
    rw [hG_val p]
    calc (∑ a : {x // x ∈ U ×ˢ U}, (pairTerm a.1.1 a.1.2).val p)
        = ∑ q ∈ (U ×ˢ U).attach, (pairTerm q.1.1 q.1.2).val p := by
            simp [Finset.univ_eq_attach]
      _ = ∑ q ∈ U ×ˢ U, (pairTerm q.1 q.2).val p :=
            Finset.sum_attach (U ×ˢ U) (fun q ↦ (pairTerm q.1 q.2).val p)
      _ = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).val p :=
            Finset.sum_product U U (fun q ↦ (pairTerm q.1 q.2).val p)
  have hG_sum_int : G_all.boxIntegral = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).boxIntegral := by
    rw [hG_int]
    calc (∑ a : {x // x ∈ U ×ˢ U}, (pairTerm a.1.1 a.1.2).boxIntegral)
        = ∑ q ∈ (U ×ˢ U).attach, (pairTerm q.1.1 q.1.2).boxIntegral := by
            simp [Finset.univ_eq_attach]
      _ = ∑ q ∈ U ×ˢ U, (pairTerm q.1 q.2).boxIntegral :=
            Finset.sum_attach (U ×ˢ U) (fun q ↦ (pairTerm q.1 q.2).boxIntegral)
      _ = ∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).boxIntegral :=
            Finset.sum_product U U (fun q ↦ (pairTerm q.1 q.2).boxIntegral)
  have hpoint : ∀ p : ℝ × ℝ, η.val p * laplacian2D ψ.val p = G_all.val p := by
    intro p
    rw [hG_sum_val p, hη_fn, hψ_fn, laplacian2D_finset_sum U ψF p]
    have hlap_each : ∀ β ∈ U,
        laplacian2D (ψF β).val p = -β.1.wavenumber ^ 2 * (ψF β).val p := by
      intro β _
      dsimp only [ψF, WaveMode2D.wavenumber]
      exact laplacian2D_periodicFourierRe hL β.1.k (hper β.1 β.2) _ (Z β.1) p
    rw [Finset.sum_congr rfl fun β hβ ↦ hlap_each β hβ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [pairTerm, PeriodicScalar2D.smul_apply, PeriodicScalar2D.mul_apply]
    ring
  have hint_eq : boussinesqPseudomomentum ψ η = G_all.boxIntegral := by
    rw [boussinesqPseudomomentum_def, PeriodicScalar2D.boxIntegral_def]
    congr 1 with x; congr 1 with z; exact hpoint (x, z)
  rw [hint_eq, hG_sum_int]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpair_eval : ∀ α β : {α // α ∈ S},
      (pairTerm α β).boxIntegral =
        (α.1.branch.sign * β.1.wavenumber / (4 * N)) *
          ((if α.1.k = β.1.k then (Z α.1 * star (Z β.1)).re else 0) +
           (if α.1.k + β.1.k = 0 then (Z α.1 * Z β.1).re else 0)) := by
    intro α β
    have hKβ : β.1.wavenumber ≠ 0 := (β.1.wavenumber_pos (hk_ne β.1 β.2)).ne'
    dsimp only [pairTerm, ψF, ηF]
    rw [PeriodicScalar2D.boxIntegral_smul,
      boxIntegral_fourierRe_mul hL (hper α.1 α.2) (hper β.1 β.2)]
    field_simp [hL, hN, hKβ, hsqrt]
    rw [hsq2]
    ring
  have hattach_prod :
      (∑ α ∈ U, ∑ β ∈ U, (pairTerm α β).boxIntegral) =
      ∑ α ∈ S, ∑ β ∈ S,
        (α.branch.sign * β.wavenumber / (4 * N)) *
          ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
           (if α.k + β.k = 0 then (Z α * Z β).re else 0)) := by
    rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hpair_eval α β]
    have hinner_att : ∀ α : {α // α ∈ S},
        (∑ β ∈ U, (α.1.branch.sign * β.1.wavenumber / (4 * N)) *
          ((if α.1.k = β.1.k then (Z α.1 * star (Z β.1)).re else 0) +
           (if α.1.k + β.1.k = 0 then (Z α.1 * Z β.1).re else 0))) =
        ∑ β ∈ S, (α.1.branch.sign * β.wavenumber / (4 * N)) *
          ((if α.1.k = β.k then (Z α.1 * star (Z β)).re else 0) +
           (if α.1.k + β.k = 0 then (Z α.1 * Z β).re else 0)) := by
      intro α
      simpa [U, Finset.univ_eq_attach] using Finset.sum_attach S fun β ↦
        (α.1.branch.sign * β.wavenumber / (4 * N)) *
          ((if α.1.k = β.k then (Z α.1 * star (Z β)).re else 0) +
           (if α.1.k + β.k = 0 then (Z α.1 * Z β).re else 0))
    rw [Finset.sum_congr rfl fun α _ ↦ hinner_att α]
    simpa [U, Finset.univ_eq_attach] using Finset.sum_attach S fun α ↦ ∑ β ∈ S,
      (α.branch.sign * β.wavenumber / (4 * N)) *
        ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
         (if α.k + β.k = 0 then (Z α * Z β).re else 0))
  rw [hattach_prod]
  have hsymm_sum :
      (∑ α ∈ S, ∑ β ∈ S,
        (α.branch.sign * β.wavenumber / (4 * N)) *
          ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
           (if α.k + β.k = 0 then (Z α * Z β).re else 0))) =
      ∑ α ∈ S, ∑ β ∈ S,
        ((α.branch.sign + β.branch.sign) * α.wavenumber / (8 * N)) *
          ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
           (if α.k + β.k = 0 then (Z α * Z β).re else 0)) := by
    let term : WaveMode2D → WaveMode2D → ℝ := fun α β ↦
      (α.branch.sign * β.wavenumber / (4 * N)) *
        ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
         (if α.k + β.k = 0 then (Z α * Z β).re else 0))
    have hswap : (∑ α ∈ S, ∑ β ∈ S, term α β) = ∑ α ∈ S, ∑ β ∈ S, term β α := Finset.sum_comm
    have hpair_add : ∀ α ∈ S, ∀ β ∈ S,
        term α β + term β α =
          ((α.branch.sign + β.branch.sign) * α.wavenumber / (4 * N)) *
            ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
             (if α.k + β.k = 0 then (Z α * Z β).re else 0)) := by
      intro α _ β _
      dsimp only [term]
      by_cases hk1 : α.k = β.k
      · have hK_eq : β.wavenumber = α.wavenumber := by
          unfold WaveMode2D.wavenumber; rw [hk1]
        have hconj_re : (Z β * star (Z α)).re = (Z α * star (Z β)).re := by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hk1, hK_eq, hconj_re, mul_comm (Z β) (Z α)]
        simp only [↓reduceIte]
        ring
      · have hk1' : β.k ≠ α.k := fun h ↦ hk1 h.symm
        simp only [hk1, hk1', ↓reduceIte]
        by_cases hk2 : α.k + β.k = 0
        · have hbk : β.k = -α.k := eq_neg_of_add_eq_zero_right hk2
          have hK_eq : β.wavenumber = α.wavenumber := by
            unfold WaveMode2D.wavenumber; rw [hbk, norm_neg]
          have hk2' : β.k + α.k = 0 := by rw [add_comm]; exact hk2
          simp only [hk2, hk2', ↓reduceIte, hK_eq]
          have hmul_comm : Z β * Z α = Z α * Z β := mul_comm (Z β) (Z α)
          rw [hmul_comm]
          ring
        · have hk2' : β.k + α.k ≠ 0 := by rw [add_comm]; exact hk2
          simp only [hk2, hk2', ↓reduceIte]
          ring
    have hdouble : 2 * (∑ α ∈ S, ∑ β ∈ S, term α β) =
        ∑ α ∈ S, ∑ β ∈ S, (term α β + term β α) := by
      calc 2 * (∑ α ∈ S, ∑ β ∈ S, term α β) =
            (∑ α ∈ S, ∑ β ∈ S, term α β) + (∑ α ∈ S, ∑ β ∈ S, term β α) := by
            linarith [hswap]
        _ = ∑ α ∈ S, ∑ β ∈ S, (term α β + term β α) := by
            simp_rw [← Finset.sum_add_distrib]
    have hrhs : ∑ α ∈ S, ∑ β ∈ S, (term α β + term β α) =
        2 * ∑ α ∈ S, ∑ β ∈ S,
          ((α.branch.sign + β.branch.sign) * α.wavenumber / (8 * N)) *
            ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
             (if α.k + β.k = 0 then (Z α * Z β).re else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [hpair_add α hα β hβ]
      ring
    dsimp only [term] at hdouble hrhs
    linarith
  rw [hsymm_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hs_eq := horizontalSlowness_eq hN (hk_ne α hα) (hkx_ne α hα)
  have hα_conj : α.conjPartner ∈ S := hclosed α hα
  have hneq_partner : α.conjPartner ≠ α := by
    intro heq
    apply hk_ne α hα
    have hk_neg : -α.k = α.k := congrArg WaveMode2D.k heq
    have h2 : (2 : ℝ) • α.k = 0 := by
      rw [two_smul]
      calc α.k + α.k = α.k + -α.k := by rw [hk_neg]
        _ = 0 := add_neg_cancel α.k
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hrest : ∀ β ∈ S, β ≠ α → β ≠ α.conjPartner →
      ((α.branch.sign + β.branch.sign) * α.wavenumber / (8 * N)) *
        ((if α.k = β.k then (Z α * star (Z β)).re else 0) +
         (if α.k + β.k = 0 then (Z α * Z β).re else 0)) = 0 := by
    intro β _ hβ1 hβ2
    by_cases hbr : α.branch = β.branch
    · have hk1 : α.k ≠ β.k := by
        intro hkeq
        apply hβ1
        cases α; cases β; dsimp only at hbr hkeq; subst hbr hkeq; rfl
      have hk2 : α.k + β.k ≠ 0 := by
        intro hksum
        apply hβ2
        have hbk : β.k = -α.k := eq_neg_of_add_eq_zero_right hksum
        cases α; cases β
        dsimp only [WaveMode2D.conjPartner] at hbr hbk ⊢
        subst hbr hbk; rfl
      simp only [hk1, hk2, ↓reduceIte]
      ring
    · have hsign : α.branch.sign + β.branch.sign = 0 := by
        cases h1 : α.branch <;> cases h2 : β.branch
        · exact absurd (h1.trans h2.symm) hbr
        · norm_num
        · norm_num
        · exact absurd (h1.trans h2.symm) hbr
      rw [hsign]
      ring
  have hsub : ({α, α.conjPartner} : Finset WaveMode2D) ⊆ S := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hα
    · exact hα_conj
  rw [← Finset.sum_subset hsub (fun β hβ hnot ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hrest β hβ hnot.1 hnot.2)]
  rw [Finset.sum_pair hneq_partner.symm]
  have hsum_self : α.k + α.k ≠ 0 := by
    intro hs
    apply hk_ne α hα
    have h2 : (2 : ℝ) • α.k = 0 := by rw [two_smul]; exact hs
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hneq_k : α.k ≠ α.conjPartner.k := by
    intro hk_eq
    apply hsum_self
    have h1 := congrArg (fun v ↦ α.k + v) hk_eq
    dsimp only [WaveMode2D.conjPartner] at h1
    rw [add_neg_cancel] at h1
    exact h1
  have hsum_partner : α.k + α.conjPartner.k = 0 := by
    simp [WaveMode2D.conjPartner]
  have hbr_partner : α.conjPartner.branch = α.branch := rfl
  simp only [hsum_self, hneq_k, hsum_partner, ↓reduceIte, hbr_partner,
    hreal α hα, hs_eq]
  unfold modalEnergy
  ring

/-- Single-mode witness for the `1 / 2` factor discrepancy in `eq:PM z` (`main.tex` line 300):
for `L = 2π`, `N = 1`, `k = (1, 0)` on the right-going branch `σ = +1` with unit amplitude
`Z_{(+, k)} = Z_{(+, -k)} = 1`, `boussinesqEnergy = ∑_{α ∈ S} modalEnergy (Z α) = 2`, whereas
`boussinesqPseudomomentum = 1 ≠ 2 = ∑_{α ∈ S} horizontalSlowness N α * modalEnergy (Z α)`. -/
theorem boussinesqPseudomomentum_printed_sum_discrepancy :
    ∃ (L N : ℝ) (hL : L ≠ 0) (S : Finset WaveMode2D)
      (hper : ∀ α ∈ S, IsPeriodicWavevector L α.k) (Z : WaveMode2D → ℂ),
      0 < L ∧ 0 < N ∧ S.Nonempty ∧
      (∀ α ∈ S, α.k ≠ 0 ∧ α.kx ≠ 0 ∧ α.conjPartner ∈ S ∧ Z α.conjPartner = star (Z α)) ∧
      boussinesqEnergy N (modalPsiField hL S hper Z) (modalEtaField hL N S hper Z) =
        ∑ α ∈ S, modalEnergy (Z α) ∧
      boussinesqPseudomomentum (modalPsiField hL S hper Z) (modalEtaField hL N S hper Z) ≠
        ∑ α ∈ S, horizontalSlowness N α * modalEnergy (Z α) := by
  classical
  let L : ℝ := 2 * Real.pi
  have hL_pos : 0 < L := Real.two_pi_pos
  have hL : L ≠ 0 := hL_pos.ne'
  let k0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hk0_0 : k0 0 = 1 := by simp [k0]
  have hk0_1 : k0 1 = 0 := by simp [k0]
  have hk0_ne : k0 ≠ 0 := by
    intro h
    have h1 : k0 0 = 0 := by rw [h]; simp
    linarith
  have hk0_per : IsPeriodicWavevector L k0 := by
    refine ⟨1, 0, ?_, ?_⟩
    · rw [hk0_0]; dsimp only [L]; simp only [Int.cast_one, mul_one]; exact (div_self hL).symm
    · rw [hk0_1]; simp
  let α_pos : WaveMode2D := ⟨.plus, k0⟩
  let α_neg : WaveMode2D := α_pos.conjPartner
  let S : Finset WaveMode2D := {α_pos, α_neg}
  have hper : ∀ α ∈ S, IsPeriodicWavevector L α.k := by
    intro α hα
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · exact hk0_per
    · exact hk0_per.neg
  have hneq : α_pos ≠ α_neg := by
    intro heq
    have h0 : k0 0 = (-k0) 0 := congrArg (fun m : WaveMode2D ↦ m.k 0) heq
    simp only [PiLp.neg_apply, hk0_0] at h0
    linarith
  have hk_ne : ∀ α ∈ S, α.k ≠ 0 := by
    intro α hα
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · exact hk0_ne
    · exact neg_ne_zero.mpr hk0_ne
  have hkx_ne : ∀ α ∈ S, α.kx ≠ 0 := by
    intro α hα
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · rw [WaveMode2D.kx_def, hk0_0]; norm_num
    · rw [WaveMode2D.kx_def]; dsimp only [α_neg, WaveMode2D.conjPartner]
      rw [PiLp.neg_apply, hk0_0]; norm_num
  have hclosed : ∀ α ∈ S, α.conjPartner ∈ S := by
    intro α hα
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hα with rfl | rfl
    · exact Or.inr rfl
    · left; exact α_pos.conjPartner_involutive
  let Z : WaveMode2D → ℂ := fun _ ↦ 1
  have hreal : ∀ α ∈ S, Z α.conjPartner = star (Z α) := by
    intro _ _; simp [Z]
  refine ⟨L, 1, hL, S, hper, Z, hL_pos, zero_lt_one, ⟨α_pos, by simp [S]⟩,
    fun α hα ↦ ⟨hk_ne α hα, hkx_ne α hα, hclosed α hα, hreal α hα⟩,
    boussinesqEnergy_modal_eq hL one_ne_zero S hper hk_ne hclosed Z hreal, ?_⟩
  rw [boussinesqPseudomomentum_modal_eq hL one_ne_zero S hper hk_ne hkx_ne hclosed Z hreal]
  have hsum_pos : 0 < ∑ α ∈ S, horizontalSlowness 1 α * modalEnergy (Z α) := by
    rw [Finset.sum_pair hneq]
    have hs1 := horizontalSlowness_eq (N := 1) one_ne_zero hk0_ne (hkx_ne α_pos (by simp [S]))
    have hs2 := horizontalSlowness_eq (N := 1) one_ne_zero (neg_ne_zero.mpr hk0_ne)
      (hkx_ne α_neg (by simp [S]))
    have hm1 : modalEnergy (Z α_pos) = 1 := by simp [Z, modalEnergy]
    rw [hs1, hs2]
    dsimp only [Z] at hm1 ⊢
    rw [hm1]
    have hw1 : 0 < α_pos.wavenumber := α_pos.wavenumber_pos hk0_ne
    have hw2 : 0 < α_neg.wavenumber := α_neg.wavenumber_pos (neg_ne_zero.mpr hk0_ne)
    have hbr1 : α_pos.branch.sign = 1 := rfl
    have hbr2 : α_neg.branch.sign = 1 := rfl
    rw [hbr1, hbr2]
    linarith
  linarith

end Papers.arxiv_2311_04183
