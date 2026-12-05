module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09338.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Real and Complex $\Phi^{4}$ Lagrangians, Symmetries, and Euler-Lagrange Equations

Formalization of Sections 1 and 2 (`\label{INTRODUCTION}` and `\label{EOM}`,
Equations `(1)`–`(6.5)`) of Khan, Moodley, and Petruccione (`arXiv:2305.09338v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_09338.minkowskiGrad`, `Papers.arxiv_2305_09338.realPhi4LagDensity`,
  `Papers.arxiv_2305_09338.realPhi4Lagrangian`: spacetime gradient and real $\Phi^4$ Lagrangian
  with $\mathbb{Z}_2$ invariance (Eq. `(2)`), Eq. `(1)`/`(2)` coupling-constant discrepancy, and
  Eq. `(5)` potential lower bounds.
* `Papers.arxiv_2305_09338.complexPhiFromReal`,
  `Papers.arxiv_2305_09338.complexPhi4LagDensity`,
  `Papers.arxiv_2305_09338.twoFieldPhi4LagDensity`: complex scalar embedding and repaired
  two-field $\Phi^4$ Lagrangian (Eqs. `(3.1)`–`(3.3)`), with counterexamples to the printed
  Eqs. `(3.1)` and `(3.2.2)`.
* `Papers.arxiv_2305_09338.circleMulEquivSO2`, `Papers.arxiv_2305_09338.circleHomeomorphSO2`,
  `Papers.arxiv_2305_09338.addCircleMulEquivCircle`,
  `Papers.arxiv_2305_09338.addCircleMulEquivSO2`: repaired isomorphism
  $S^1 \cong \mathbb{R}/2\pi\mathbb{Z} \cong \mathrm{SO}(2)$ (Eqs. `(4.1)`–`(4.2.3)`), disproof of
  the printed $\mathbb{R}^+$ domain claim (`zero_not_mem_posReals`, `negTwoPi_not_mem_posReals`,
  `twoPiInt_not_subset_posReals`), and $U(1)$ / $\mathrm{SO}(2)$ Lagrangian invariance.
* `Papers.arxiv_2305_09338.kroneckerDelta`,
  `Papers.arxiv_2305_09338.eulerLagrange_realPhi4_eq`: Euler-Lagrange derivation of the
  $(1+d)$-dimensional and $(1+1)$-dimensional $\Phi^4$ PDEs (Eqs. `(6.1)`–`(6.5)`).
-/

public section

namespace Papers.arxiv_2305_09338

open Real Complex
open scoped RealInnerProductSpace ComplexConjugate Matrix

/-! ### Section 1: Real $\Phi^4$ Lagrangian, $\mathbb{Z}_2$ Symmetry, and Potential Bound -/

/-- Spacetime gradient `(∂_t φ, ∇_x φ)` in `MinkowskiSpace d`. -/
noncomputable def minkowskiGrad {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    MinkowskiSpace d :=
  (dt φ p, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ dspace φ i p))

theorem minkowskiGrad_def {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    minkowskiGrad φ p = (dt φ p, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ dspace φ i p)) := by
  rfl

@[simp]
theorem minkowskiGrad_fst {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    (minkowskiGrad φ p).1 = dt φ p := by
  rfl

@[simp]
theorem minkowskiGrad_snd {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) (i : Fin d) :
    (minkowskiGrad φ p).2 i = dspace φ i p := by
  rfl

theorem minkowskiInner_minkowskiGrad_self {d : ℕ} (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    minkowskiInner (minkowskiGrad φ p) (minkowskiGrad φ p) =
      dt φ p ^ 2 - ∑ i : Fin d, dspace φ i p ^ 2 := by
  rw [minkowskiInner_self, EuclideanSpace.norm_sq_eq]
  simp [minkowskiGrad_def]

theorem minkowskiGrad_neg {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    minkowskiGrad (fun q ↦ -φ q) p = -minkowskiGrad φ p := by
  ext i
  · simp [partialDir_neg]
  · simp [partialDir_neg]

theorem minkowskiGrad_const_mul {d : ℕ} (a : ℝ) {φ : MinkowskiSpace d → ℝ}
    {p : MinkowskiSpace d} (hφ : DifferentiableAt ℝ φ p) :
    minkowskiGrad (fun q ↦ a * φ q) p = a • minkowskiGrad φ p := by
  ext i
  · simp [partialDir_const_mul a φ _ p hφ]
  · simp [partialDir_const_mul a φ _ p hφ]

/-- Pointwise real $\Phi^4$ Lagrangian density
`1/2 * (⟨grad, grad⟩_η - m^2 * val^2) - (lamTilde / 24) * val^4`. -/
noncomputable def realPhi4LagDensity (d : ℕ) (m lamTilde : ℝ) (val : ℝ)
    (grad : MinkowskiSpace d) : ℝ :=
  (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * val ^ 2) - (lamTilde / 24 : ℝ) * val ^ 4

theorem realPhi4LagDensity_def (d : ℕ) (m lamTilde val : ℝ) (grad : MinkowskiSpace d) :
    realPhi4LagDensity d m lamTilde val grad =
      (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * val ^ 2) -
        (lamTilde / 24 : ℝ) * val ^ 4 := by
  rfl

/-- Real $\Phi^4$ Lagrangian evaluated on a field `φ : MinkowskiSpace d → ℝ` at `p`. -/
noncomputable def realPhi4Lagrangian (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) : ℝ :=
  realPhi4LagDensity d m lamTilde (φ p) (minkowskiGrad φ p)

theorem realPhi4Lagrangian_def (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    realPhi4Lagrangian d m lamTilde φ p =
      realPhi4LagDensity d m lamTilde (φ p) (minkowskiGrad φ p) := by
  rfl

theorem realPhi4Lagrangian_apply (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    realPhi4Lagrangian d m lamTilde φ p =
      (1 / 2 : ℝ) * (dt φ p ^ 2 - ∑ i : Fin d, dspace φ i p ^ 2 - m ^ 2 * φ p ^ 2) -
        (lamTilde / 24 : ℝ) * φ p ^ 4 := by
  rw [realPhi4Lagrangian_def, realPhi4LagDensity_def, minkowskiInner_minkowskiGrad_self]

/-- Literal printed Lagrangian density in Eq. `(1)` and Eq. `(2)` line 2, omitting `lamTilde`
before `1 / 4! = 1 / 24`. -/
noncomputable def realPhi4LagDensityPrinted (d : ℕ) (m : ℝ) (val : ℝ)
    (grad : MinkowskiSpace d) : ℝ :=
  (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * val ^ 2) - (1 / 24 : ℝ) * val ^ 4

theorem realPhi4LagDensityPrinted_def (d : ℕ) (m val : ℝ) (grad : MinkowskiSpace d) :
    realPhi4LagDensityPrinted d m val grad =
      (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * val ^ 2) - (1 / 24 : ℝ) * val ^ 4 := by
  rfl

theorem realPhi4LagDensityPrinted_eq_realPhi4LagDensity_one (d : ℕ) (m val : ℝ)
    (grad : MinkowskiSpace d) :
    realPhi4LagDensityPrinted d m val grad = realPhi4LagDensity d m 1 val grad := by
  rfl

/-- Counterexample showing the literal printed Eq. `(1)` / `(2)` line 2 omits `lamTilde` whenever
`lamTilde ≠ 1`. -/
theorem realPhi4LagDensityPrinted_ne_realPhi4LagDensity (d : ℕ) (m : ℝ) {lamTilde : ℝ}
    (h : lamTilde ≠ 1) :
    realPhi4LagDensityPrinted d m 1 (0 : MinkowskiSpace d) ≠
      realPhi4LagDensity d m lamTilde 1 0 := by
  rw [realPhi4LagDensityPrinted_def, realPhi4LagDensity_def]
  intro heq
  apply h
  linarith

theorem realPhi4LagDensityPrinted_ne_realPhi4LagDensity_six (d : ℕ) (m : ℝ) :
    realPhi4LagDensityPrinted d m 1 (0 : MinkowskiSpace d) ≠
      realPhi4LagDensity d m 6 1 0 :=
  realPhi4LagDensityPrinted_ne_realPhi4LagDensity d m (by norm_num)

theorem realPhi4LagDensity_neg (d : ℕ) (m lamTilde val : ℝ) (grad : MinkowskiSpace d) :
    realPhi4LagDensity d m lamTilde (-val) (-grad) =
      realPhi4LagDensity d m lamTilde val grad := by
  rw [realPhi4LagDensity_def, realPhi4LagDensity_def, minkowskiInner_neg_neg]
  ring

/-- Eq. `(2)`: $\mathbb{Z}_2$-invariance of `realPhi4Lagrangian` under `φ ↦ -φ`. -/
theorem realPhi4Lagrangian_neg (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    realPhi4Lagrangian d m lamTilde (fun q ↦ (-1 : ℝ) * φ q) p =
      realPhi4Lagrangian d m lamTilde φ p := by
  have hfn : (fun q ↦ (-1 : ℝ) * φ q) = fun q ↦ -φ q := by
    ext q
    ring
  rw [realPhi4Lagrangian_def, realPhi4Lagrangian_def, hfn, minkowskiGrad_neg, neg_one_mul]
  exact realPhi4LagDensity_neg d m lamTilde (φ p) (minkowskiGrad φ p)

/-- Eq. `(2)`: invariance of `realPhi4Lagrangian` under `ℤ₂ = {-1, 1}`. -/
theorem realPhi4Lagrangian_z2 (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    realPhi4Lagrangian d m lamTilde (fun q ↦ s * φ q) p =
      realPhi4Lagrangian d m lamTilde φ p := by
  rcases hs with rfl | rfl
  · exact realPhi4Lagrangian_neg d m lamTilde φ p
  · simp

/-- General vacuum-stability minorant for arbitrary real mass-squared `μSq` (covering both
positive mass-squared and symmetry-breaking `μSq < 0`) when `0 < lamTilde`. -/
theorem realPhi4Potential_minorant_signed {lamTilde : ℝ} (hlam : 0 < lamTilde) (μSq x : ℝ) :
    -(3 * μSq ^ 2) / (2 * lamTilde) ≤
      (1 / 2 : ℝ) * μSq * x ^ 2 + (lamTilde / 24 : ℝ) * x ^ 4 := by
  have hsq : 0 ≤ (lamTilde / 24 : ℝ) * (x ^ 2 + 6 * μSq / lamTilde) ^ 2 := by
    positivity
  have hid :
      (1 / 2 : ℝ) * μSq * x ^ 2 + (lamTilde / 24 : ℝ) * x ^ 4 -
          (-(3 * μSq ^ 2) / (2 * lamTilde)) =
        (lamTilde / 24 : ℝ) * (x ^ 2 + 6 * μSq / lamTilde) ^ 2 := by
    field_simp [hlam.ne']
    ring
  linarith

/-- Eq. `(5)` vacuum-stability minorant when `0 < lamTilde`. -/
theorem realPhi4Potential_minorant (m : ℝ) {lamTilde : ℝ} (hlam : 0 < lamTilde) :
    ∀ x : ℝ, -(3 * m ^ 4) / (2 * lamTilde) ≤
      (1 / 2 : ℝ) * m ^ 2 * x ^ 2 + (lamTilde / 24 : ℝ) * x ^ 4 := by
  intro x
  have h := realPhi4Potential_minorant_signed hlam (m ^ 2) x
  have hm4 : (m ^ 2) ^ 2 = m ^ 4 := by ring
  rwa [hm4] at h

/-- Eq. `(5)` nonnegativity of the real $\Phi^4$ potential when `0 ≤ lamTilde`. -/
theorem realPhi4Potential_nonneg (m : ℝ) {lamTilde : ℝ} (hlam : 0 ≤ lamTilde) :
    ∀ x : ℝ, 0 ≤ (1 / 2 : ℝ) * m ^ 2 * x ^ 2 + (lamTilde / 24 : ℝ) * x ^ 4 := by
  intro x
  positivity

/-- For `lamTilde < 0`, the real $\Phi^4$ potential is unbounded below. -/
theorem realPhi4Potential_unbounded_of_neg (m : ℝ) {lamTilde : ℝ} (hlam : lamTilde < 0)
    (B : ℝ) :
    ∃ x : ℝ, (1 / 2 : ℝ) * m ^ 2 * x ^ 2 + (lamTilde / 24 : ℝ) * x ^ 4 < B := by
  have hpos : 0 < -lamTilde := neg_pos.mpr hlam
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (12 * m ^ 2 / (-lamTilde) + max 0 (-B) / (-lamTilde / 24) + 1)
  refine ⟨(N : ℝ), ?_⟩
  have hNpos : (1 : ℝ) < N := by
    have : 0 ≤ 12 * m ^ 2 / (-lamTilde) := by positivity
    have : 0 ≤ max 0 (-B) / (-lamTilde / 24) := by positivity
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN2 : (N : ℝ) ^ 2 > 12 * m ^ 2 / (-lamTilde) + max 0 (-B) / (-lamTilde / 24) := by
    nlinarith
  have hbound : (1 / 2 : ℝ) * m ^ 2 * (N : ℝ) ^ 2 + (lamTilde / 24 : ℝ) * (N : ℝ) ^ 4 =
      (N : ℝ) ^ 2 * ((1 / 2 : ℝ) * m ^ 2 - (-lamTilde / 24) * (N : ℝ) ^ 2) := by
    ring
  have hinner : (-lamTilde / 24) * (N : ℝ) ^ 2 > (1 / 2 : ℝ) * m ^ 2 + max 0 (-B) := by
    have hmul : (-lamTilde / 24) * (12 * m ^ 2 / (-lamTilde) + max 0 (-B) / (-lamTilde / 24)) =
        (1 / 2 : ℝ) * m ^ 2 + max 0 (-B) := by
      field_simp [hlam.ne, hpos.ne']
      ring
    nlinarith
  have hdiff : (1 / 2 : ℝ) * m ^ 2 - (-lamTilde / 24) * (N : ℝ) ^ 2 < -max 0 (-B) := by linarith
  have hle0 : (1 / 2 : ℝ) * m ^ 2 - (-lamTilde / 24) * (N : ℝ) ^ 2 ≤ 0 := by
    have : 0 ≤ max 0 (-B) := le_max_left _ _
    linarith
  have hprod : ((N : ℝ) ^ 2 - 1) * ((1 / 2 : ℝ) * m ^ 2 - (-lamTilde / 24) * (N : ℝ) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hle0
  have hB : -max 0 (-B) ≤ B := by
    linarith [le_max_right 0 (-B)]
  linarith

/-! ### Section 2: Complexification and $S^1 \cong \mathrm{SO}(2)$ -/

/-- Complex scalar embedding `(1 / √2) * (φ₁ + i * φ₂)` from Eq. `(3.2.1)`. -/
noncomputable def complexPhiFromReal (φ₁ φ₂ : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ))

theorem complexPhiFromReal_def (φ₁ φ₂ : ℝ) :
    complexPhiFromReal φ₁ φ₂ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ)) := by
  rfl

/-- Literal printed Eq. `(3.2.2)`, which erroneously repeats `+ i` instead of `- i`. -/
noncomputable def complexPhiStarPrinted (φ₁ φ₂ : ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ))

theorem complexPhiStarPrinted_def (φ₁ φ₂ : ℝ) :
    complexPhiStarPrinted φ₁ φ₂ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ)) := by
  rfl

theorem complexPhiFromReal_star (φ₁ φ₂ : ℝ) :
    star (complexPhiFromReal φ₁ φ₂) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((φ₁ : ℂ) - Complex.I * (φ₂ : ℂ)) := by
  rw [complexPhiFromReal_def]
  simp [Complex.conj_ofReal, sub_eq_add_neg]

theorem complexPhiFromReal_norm_sq (φ₁ φ₂ : ℝ) :
    ‖complexPhiFromReal φ₁ φ₂‖ ^ 2 = (1 / 2 : ℝ) * (φ₁ ^ 2 + φ₂ ^ 2) := by
  rw [complexPhiFromReal_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hre : ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ)).re = φ₁ := by simp
  have him : ((φ₁ : ℂ) + Complex.I * (φ₂ : ℂ)).im = φ₂ := by simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, hsq]
  ring

/-- Counterexample showing literal Eq. `(3.2.2)` differs from `star (complexPhiFromReal φ₁ φ₂)`
whenever `φ₂ ≠ 0`. -/
theorem complexPhiStarPrinted_ne_star (φ₁ : ℝ) {φ₂ : ℝ} (h : φ₂ ≠ 0) :
    complexPhiStarPrinted φ₁ φ₂ ≠ star (complexPhiFromReal φ₁ φ₂) := by
  rw [complexPhiStarPrinted_def, complexPhiFromReal_star]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, add_zero,
    one_mul] at him
  have hsqrt : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  apply h
  linarith [mul_left_cancel₀ hsqrt
    (by linarith : (1 / Real.sqrt 2) * φ₂ = (1 / Real.sqrt 2) * (-φ₂))]

theorem complexPhiStarPrinted_ne_star_witness :
    complexPhiStarPrinted 0 1 ≠ star (complexPhiFromReal 0 1) :=
  complexPhiStarPrinted_ne_star 0 one_ne_zero

/-- Complex spacetime gradient `(∂_t φ, ∇_x φ)` induced by two real gradients. -/
noncomputable def complexGradFromReal {d : ℕ} (grad₁ grad₂ : MinkowskiSpace d) :
    ℂ × (Fin d → ℂ) :=
  (complexPhiFromReal grad₁.1 grad₂.1, fun i ↦ complexPhiFromReal (grad₁.2 i) (grad₂.2 i))

theorem complexGradFromReal_def {d : ℕ} (grad₁ grad₂ : MinkowskiSpace d) :
    complexGradFromReal grad₁ grad₂ =
      (complexPhiFromReal grad₁.1 grad₂.1,
        fun i ↦ complexPhiFromReal (grad₁.2 i) (grad₂.2 i)) := by
  rfl

@[simp]
theorem complexGradFromReal_fst {d : ℕ} (grad₁ grad₂ : MinkowskiSpace d) :
    (complexGradFromReal grad₁ grad₂).1 = complexPhiFromReal grad₁.1 grad₂.1 := by
  rfl

@[simp]
theorem complexGradFromReal_snd {d : ℕ} (grad₁ grad₂ : MinkowskiSpace d) (i : Fin d) :
    (complexGradFromReal grad₁ grad₂).2 i = complexPhiFromReal (grad₁.2 i) (grad₂.2 i) := by
  rfl

/-- Complex spacetime gradient `(∂_t φ, ∇_x φ)` of a complex scalar field `φ`. -/
noncomputable def complexGrad {d : ℕ} (φ : MinkowskiSpace d → ℂ) (p : MinkowskiSpace d) :
    ℂ × (Fin d → ℂ) :=
  (partialDir φ (timeDir d) p, fun i ↦ partialDir φ (spaceDir i) p)

theorem complexGrad_def {d : ℕ} (φ : MinkowskiSpace d → ℂ) (p : MinkowskiSpace d) :
    complexGrad φ p = (partialDir φ (timeDir d) p, fun i ↦ partialDir φ (spaceDir i) p) := by
  rfl

@[simp]
theorem complexGrad_fst {d : ℕ} (φ : MinkowskiSpace d → ℂ) (p : MinkowskiSpace d) :
    (complexGrad φ p).1 = partialDir φ (timeDir d) p := by
  rfl

@[simp]
theorem complexGrad_snd {d : ℕ} (φ : MinkowskiSpace d → ℂ) (p : MinkowskiSpace d) (i : Fin d) :
    (complexGrad φ p).2 i = partialDir φ (spaceDir i) p := by
  rfl

/-- Bilinear Minkowski contraction `u.1 * v.1 - ∑ i, u.2 i * v.2 i` on `ℂ × (Fin d → ℂ)`. -/
def complexMinkowskiInner {d : ℕ} (u v : ℂ × (Fin d → ℂ)) : ℂ :=
  u.1 * v.1 - ∑ i : Fin d, u.2 i * v.2 i

theorem complexMinkowskiInner_def {d : ℕ} (u v : ℂ × (Fin d → ℂ)) :
    complexMinkowskiInner u v = u.1 * v.1 - ∑ i : Fin d, u.2 i * v.2 i := by
  rfl

/-- Symbolic complex Eq. `(3.3)` expression `∂_μ φ ∂^μ φ* - m^2 φ* φ - lamTilde |φ|^4`. -/
noncomputable def complexPhi4LagExpr (d : ℕ) (m lamTilde : ℝ) (val valStar : ℂ)
    (grad gradStar : ℂ × (Fin d → ℂ)) : ℂ :=
  complexMinkowskiInner grad gradStar - (m : ℂ) ^ 2 * (valStar * val) -
    (lamTilde : ℂ) * ((‖val‖ : ℂ) ^ 4)

theorem complexPhi4LagExpr_def (d : ℕ) (m lamTilde : ℝ) (val valStar : ℂ)
    (grad gradStar : ℂ × (Fin d → ℂ)) :
    complexPhi4LagExpr d m lamTilde val valStar grad gradStar =
      complexMinkowskiInner grad gradStar - (m : ℂ) ^ 2 * (valStar * val) -
        (lamTilde : ℂ) * ((‖val‖ : ℂ) ^ 4) := by
  rfl

/-- Real-valued Eq. `(3.3)` complex $\Phi^4$ Lagrangian density. -/
noncomputable def complexPhi4LagDensity (d : ℕ) (m lamTilde : ℝ) (val : ℂ)
    (grad : ℂ × (Fin d → ℂ)) : ℝ :=
  ‖grad.1‖ ^ 2 - ∑ i : Fin d, ‖grad.2 i‖ ^ 2 - m ^ 2 * ‖val‖ ^ 2 - lamTilde * ‖val‖ ^ 4

theorem complexPhi4LagDensity_def (d : ℕ) (m lamTilde : ℝ) (val : ℂ)
    (grad : ℂ × (Fin d → ℂ)) :
    complexPhi4LagDensity d m lamTilde val grad =
      ‖grad.1‖ ^ 2 - ∑ i : Fin d, ‖grad.2 i‖ ^ 2 - m ^ 2 * ‖val‖ ^ 2 -
        lamTilde * ‖val‖ ^ 4 := by
  rfl

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem complexPhi4LagDensity_coe_eq_expr (d : ℕ) (m lamTilde : ℝ) (val : ℂ)
    (grad : ℂ × (Fin d → ℂ)) :
    ((complexPhi4LagDensity d m lamTilde val grad : ℝ) : ℂ) =
      complexPhi4LagExpr d m lamTilde val (star val) grad
        (star grad.1, fun i ↦ star (grad.2 i)) := by
  rw [complexPhi4LagDensity_def, complexPhi4LagExpr_def, complexMinkowskiInner_def]
  have hv : star val * val = ((‖val‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, mul_star_eq_norm_sq]
  simp only [mul_star_eq_norm_sq, hv, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- Complex $\Phi^4$ Lagrangian evaluated on a field `φ : MinkowskiSpace d → ℂ` at `p`. -/
noncomputable def complexPhi4Lagrangian (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℂ)
    (p : MinkowskiSpace d) : ℝ :=
  complexPhi4LagDensity d m lamTilde (φ p) (complexGrad φ p)

theorem complexPhi4Lagrangian_def (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℂ)
    (p : MinkowskiSpace d) :
    complexPhi4Lagrangian d m lamTilde φ p =
      complexPhi4LagDensity d m lamTilde (φ p) (complexGrad φ p) := by
  rfl

/-- Literal printed two-field Lagrangian density in Eq. `(3.1)`, with erroneous interaction
`+ (lamTilde / 4) * (val₁ + val₂)^2`. -/
noncomputable def twoFieldPhi4LagDensityPrinted (d : ℕ) (m lamTilde val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) : ℝ :=
  (1 / 2 : ℝ) * (minkowskiInner grad₁ grad₁ - m ^ 2 * val₁ ^ 2) +
    (1 / 2 : ℝ) * (minkowskiInner grad₂ grad₂ - m ^ 2 * val₂ ^ 2) +
    (lamTilde / 4 : ℝ) * (val₁ + val₂) ^ 2

theorem twoFieldPhi4LagDensityPrinted_def (d : ℕ) (m lamTilde val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) :
    twoFieldPhi4LagDensityPrinted d m lamTilde val₁ val₂ grad₁ grad₂ =
      (1 / 2 : ℝ) * (minkowskiInner grad₁ grad₁ - m ^ 2 * val₁ ^ 2) +
        (1 / 2 : ℝ) * (minkowskiInner grad₂ grad₂ - m ^ 2 * val₂ ^ 2) +
        (lamTilde / 4 : ℝ) * (val₁ + val₂) ^ 2 := by
  rfl

/-- Repaired two-field $\Phi^4$ Lagrangian density matching Eq. `(3.3)` under Eq. `(3.2.1)`,
with interaction `-(lamTilde / 4) * (val₁^2 + val₂^2)^2`. -/
noncomputable def twoFieldPhi4LagDensity (d : ℕ) (m lamTilde val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) : ℝ :=
  (1 / 2 : ℝ) * (minkowskiInner grad₁ grad₁ - m ^ 2 * val₁ ^ 2) +
    (1 / 2 : ℝ) * (minkowskiInner grad₂ grad₂ - m ^ 2 * val₂ ^ 2) -
    (lamTilde / 4 : ℝ) * (val₁ ^ 2 + val₂ ^ 2) ^ 2

theorem twoFieldPhi4LagDensity_def (d : ℕ) (m lamTilde val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) :
    twoFieldPhi4LagDensity d m lamTilde val₁ val₂ grad₁ grad₂ =
      (1 / 2 : ℝ) * (minkowskiInner grad₁ grad₁ - m ^ 2 * val₁ ^ 2) +
        (1 / 2 : ℝ) * (minkowskiInner grad₂ grad₂ - m ^ 2 * val₂ ^ 2) -
        (lamTilde / 4 : ℝ) * (val₁ ^ 2 + val₂ ^ 2) ^ 2 := by
  rfl

/-- Repaired two-field $\Phi^4$ Lagrangian evaluated on real fields `φ₁, φ₂`. -/
noncomputable def twoFieldPhi4Lagrangian (d : ℕ) (m lamTilde : ℝ)
    (φ₁ φ₂ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) : ℝ :=
  twoFieldPhi4LagDensity d m lamTilde (φ₁ p) (φ₂ p) (minkowskiGrad φ₁ p) (minkowskiGrad φ₂ p)

theorem twoFieldPhi4Lagrangian_def (d : ℕ) (m lamTilde : ℝ) (φ₁ φ₂ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p =
      twoFieldPhi4LagDensity d m lamTilde (φ₁ p) (φ₂ p)
        (minkowskiGrad φ₁ p) (minkowskiGrad φ₂ p) := by
  rfl

/-- Counterexample showing literal Eq. `(3.1)` does not equal Eq. `(3.3)` whenever
`lamTilde ≠ 0`. -/
theorem twoFieldPhi4LagDensityPrinted_ne_complexPhi4LagDensity (d : ℕ) (m : ℝ) {lamTilde : ℝ}
    (h : lamTilde ≠ 0) :
    twoFieldPhi4LagDensityPrinted d m lamTilde 1 0 0 0 ≠
      complexPhi4LagDensity d m lamTilde (complexPhiFromReal 1 0) (complexGradFromReal 0 0) := by
  rw [twoFieldPhi4LagDensityPrinted_def, complexPhi4LagDensity_def]
  have hp4 : ‖complexPhiFromReal 1 0‖ ^ 4 = (‖complexPhiFromReal 1 0‖ ^ 2) ^ 2 := by ring
  simp only [complexGradFromReal_fst, complexGradFromReal_snd, Prod.fst_zero, Prod.snd_zero,
    PiLp.zero_apply, hp4, complexPhiFromReal_norm_sq, minkowskiInner_self, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, one_pow, mul_one]
  intro heq
  apply h
  linarith

theorem twoFieldPhi4LagDensityPrinted_ne_complexPhi4LagDensity_witness (d : ℕ) :
    twoFieldPhi4LagDensityPrinted d 0 1 1 0 0 0 ≠
      complexPhi4LagDensity d 0 1 (complexPhiFromReal 1 0) (complexGradFromReal 0 0) :=
  twoFieldPhi4LagDensityPrinted_ne_complexPhi4LagDensity d 0 one_ne_zero

/-- Repaired Eq. `(3.3)`: substituting Eq. `(3.2.1)` and its true conjugate into the repaired
two-field Lagrangian yields `complexPhi4LagDensity`. -/
theorem complexPhi4LagDensity_complexPhiFromReal (d : ℕ) (m lamTilde val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) :
    complexPhi4LagDensity d m lamTilde (complexPhiFromReal val₁ val₂)
        (complexGradFromReal grad₁ grad₂) =
      twoFieldPhi4LagDensity d m lamTilde val₁ val₂ grad₁ grad₂ := by
  rw [complexPhi4LagDensity_def, twoFieldPhi4LagDensity_def]
  have hp4 : ‖complexPhiFromReal val₁ val₂‖ ^ 4 =
      (‖complexPhiFromReal val₁ val₂‖ ^ 2) ^ 2 := by
    ring
  simp only [complexGradFromReal_fst, complexGradFromReal_snd, hp4, complexPhiFromReal_norm_sq]
  have hsum : (∑ i : Fin d, ((1 / 2 : ℝ) * (grad₁.2 i ^ 2 + grad₂.2 i ^ 2))) =
      (1 / 2 : ℝ) * (‖grad₁.2‖ ^ 2 + ‖grad₂.2‖ ^ 2) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  rw [hsum, minkowskiInner_self, minkowskiInner_self]
  ring

theorem complexGrad_complexPhiFromReal {d : ℕ} {φ₁ φ₂ : MinkowskiSpace d → ℝ}
    {p : MinkowskiSpace d} (h₁ : DifferentiableAt ℝ φ₁ p) (h₂ : DifferentiableAt ℝ φ₂ p) :
    complexGrad (fun q ↦ complexPhiFromReal (φ₁ q) (φ₂ q)) p =
      complexGradFromReal (minkowskiGrad φ₁ p) (minkowskiGrad φ₂ p) := by
  have hlin : ∀ v : MinkowskiSpace d,
      partialDir (fun q ↦ complexPhiFromReal (φ₁ q) (φ₂ q)) v p =
        complexPhiFromReal (partialDir φ₁ v p) (partialDir φ₂ v p) := by
    intro v
    have h1c : HasFDerivAt (fun q ↦ (φ₁ q : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ φ₁ p)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p h₁.hasFDerivAt
    have h2c : HasFDerivAt (fun q ↦ Complex.I * (φ₂ q : ℂ))
        ((Complex.I • Complex.ofRealCLM).comp (fderiv ℝ φ₂ p)) p := by
      simpa [smul_eq_mul] using
        (Complex.ofRealCLM.hasFDerivAt.comp p h₂.hasFDerivAt).const_mul Complex.I
    have hsum : HasFDerivAt (fun q ↦ complexPhiFromReal (φ₁ q) (φ₂ q))
        (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((Complex.ofRealCLM.comp (fderiv ℝ φ₁ p)) +
            ((Complex.I • Complex.ofRealCLM).comp (fderiv ℝ φ₂ p)))) p := by
      simpa [complexPhiFromReal_def, smul_eq_mul] using
        (h1c.add h2c).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    rw [partialDir_def, hsum.fderiv]
    simp [complexPhiFromReal_def, partialDir_def, smul_eq_mul]
    ring
  ext i
  · rw [complexGrad_fst, complexGradFromReal_fst, minkowskiGrad_fst, minkowskiGrad_fst, dt_def,
      dt_def]
    exact hlin (timeDir d)
  · rw [complexGrad_snd, complexGradFromReal_snd, minkowskiGrad_snd, minkowskiGrad_snd,
      dspace_def, dspace_def]
    exact hlin (spaceDir i)

/-- Repaired Eq. `(3.3)` for differentiable real fields `φ₁, φ₂`. -/
theorem complexPhi4Lagrangian_complexPhiFromReal {d : ℕ} (m lamTilde : ℝ)
    {φ₁ φ₂ : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (h₁ : DifferentiableAt ℝ φ₁ p) (h₂ : DifferentiableAt ℝ φ₂ p) :
    complexPhi4Lagrangian d m lamTilde (fun q ↦ complexPhiFromReal (φ₁ q) (φ₂ q)) p =
      twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p := by
  rw [complexPhi4Lagrangian_def, complexGrad_complexPhiFromReal h₁ h₂,
    complexPhi4LagDensity_complexPhiFromReal, twoFieldPhi4Lagrangian_def]

/-- Repaired Eq. `(3.3)` for `ContDiff ℝ 1` fields `φ₁, φ₂`. -/
theorem complexPhi4Lagrangian_complexPhiFromReal_contDiff {d : ℕ} (m lamTilde : ℝ)
    {φ₁ φ₂ : MinkowskiSpace d → ℝ} (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂)
    (p : MinkowskiSpace d) :
    complexPhi4Lagrangian d m lamTilde (fun q ↦ complexPhiFromReal (φ₁ q) (φ₂ q)) p =
      twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p :=
  complexPhi4Lagrangian_complexPhiFromReal m lamTilde
    (h₁.differentiable one_ne_zero p) (h₂.differentiable one_ne_zero p)

/-! ### Section 2 (cont.): $S^1 \cong \mathrm{SO}(2)$ Isomorphism and Invariance -/

/-- Disproof of literal Eq. `(4.1)`–`(4.2.2)`: `0` is not in `{a : ℝ | 0 < a}`. -/
theorem zero_not_mem_posReals : (0 : ℝ) ∉ {a : ℝ | 0 < a} := by
  simp

/-- Disproof of literal Eq. `(4.1)`–`(4.2.2)`: `2π(-1)` is not in `{a : ℝ | 0 < a}`. -/
theorem negTwoPi_not_mem_posReals : (2 * Real.pi * (-1 : ℤ) : ℝ) ∉ {a : ℝ | 0 < a} := by
  simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one, mul_neg, mul_one, not_lt]
  nlinarith [Real.pi_pos]

/-- Disproof of literal Eq. `(4.1)`–`(4.2.2)`: `{2πn | n ∈ ℤ} ⊈ ℝ⁺`. -/
theorem twoPiInt_not_subset_posReals :
    ¬ ({x : ℝ | ∃ n : ℤ, x = 2 * Real.pi * n} ⊆ {a : ℝ | 0 < a}) := by
  intro hsub
  exact zero_not_mem_posReals (hsub ⟨0, by simp⟩)

/-- Group isomorphism `Multiplicative (AddCircle (2 * π)) ≃* Circle`. -/
noncomputable def addCircleMulEquivCircle :
    Multiplicative (AddCircle (2 * Real.pi)) ≃* Circle where
  toFun x := AddCircle.homeomorphCircle' (Multiplicative.toAdd x)
  invFun z := Multiplicative.ofAdd (AddCircle.homeomorphCircle'.symm z)
  left_inv x := AddCircle.homeomorphCircle'.symm_apply_apply (Multiplicative.toAdd x)
  right_inv z := AddCircle.homeomorphCircle'.apply_symm_apply z
  map_mul' x y := by
    change AddCircle.homeomorphCircle' (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      AddCircle.homeomorphCircle' (Multiplicative.toAdd x) *
        AddCircle.homeomorphCircle' (Multiplicative.toAdd y)
    induction hx : Multiplicative.toAdd x using QuotientAddGroup.induction_on with | H a =>
    induction hy : Multiplicative.toAdd y using QuotientAddGroup.induction_on with | H b =>
    rw [← QuotientAddGroup.mk_add, AddCircle.homeomorphCircle'_apply_mk,
      AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add]

@[simp]
theorem addCircleMulEquivCircle_apply (x : Multiplicative (AddCircle (2 * Real.pi))) :
    addCircleMulEquivCircle x = AddCircle.homeomorphCircle' (Multiplicative.toAdd x) := by
  rfl

/-- Rotation matrix `!![z.re, -z.im; z.im, z.re]` associated to `z : Circle`. -/
def circleToSO2Matrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

theorem circleToSO2Matrix_def (z : Circle) :
    circleToSO2Matrix z = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  rfl

theorem mem_specialOrthogonalGroup_circleToSO2Matrix (z : Circle) :
    circleToSO2Matrix z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [circleToSO2Matrix_def, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, rfl, ?_⟩
  have hns : Complex.normSq (z : ℂ) = 1 := z.normSq_coe
  rw [Complex.normSq_apply] at hns
  nlinarith

/-- Group isomorphism `Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
noncomputable def circleMulEquivSO2 :
    Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨circleToSO2Matrix z, mem_specialOrthogonalGroup_circleToSO2Matrix z⟩
  invFun M :=
    ⟨M.1 0 0 + M.1 1 0 * Complex.I, by
      have hm := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
      change M.1 0 0 + M.1 1 0 * Complex.I ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      have hre : (M.1 0 0 + M.1 1 0 * Complex.I : ℂ).re = M.1 0 0 := by simp
      have him : (M.1 0 0 + M.1 1 0 * Complex.I : ℂ).im = M.1 1 0 := by simp
      have hns : Complex.normSq (M.1 0 0 + M.1 1 0 * Complex.I) = 1 := by
        have h10 : M.1 0 1 = -M.1 1 0 := hm.2.1
        have hsum1 : M.1 0 0 ^ 2 + M.1 0 1 ^ 2 = 1 := hm.2.2
        rw [h10] at hsum1
        rw [Complex.normSq_apply, hre, him]
        linarith [show M.1 0 0 * M.1 0 0 + M.1 1 0 * M.1 1 0 =
          M.1 0 0 ^ 2 + (-M.1 1 0) ^ 2 by ring]
      have hsq : ‖(M.1 0 0 : ℂ) + M.1 1 0 * Complex.I‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, hns]
      nlinarith [norm_nonneg ((M.1 0 0 : ℂ) + M.1 1 0 * Complex.I)]⟩
  left_inv z := by
    ext
    simp [circleToSO2Matrix_def]
  right_inv M := by
    apply Subtype.ext
    have hm := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp M.2
    change !![(M.1 0 0 + M.1 1 0 * Complex.I : ℂ).re,
      -(M.1 0 0 + M.1 1 0 * Complex.I : ℂ).im;
      (M.1 0 0 + M.1 1 0 * Complex.I : ℂ).im,
      (M.1 0 0 + M.1 1 0 * Complex.I : ℂ).re] = M.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm.1, hm.2.1]
  map_mul' z w := by
    apply Subtype.ext
    change circleToSO2Matrix (z * w) = circleToSO2Matrix z * circleToSO2Matrix w
    rw [circleToSO2Matrix_def, circleToSO2Matrix_def, circleToSO2Matrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem circleMulEquivSO2_coe (z : Circle) :
    ((circleMulEquivSO2 z : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  rfl

/-- Homeomorphism `Circle ≃ₜ Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
noncomputable def circleHomeomorphSO2 :
    Circle ≃ₜ Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toEquiv := circleMulEquivSO2.toEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_re.comp hc
    · exact (Complex.continuous_im.comp hc).neg
    · exact Complex.continuous_im.comp hc
    · exact Complex.continuous_re.comp hc
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hc00 : Continuous (fun M : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ M.1 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have hc10 : Continuous (fun M : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ M.1 1 0) :=
      (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp hc00).add
      ((Complex.continuous_ofReal.comp hc10).mul continuous_const)

/-- Group isomorphism `Multiplicative (AddCircle (2 * π)) ≃* SO(2)` (repaired Eq. `(4.1)`). -/
noncomputable def addCircleMulEquivSO2 :
    Multiplicative (AddCircle (2 * Real.pi)) ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  addCircleMulEquivCircle.trans circleMulEquivSO2

/-- Homeomorphism `AddCircle (2 * π) ≃ₜ SO(2)` (repaired Eq. `(4.1)`). -/
noncomputable def addCircleHomeomorphSO2 :
    AddCircle (2 * Real.pi) ≃ₜ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  AddCircle.homeomorphCircle'.trans circleHomeomorphSO2

theorem circleMulEquivSO2_exp (θ : ℝ) :
    ((circleMulEquivSO2 (Circle.exp θ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  rw [circleMulEquivSO2_coe, Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Eq. `(4.2.3)`: `M ∈ SO(2)` iff `M` is a planar rotation matrix
`!![cos θ, -sin θ; sin θ, cos θ]`. -/
theorem mem_specialOrthogonalGroup_fin_two_iff_exists_cos_sin {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔
      ∃ θ : ℝ, M = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  constructor
  · intro hM
    let z : Circle := circleMulEquivSO2.symm ⟨M, hM⟩
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    have hz : Circle.exp (Complex.arg (z : ℂ)) = z := Circle.exp_arg z
    have hmat : ((circleMulEquivSO2 z : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = M := by
      simp [z]
    have hexp := circleMulEquivSO2_exp (Complex.arg (z : ℂ))
    rw [hz] at hexp
    exact (hexp.symm.trans hmat).symm
  · rintro ⟨θ, rfl⟩
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, rfl, ?_⟩
    simpa [pow_two] using Real.cos_sq_add_sin_sq θ

/-- Pointwise `U(1) = Circle` phase invariance of `complexPhi4LagDensity` (Eq. `(3.3)`). -/
theorem complexPhi4LagDensity_u1_invariant (d : ℕ) (m lamTilde : ℝ) (u : Circle)
    (val : ℂ) (grad : ℂ × (Fin d → ℂ)) :
    complexPhi4LagDensity d m lamTilde ((u : ℂ) * val)
        ((u : ℂ) * grad.1, fun i ↦ (u : ℂ) * grad.2 i) =
      complexPhi4LagDensity d m lamTilde val grad := by
  rw [complexPhi4LagDensity_def, complexPhi4LagDensity_def]
  simp [Circle.norm_coe]

/-- Field-level `U(1) = Circle` phase invariance of `complexPhi4Lagrangian`. -/
theorem complexPhi4Lagrangian_u1_invariant (d : ℕ) (m lamTilde : ℝ) (u : Circle)
    {φ : MinkowskiSpace d → ℂ} {p : MinkowskiSpace d} (hφ : DifferentiableAt ℝ φ p) :
    complexPhi4Lagrangian d m lamTilde (fun q ↦ (u : ℂ) * φ q) p =
      complexPhi4Lagrangian d m lamTilde φ p := by
  rw [complexPhi4Lagrangian_def, complexPhi4Lagrangian_def]
  have hgrad : complexGrad (fun q ↦ (u : ℂ) * φ q) p =
      ((u : ℂ) * (complexGrad φ p).1, fun i ↦ (u : ℂ) * (complexGrad φ p).2 i) := by
    ext i
    · exact partialDir_const_mul (u : ℂ) φ (timeDir d) p hφ
    · exact partialDir_const_mul (u : ℂ) φ (spaceDir i) p hφ
  rw [hgrad]
  exact complexPhi4LagDensity_u1_invariant d m lamTilde u (φ p) (complexGrad φ p)

theorem complexPhi4Lagrangian_u1_invariant_contDiff (d : ℕ) (m lamTilde : ℝ) (u : Circle)
    {φ : MinkowskiSpace d → ℂ} (hφ : ContDiff ℝ 1 φ) (p : MinkowskiSpace d) :
    complexPhi4Lagrangian d m lamTilde (fun q ↦ (u : ℂ) * φ q) p =
      complexPhi4Lagrangian d m lamTilde φ p :=
  complexPhi4Lagrangian_u1_invariant d m lamTilde u (hφ.differentiable one_ne_zero p)

/-- Equivariance intertwining `SO(2)` rotation on `ℝ²` and `U(1)` multiplication on `ℂ`. -/
theorem complexPhiFromReal_so2_act (u : Circle) (val₁ val₂ : ℝ) :
    complexPhiFromReal
        ((((circleMulEquivSO2 u : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![val₁, val₂]) 0)
        ((((circleMulEquivSO2 u : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![val₁, val₂]) 1) =
      (u : ℂ) * complexPhiFromReal val₁ val₂ := by
  rw [complexPhiFromReal_def, complexPhiFromReal_def, circleMulEquivSO2_coe]
  simp only [Matrix.mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
    Fin.sum_univ_two, Fin.isValue]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
    ring
  · simp [Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
    ring

/-- Pointwise `SO(2)` invariance of the repaired two-field Lagrangian density. -/
theorem twoFieldPhi4LagDensity_so2_invariant (d : ℕ) (m lamTilde : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (val₁ val₂ : ℝ)
    (grad₁ grad₂ : MinkowskiSpace d) :
    twoFieldPhi4LagDensity d m lamTilde
        ((R.1 *ᵥ ![val₁, val₂]) 0) ((R.1 *ᵥ ![val₁, val₂]) 1)
        (R.1 0 0 • grad₁ + R.1 0 1 • grad₂) (R.1 1 0 • grad₁ + R.1 1 1 • grad₂) =
      twoFieldPhi4LagDensity d m lamTilde val₁ val₂ grad₁ grad₂ := by
  let u : Circle := circleMulEquivSO2.symm R
  have hR : (circleMulEquivSO2 u : Matrix.specialOrthogonalGroup (Fin 2) ℝ) = R :=
    circleMulEquivSO2.apply_symm_apply R
  have hval : complexPhiFromReal ((R.1 *ᵥ ![val₁, val₂]) 0) ((R.1 *ᵥ ![val₁, val₂]) 1) =
      (u : ℂ) * complexPhiFromReal val₁ val₂ := by
    rw [← hR]
    exact complexPhiFromReal_so2_act u val₁ val₂
  have hR00 : R.1 0 0 = (u : ℂ).re := by rw [← hR]; rfl
  have hR01 : R.1 0 1 = -(u : ℂ).im := by rw [← hR]; rfl
  have hR10 : R.1 1 0 = (u : ℂ).im := by rw [← hR]; rfl
  have hR11 : R.1 1 1 = (u : ℂ).re := by rw [← hR]; rfl
  have hgrad : complexGradFromReal
      (R.1 0 0 • grad₁ + R.1 0 1 • grad₂) (R.1 1 0 • grad₁ + R.1 1 1 • grad₂) =
      ((u : ℂ) * (complexGradFromReal grad₁ grad₂).1,
        fun i ↦ (u : ℂ) * (complexGradFromReal grad₁ grad₂).2 i) := by
    ext i
    · simp only [complexGradFromReal_fst, Prod.fst_add, hR00, hR01, hR10, hR11,
        complexPhiFromReal_def]
      apply Complex.ext <;> simp <;> ring
    · simp only [complexGradFromReal_snd, Prod.snd_add, PiLp.add_apply, hR00, hR01, hR10, hR11,
        complexPhiFromReal_def]
      apply Complex.ext <;> simp <;> ring
  rw [← complexPhi4LagDensity_complexPhiFromReal, ← complexPhi4LagDensity_complexPhiFromReal,
    hval, hgrad, complexPhi4LagDensity_u1_invariant]

/-- Field-level `SO(2)` invariance of `twoFieldPhi4Lagrangian` at differentiable points. -/
theorem twoFieldPhi4Lagrangian_so2_invariant (d : ℕ) (m lamTilde : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) {φ₁ φ₂ : MinkowskiSpace d → ℝ}
    {p : MinkowskiSpace d} (h₁ : DifferentiableAt ℝ φ₁ p) (h₂ : DifferentiableAt ℝ φ₂ p) :
    twoFieldPhi4Lagrangian d m lamTilde
        (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 0) (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 1) p =
      twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p := by
  have hrot₁ : (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 0) =
      fun q ↦ R.1 0 0 * φ₁ q + R.1 0 1 * φ₂ q := by
    ext q
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrot₂ : (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 1) =
      fun q ↦ R.1 1 0 * φ₁ q + R.1 1 1 * φ₂ q := by
    ext q
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlin : ∀ (a b : ℝ),
      minkowskiGrad (fun q ↦ a * φ₁ q + b * φ₂ q) p =
        a • minkowskiGrad φ₁ p + b • minkowskiGrad φ₂ p := by
    intro a b
    have ha : DifferentiableAt ℝ (fun q ↦ a * φ₁ q) p := h₁.const_mul a
    have hb : DifferentiableAt ℝ (fun q ↦ b * φ₂ q) p := h₂.const_mul b
    ext i
    · simp [partialDir_add ha hb, partialDir_const_mul _ _ _ p h₁,
        partialDir_const_mul _ _ _ p h₂]
    · simp [partialDir_add ha hb, partialDir_const_mul _ _ _ p h₁,
        partialDir_const_mul _ _ _ p h₂]
  rw [twoFieldPhi4Lagrangian_def, twoFieldPhi4Lagrangian_def]
  have hg₁ : minkowskiGrad (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 0) p =
      R.1 0 0 • minkowskiGrad φ₁ p + R.1 0 1 • minkowskiGrad φ₂ p := by
    rw [hrot₁]; exact hlin (R.1 0 0) (R.1 0 1)
  have hg₂ : minkowskiGrad (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 1) p =
      R.1 1 0 • minkowskiGrad φ₁ p + R.1 1 1 • minkowskiGrad φ₂ p := by
    rw [hrot₂]; exact hlin (R.1 1 0) (R.1 1 1)
  rw [hg₁, hg₂]
  exact twoFieldPhi4LagDensity_so2_invariant d m lamTilde R (φ₁ p) (φ₂ p)
    (minkowskiGrad φ₁ p) (minkowskiGrad φ₂ p)

/-- Field-level `SO(2)` invariance of `twoFieldPhi4Lagrangian` for `ContDiff ℝ 1` fields. -/
theorem twoFieldPhi4Lagrangian_so2_invariant_contDiff (d : ℕ) (m lamTilde : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) {φ₁ φ₂ : MinkowskiSpace d → ℝ}
    (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂) (p : MinkowskiSpace d) :
    twoFieldPhi4Lagrangian d m lamTilde
        (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 0) (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 1) p =
      twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p :=
  twoFieldPhi4Lagrangian_so2_invariant d m lamTilde R
    (h₁.differentiable one_ne_zero p) (h₂.differentiable one_ne_zero p)

/-- Explicit angle-`θ` `SO(2)` rotation invariance of `twoFieldPhi4Lagrangian` for `ContDiff ℝ 1`
fields (Eqs. `(3.3)`, `(4.2.3)`). -/
theorem twoFieldPhi4Lagrangian_rot_invariant_contDiff (d : ℕ) (m lamTilde θ : ℝ)
    {φ₁ φ₂ : MinkowskiSpace d → ℝ} (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂)
    (p : MinkowskiSpace d) :
    twoFieldPhi4Lagrangian d m lamTilde
        (fun q ↦ Real.cos θ * φ₁ q - Real.sin θ * φ₂ q)
        (fun q ↦ Real.sin θ * φ₁ q + Real.cos θ * φ₂ q) p =
      twoFieldPhi4Lagrangian d m lamTilde φ₁ φ₂ p := by
  let R : Matrix.specialOrthogonalGroup (Fin 2) ℝ := circleMulEquivSO2 (Circle.exp θ)
  have hR : R.1 = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :=
    circleMulEquivSO2_exp θ
  have hinv := twoFieldPhi4Lagrangian_so2_invariant_contDiff d m lamTilde R h₁ h₂ p
  have hf₁ : (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 0) =
      fun q ↦ Real.cos θ * φ₁ q - Real.sin θ * φ₂ q := by
    ext q
    simp [hR, sub_eq_add_neg]
    ring
  have hf₂ : (fun q ↦ (R.1 *ᵥ ![φ₁ q, φ₂ q]) 1) =
      fun q ↦ Real.sin θ * φ₁ q + Real.cos θ * φ₂ q := by
    ext q
    simp [hR]
    ring
  rw [hf₁, hf₂] at hinv
  exact hinv

/-! ### Section 3: Euler-Lagrange Derivation of the $\Phi^4$ PDE (Eqs. `(6.1)`–`(6.5)`) -/

/-- Kronecker delta `δ_μ^ν` (Eq. `(6.2.3)`). -/
def kroneckerDelta {α : Type*} [DecidableEq α] (μ ν : α) : ℝ :=
  if μ = ν then 1 else 0

theorem kroneckerDelta_def {α : Type*} [DecidableEq α] (μ ν : α) :
    kroneckerDelta μ ν = if μ = ν then 1 else 0 := by
  rfl

@[simp]
theorem kroneckerDelta_self {α : Type*} [DecidableEq α] (μ : α) :
    kroneckerDelta μ μ = 1 := by
  simp [kroneckerDelta_def]

@[simp]
theorem kroneckerDelta_ne {α : Type*} [DecidableEq α] {μ ν : α} (h : μ ≠ ν) :
    kroneckerDelta μ ν = 0 := by
  simp [kroneckerDelta_def, h]

theorem kroneckerDelta_comm {α : Type*} [DecidableEq α] (μ ν : α) :
    kroneckerDelta μ ν = kroneckerDelta ν μ := by
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem sum_kroneckerDelta_mul {α : Type*} [DecidableEq α] [Fintype α]
    (μ : α) (f : α → ℝ) :
    ∑ ν : α, kroneckerDelta μ ν * f ν = f μ := by
  simp [kroneckerDelta_def]

@[simp]
theorem sum_mul_kroneckerDelta {α : Type*} [DecidableEq α] [Fintype α]
    (μ : α) (f : α → ℝ) :
    ∑ ν : α, f ν * kroneckerDelta μ ν = f μ := by
  simp [kroneckerDelta_def]

theorem spaceCoordCLM_spaceDir_eq_kroneckerDelta {d : ℕ} (i j : Fin d) :
    spaceCoordCLM i (spaceDir j) = kroneckerDelta i j := by
  rw [spaceCoordCLM_spaceDir, kroneckerDelta_def]

theorem minkowskiInner_timeDir_self (d : ℕ) :
    minkowskiInner (timeDir d) (timeDir d) = 1 := by
  rw [minkowskiInner_self, ← timeCoordCLM_apply, timeCoordCLM_timeDir, EuclideanSpace.norm_sq_eq]
  simp_rw [show ∀ j : Fin d, (timeDir d).2.ofLp j = spaceCoordCLM j (timeDir d) from
      fun j ↦ (spaceCoordCLM_apply j _).symm,
    spaceCoordCLM_timeDir]
  simp

theorem minkowskiInner_timeDir_spaceDir {d : ℕ} (i : Fin d) :
    minkowskiInner (timeDir d) (spaceDir i) = 0 := by
  rw [minkowskiInner_apply, ← timeCoordCLM_apply, timeCoordCLM_timeDir,
    ← timeCoordCLM_apply, timeCoordCLM_spaceDir, PiLp.inner_apply]
  simp_rw [show ∀ j : Fin d, (timeDir d).2.ofLp j = spaceCoordCLM j (timeDir d) from
      fun j ↦ (spaceCoordCLM_apply j _).symm,
    spaceCoordCLM_timeDir]
  simp

theorem minkowskiInner_spaceDir_timeDir {d : ℕ} (i : Fin d) :
    minkowskiInner (spaceDir i) (timeDir d) = 0 := by
  rw [minkowskiInner_comm, minkowskiInner_timeDir_spaceDir]

theorem minkowskiInner_spaceDir_spaceDir {d : ℕ} (i j : Fin d) :
    minkowskiInner (spaceDir i) (spaceDir j) = -kroneckerDelta i j := by
  rw [minkowskiInner_apply, ← timeCoordCLM_apply, timeCoordCLM_spaceDir, PiLp.inner_apply]
  simp_rw [show ∀ k : Fin d, (spaceDir i).2.ofLp k = spaceCoordCLM k (spaceDir i) from
      fun k ↦ (spaceCoordCLM_apply k _).symm,
    show ∀ k : Fin d, (spaceDir j).2.ofLp k = spaceCoordCLM k (spaceDir j) from
      fun k ↦ (spaceCoordCLM_apply k _).symm,
    spaceCoordCLM_spaceDir]
  simp [kroneckerDelta_def, eq_comm]

theorem minkowskiInner_grad_timeDir {d : ℕ} (grad : MinkowskiSpace d) :
    minkowskiInner grad (timeDir d) = grad.1 := by
  have ht1 : (timeDir d).1 = 1 :=
    (timeCoordCLM_apply (timeDir d)).symm.trans (timeCoordCLM_timeDir d)
  have ht2 : ∀ j : Fin d, (timeDir d).2 j = 0 :=
    fun j ↦ (spaceCoordCLM_apply j _).symm.trans (spaceCoordCLM_timeDir j)
  rw [minkowskiInner_apply, ht1, PiLp.inner_apply]
  simp_rw [show ∀ j : Fin d, (timeDir d).2.ofLp j = 0 from ht2]
  simp

theorem minkowskiInner_grad_spaceDir {d : ℕ} (grad : MinkowskiSpace d) (i : Fin d) :
    minkowskiInner grad (spaceDir i) = -grad.2 i := by
  have hs1 : (spaceDir i).1 = 0 :=
    (timeCoordCLM_apply (spaceDir i)).symm.trans (timeCoordCLM_spaceDir i)
  rw [minkowskiInner_apply, hs1, PiLp.inner_apply]
  have hsum : ∑ j : Fin d, inner ℝ (grad.2.ofLp j) ((spaceDir i).2.ofLp j) =
      ∑ j : Fin d, grad.2 j * kroneckerDelta i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hin : inner ℝ (grad.2.ofLp j) ((spaceDir i).2.ofLp j) = grad.2 j * (spaceDir i).2 j := by
      simp [mul_comm]
    have hs2 : (spaceDir i).2 j = kroneckerDelta i j := by
      rw [← spaceCoordCLM_apply, spaceCoordCLM_spaceDir, kroneckerDelta_def]
      simp [eq_comm]
    rw [hin, hs2]
  rw [mul_zero, zero_sub, hsum, sum_mul_kroneckerDelta]

private theorem minkowskiInner_add_smul {d : ℕ} (grad dir : MinkowskiSpace d) (s : ℝ) :
    minkowskiInner (grad + s • dir) (grad + s • dir) =
      minkowskiInner grad grad + 2 * s * minkowskiInner grad dir +
        s ^ 2 * minkowskiInner dir dir := by
  simp only [minkowskiInner_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial]
  rw [real_inner_comm dir.2 grad.2]
  simp only [smul_eq_mul]
  ring

theorem hasDerivAt_realPhi4LagDensity_grad (d : ℕ) (m lamTilde val : ℝ)
    (grad dir : MinkowskiSpace d) :
    HasDerivAt (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • dir))
      (minkowskiInner grad dir) 0 := by
  have hfn : (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • dir)) =
      fun s ↦ (1 / 2 : ℝ) * (minkowskiInner grad grad + 2 * s * minkowskiInner grad dir +
        s ^ 2 * minkowskiInner dir dir - m ^ 2 * val ^ 2) - (lamTilde / 24 : ℝ) * val ^ 4 := by
    ext s
    rw [realPhi4LagDensity_def, minkowskiInner_add_smul]
  rw [hfn]
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id 0
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * minkowskiInner grad dir)
      (2 * 1 * minkowskiInner grad dir) 0 := by
    simpa [mul_assoc] using (hid.const_mul 2).mul_const (minkowskiInner grad dir)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * minkowskiInner dir dir)
      ((2 * (0 : ℝ) ^ 1) * minkowskiInner dir dir) 0 := by
    convert (hid.pow 2).mul_const (minkowskiInner dir dir) using 1
    simp
  have hinner : HasDerivAt
      (fun s : ℝ ↦ minkowskiInner grad grad + 2 * s * minkowskiInner grad dir +
        s ^ 2 * minkowskiInner dir dir - m ^ 2 * val ^ 2)
      (0 + 2 * 1 * minkowskiInner grad dir + 2 * (0 : ℝ) ^ 1 * minkowskiInner dir dir - 0) 0 :=
    (((hasDerivAt_const 0 (minkowskiInner grad grad)).add hlin).add hsq).sub
      (hasDerivAt_const 0 (m ^ 2 * val ^ 2))
  have hfull := (hinner.const_mul (1 / 2 : ℝ)).sub
    (hasDerivAt_const 0 ((lamTilde / 24 : ℝ) * val ^ 4))
  convert hfull using 1
  ring

/-- Eq. `(6.2.1)` (time component): `∂L / ∂(∂_t φ) = ∂_t φ`. -/
theorem hasDerivAt_realPhi4LagDensity_timeGrad (d : ℕ) (m lamTilde val : ℝ)
    (grad : MinkowskiSpace d) :
    HasDerivAt (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • timeDir d))
      grad.1 0 := by
  have h := hasDerivAt_realPhi4LagDensity_grad d m lamTilde val grad (timeDir d)
  rwa [minkowskiInner_grad_timeDir] at h

theorem deriv_realPhi4LagDensity_timeGrad (d : ℕ) (m lamTilde val : ℝ)
    (grad : MinkowskiSpace d) :
    deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • timeDir d)) 0 = grad.1 :=
  (hasDerivAt_realPhi4LagDensity_timeGrad d m lamTilde val grad).deriv

/-- Eq. `(6.2.1)` (spatial component via `kroneckerDelta` contraction):
`∂L / ∂(∂_{x_i} φ) = -∂_{x_i} φ`. -/
theorem hasDerivAt_realPhi4LagDensity_spaceGrad {d : ℕ} (m lamTilde val : ℝ)
    (grad : MinkowskiSpace d) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • spaceDir i))
      (-grad.2 i) 0 := by
  have h := hasDerivAt_realPhi4LagDensity_grad d m lamTilde val grad (spaceDir i)
  rwa [minkowskiInner_grad_spaceDir] at h

theorem deriv_realPhi4LagDensity_spaceGrad {d : ℕ} (m lamTilde val : ℝ)
    (grad : MinkowskiSpace d) (i : Fin d) :
    deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde val (grad + s • spaceDir i)) 0 =
      -grad.2 i :=
  (hasDerivAt_realPhi4LagDensity_spaceGrad m lamTilde val grad i).deriv

/-- Eq. `(6.2.2)`: `∂L / ∂φ = -m^2 * φ - (lamTilde / 6) * φ^3`. -/
theorem hasDerivAt_realPhi4LagDensity_val (d : ℕ) (m lamTilde val : ℝ)
    (grad : MinkowskiSpace d) :
    HasDerivAt (fun v : ℝ ↦ realPhi4LagDensity d m lamTilde v grad)
      (-m ^ 2 * val - (lamTilde / 6 : ℝ) * val ^ 3) val := by
  have hfn : (fun v : ℝ ↦ realPhi4LagDensity d m lamTilde v grad) =
      fun v ↦ (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * v ^ 2) -
        (lamTilde / 24 : ℝ) * v ^ 4 := by
    ext v
    rfl
  rw [hfn]
  have hid : HasDerivAt (fun v : ℝ ↦ v) 1 val := hasDerivAt_id val
  have hsq : HasDerivAt (fun v : ℝ ↦ m ^ 2 * v ^ 2) (m ^ 2 * ((2 : ℝ) * val ^ 1)) val := by
    simpa using (hid.pow 2).const_mul (m ^ 2)
  have hquart : HasDerivAt (fun v : ℝ ↦ (lamTilde / 24 : ℝ) * v ^ 4)
      ((lamTilde / 24 : ℝ) * ((4 : ℝ) * val ^ 3)) val := by
    simpa using (hid.pow 4).const_mul (lamTilde / 24 : ℝ)
  have hkin : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (minkowskiInner grad grad - m ^ 2 * v ^ 2))
      ((1 / 2 : ℝ) * (0 - m ^ 2 * ((2 : ℝ) * val ^ 1))) val :=
    ((hasDerivAt_const val (minkowskiInner grad grad)).sub hsq).const_mul (1 / 2 : ℝ)
  convert hkin.sub hquart using 1
  ring

theorem deriv_realPhi4LagDensity_val (d : ℕ) (m lamTilde val : ℝ) (grad : MinkowskiSpace d) :
    deriv (fun v : ℝ ↦ realPhi4LagDensity d m lamTilde v grad) val =
      -m ^ 2 * val - (lamTilde / 6 : ℝ) * val ^ 3 :=
  (hasDerivAt_realPhi4LagDensity_val d m lamTilde val grad).deriv

/-- Algebraic step from Eq. `(6.1)` + Eqs. `(6.2.1)`–`(6.2.2)` to Eq. `(6.3)`. -/
theorem eulerLagrange_realPhi4_step (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    dt (fun q ↦ dt φ q) p + ∑ i : Fin d, dspace (fun q ↦ -dspace φ i q) i p -
        (-m ^ 2 * φ p - (lamTilde / 6 : ℝ) * φ p ^ 3) =
      dalembert d φ p + m ^ 2 * φ p + (lamTilde / 6 : ℝ) * φ p ^ 3 := by
  have hneg : ∀ i : Fin d, dspace (fun q ↦ -dspace φ i q) i p = -dspace (dspace φ i) i p := by
    intro i
    simp [dspace_def, partialDir_neg]
  simp_rw [hneg, Finset.sum_neg_distrib, dalembert_def]
  ring

/-- Eqs. `(6.1)` → `(6.3)`: evaluating the Euler-Lagrange operator of `realPhi4LagDensity`
yields `dalembert d φ p + m^2 * φ p + (lamTilde / 6) * φ p ^ 3`. -/
theorem eulerLagrange_realPhi4_eq (d : ℕ) (m lamTilde : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    divSpacetime d
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
          (minkowskiGrad φ q + s • timeDir d)) 0)
        (fun i q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
          (minkowskiGrad φ q + s • spaceDir i)) 0) p -
        deriv (fun v : ℝ ↦ realPhi4LagDensity d m lamTilde v (minkowskiGrad φ p)) (φ p) =
      dalembert d φ p + m ^ 2 * φ p + (lamTilde / 6 : ℝ) * φ p ^ 3 := by
  have ht : (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
      (minkowskiGrad φ q + s • timeDir d)) 0) = fun q ↦ dt φ q := by
    ext q
    rw [deriv_realPhi4LagDensity_timeGrad, minkowskiGrad_fst]
  have hx : ∀ i : Fin d, (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
      (minkowskiGrad φ q + s • spaceDir i)) 0) = fun q ↦ -dspace φ i q := by
    intro i
    ext q
    rw [deriv_realPhi4LagDensity_spaceGrad, minkowskiGrad_snd]
  rw [divSpacetime_def, ht]
  simp_rw [hx, deriv_realPhi4LagDensity_val]
  exact eulerLagrange_realPhi4_step d m lamTilde φ p

/-- Eq. `(6.4)`: substituting `lamTilde = 6 * c` gives `phi4Residual d m c φ p`. -/
theorem eulerLagrange_realPhi4_eq_phi4Residual (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    divSpacetime d
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m (6 * c) (φ q)
          (minkowskiGrad φ q + s • timeDir d)) 0)
        (fun i q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m (6 * c) (φ q)
          (minkowskiGrad φ q + s • spaceDir i)) 0) p -
        deriv (fun v : ℝ ↦ realPhi4LagDensity d m (6 * c) v (minkowskiGrad φ p)) (φ p) =
      phi4Residual d m c φ p := by
  rw [eulerLagrange_realPhi4_eq, phi4Residual_def]
  ring

theorem eulerLagrange_realPhi4_iff_isPhi4Sol (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) :
    divSpacetime d
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m (6 * c) (φ q)
          (minkowskiGrad φ q + s • timeDir d)) 0)
        (fun i q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m (6 * c) (φ q)
          (minkowskiGrad φ q + s • spaceDir i)) 0) p -
        deriv (fun v : ℝ ↦ realPhi4LagDensity d m (6 * c) v (minkowskiGrad φ p)) (φ p) = 0 ↔
      IsPhi4Sol d m c φ p := by
  rw [eulerLagrange_realPhi4_eq_phi4Residual, isPhi4Sol_iff]

/-- Regularity check: for `ContDiffAt ℝ 2 φ p`, the canonical momenta appearing in Eq. `(6.1)`
are genuinely differentiable at `p`. -/
theorem eulerLagrange_realPhi4_momentum_differentiableAt {d : ℕ} (m lamTilde : ℝ)
    {φ : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d} (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
          (minkowskiGrad φ q + s • timeDir d)) 0) p ∧
      ∀ i : Fin d, DifferentiableAt ℝ
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
          (minkowskiGrad φ q + s • spaceDir i)) 0) p := by
  have ht : (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
      (minkowskiGrad φ q + s • timeDir d)) 0) = dt φ := by
    ext q
    rw [deriv_realPhi4LagDensity_timeGrad, minkowskiGrad_fst]
  have hx : ∀ i : Fin d, (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity d m lamTilde (φ q)
      (minkowskiGrad φ q + s • spaceDir i)) 0) = fun q ↦ -dspace φ i q := by
    intro i
    ext q
    rw [deriv_realPhi4LagDensity_spaceGrad, minkowskiGrad_snd]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [ht]
    exact differentiableAt_dt hφ
  · rw [hx i]
    exact (differentiableAt_dspace hφ).neg

/-- Eq. `(6.5)`: specializing the Euler-Lagrange operator of `realPhi4LagDensity` to `(1+1)`
dimensions via `minkowski1Equiv` yields `phi4Residual1DR m c φ p`. -/
theorem eulerLagrange_realPhi4_1DR (m c : ℝ) {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) :
    divSpacetime 1
        (fun q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity 1 m (6 * c) (φ (minkowski1Equiv.symm q))
          (minkowskiGrad (fun r ↦ φ (minkowski1Equiv.symm r)) q + s • timeDir 1)) 0)
        (fun i q ↦ deriv (fun s : ℝ ↦ realPhi4LagDensity 1 m (6 * c) (φ (minkowski1Equiv.symm q))
          (minkowskiGrad (fun r ↦ φ (minkowski1Equiv.symm r)) q + s • spaceDir i)) 0)
        (minkowski1Equiv p) -
        deriv (fun v : ℝ ↦ realPhi4LagDensity 1 m (6 * c) v
          (minkowskiGrad (fun r ↦ φ (minkowski1Equiv.symm r)) (minkowski1Equiv p)))
          (φ (minkowski1Equiv.symm (minkowski1Equiv p))) =
      phi4Residual1DR m c φ p := by
  rw [eulerLagrange_realPhi4_eq_phi4Residual, phi4Residual_one_comp_minkowski1Equiv hφ]

end Papers.arxiv_2305_09338

end
