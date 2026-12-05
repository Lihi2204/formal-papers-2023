module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.PreFilterErrorAnalysis
public import «Papers».arxiv_2302_06265.RiccatiBounds
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Order.LiminfLimsup

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.PersistenceOfExcitation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Loop EKF Stability, Inverse Matrix Bounds, and Local ISS (Theorem 1 Parts (a)–(b))

Lean 4 formalization of the bilinear observer error dynamics, symmetric positive-definite inverse
spectral bounds, regularized measurement covariance inverse bounds, and closed-loop DRE boundedness
and local Input-to-State Stability (Theorem 1 Parts (a)–(b), `\label{Theorem:DREBounds}`) in
Nicola Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation*
(`arXiv:2302.06265`), proved unconditionally under standard Lean axioms:

1. **Bilinear error remainder & symmetric PD inverse bounds**: exact quadratic error identity for
   `observerDrift`, quadratic remainder estimate `(1/16) * ‖x̃‖₂⁴`, and inverse spectral bounds for
   symmetric `IsMatBound` matrices and the regularized covariance `tunedMeasCov`.
2. **Closed-loop UCO bootstrap & local Input-to-State Stability (Theorem 1 Parts (a)–(b))**:
   non-circular first-exit Lyapunov analysis proving simultaneous time-uniform DRE bounds
   $\underline{s} I \preceq S(t) \preceq \overline{s} I$, trajectory boundedness, and the local
   ISS bound $\limsup_{t \to \infty} \|\hat{q}(t) - q(t)\| \le \beta(\|(\nu, w)\|_\infty)$
   without any circular assumption on $\hat{q}(t) \ne 0$.

## Main declarations

- **Bilinear error & inverse matrix bounds**:
  `Papers.«arxiv-2302.06265».observerNonlinearRem`,
  `Papers.«arxiv-2302.06265».observerDrift_sub_eq`,
  `Papers.«arxiv-2302.06265».observerNonlinearRem_dot_self_le`,
  `Papers.«arxiv-2302.06265».posDef_of_isMatBound`,
  `Papers.«arxiv-2302.06265».isUnit_det_of_isMatBound`,
  `Papers.«arxiv-2302.06265».isMatBound_inv_of_isMatBound`,
  `Papers.«arxiv-2302.06265».dot_self_mulVec_ge_sq_of_isMatBound`,
  `Papers.«arxiv-2302.06265».isMatBound_inv_tunedMeasCov`.
- **Theorem 1 Parts (a)–(b) closed-loop stability & ISS**:
  `Papers.«arxiv-2302.06265».ekf_iss_of_target`,
  `Papers.«arxiv-2302.06265».theorem1_ekf_stability`.

## Source correspondence

- Section 2 (`\label{Theorem:DREBounds}`, lines 385–393): `theorem1_ekf_stability`.
- Section 4.2 (`\label{eq:Rnu}`, lines 867–874): `isMatBound_inv_tunedMeasCov`.
- Appendix A.1(a)–(b) (`\label{sec:ProofOfTheorem1}`, lines 1236–1246):
  `ekf_iss_of_target`, `theorem1_ekf_stability`.

## Formalization Notes

- None in the mathematical statements formalized in this module; see
  `Papers/arxiv-2302.06265/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix InnerProductSpace Topology

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma dot_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne (dot_self_nonneg u) fun h0 => hu (funext fun i => ?_)
  have hsq : u i ^ 2 ≤ u ⬝ᵥ u := by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans_eq h0.symm) (sq_nonneg _))

private lemma symm_dotProduct_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

private lemma two_mul_dot_le_add_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := dot_self_nonneg (u - v)
  have hid : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : ι, (u i - v i) * (u i - v i) =
        ∑ i : ι, (u i * u i + v i * v i - 2 * (u i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

private lemma two_mul_dot_le_weighted {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) := by
  have hnn : 0 ≤ (c • u - v) ⬝ᵥ (c • u - v) := dot_self_nonneg (c • u - v)
  have hid : (c • u - v) ⬝ᵥ (c • u - v) =
      c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
    calc (c • u - v) ⬝ᵥ (c • u - v)
        = ∑ i : ι, (c * u i - v i) * (c * u i - v i) := rfl
      _ = ∑ i : ι, c * (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by field_simp [hc.ne']; ring
      _ = c * ∑ i : ι, (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          (Finset.mul_sum _ _ _).symm
      _ = c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
          simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hid] at hnn
  have hpos := nonneg_of_mul_nonneg_right hnn hc
  linarith

private lemma dot_sq_le_dot_mul_dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hu : u ⬝ᵥ u = 0
  · have hu0 : u = 0 := funext fun i => by
      have hle : u i ^ 2 ≤ u ⬝ᵥ u := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hu) (sq_nonneg _))
    simp [hu0]
  · have hupos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm hu)
    let t : ℝ := (u ⬝ᵥ v) / (u ⬝ᵥ u)
    have hnn : 0 ≤ (v - t • u) ⬝ᵥ (v - t • u) := dot_self_nonneg (v - t • u)
    have hid : (v - t • u) ⬝ᵥ (v - t • u) =
        v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : ι, (v i - t * u i) * (v i - t * u i)
          = ∑ i : ι, (v i * v i - 2 * t * (u i * v i) + t ^ 2 * (u i * u i)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : ι, v i * v i) - 2 * t * (∑ i : ι, u i * v i) +
              t ^ 2 * (∑ i : ι, u i * u i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hid] at hnn
    have hmul : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) :=
      mul_nonneg hupos.le hnn
    have hsimp : (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) =
        (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
      dsimp [t]; field_simp [hupos.ne']; ring
    linarith

private lemma continuousOn_vecEntry {ι : Type*} {f : ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι) : ContinuousOn (fun t => f t i) s :=
  (continuous_apply i).comp_continuousOn hf

private lemma continuousOn_matEntry {ι₁ ι₂ : Type*} {f : ℝ → ι₁ → ι₂ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι₁) (j : ι₂) : ContinuousOn (fun t => f t i j) s :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-! ### Bilinear error dynamics and quadratic remainder bound -/

/-- Exact bilinear remainder $\mathtt{col}(0, M(\tilde{q})\,\tilde{b}_g)$ in the error difference
$f(\hat{x}, t) - f(x, t) = A(\hat{x}, t)\tilde{x} + \Phi(\tilde{x})$. -/
def observerNonlinearRem (xTilde : Fin 3 ⊕ Fin 4 → ℝ) : Fin 3 ⊕ Fin 4 → ℝ :=
  Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (xTilde ∘ Sum.inr) *ᵥ (xTilde ∘ Sum.inl))

theorem observerNonlinearRem_def (xTilde : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNonlinearRem xTilde =
      Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (xTilde ∘ Sum.inr) *ᵥ (xTilde ∘ Sum.inl)) := by
  unfold observerNonlinearRem; rfl

@[simp]
theorem observerNonlinearRem_inl (xTilde : Fin 3 ⊕ Fin 4 → ℝ) (i : Fin 3) :
    observerNonlinearRem xTilde (Sum.inl i) = 0 := by
  unfold observerNonlinearRem; rfl

@[simp]
theorem observerNonlinearRem_inr (xTilde : Fin 3 ⊕ Fin 4 → ℝ) (i : Fin 4) :
    observerNonlinearRem xTilde (Sum.inr i) =
      (quatKinMat (xTilde ∘ Sum.inr) *ᵥ (xTilde ∘ Sum.inl)) i := by
  unfold observerNonlinearRem; rfl

/-- Exact bilinear error identity:
`observerDrift yg xHat - observerDrift yg x = observerJacobian yg xHat *ᵥ (xHat - x) +
observerNonlinearRem (xHat - x)`. -/
theorem observerDrift_sub_eq (yg : Fin 3 → ℝ) (xHat x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerDrift yg xHat - observerDrift yg x =
      observerJacobian yg xHat *ᵥ (xHat - x) + observerNonlinearRem (xHat - x) := by
  ext idx
  rcases idx with i | i
  · simp [observerDrift_def, observerJacobian_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  · fin_cases i <;>
      simp [observerDrift_def, observerJacobian_def, observerNonlinearRem_def,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four,
        quatKinMat_apply, omegaQuatMat_apply] <;>
      ring

/-- Quadratic bound on the bilinear error remainder:
$\|\Phi(\tilde{x})\|_2^2 = \frac{1}{4}\|\tilde{q}\|_2^2 \|\tilde{b}_g\|_2^2 \le
\frac{1}{16} \|\tilde{x}\|_2^4$. -/
theorem observerNonlinearRem_dot_self_le (xTilde : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNonlinearRem xTilde ⬝ᵥ observerNonlinearRem xTilde ≤
      (1 / 16 : ℝ) * (xTilde ⬝ᵥ xTilde) ^ 2 := by
  let qb := xTilde ∘ Sum.inl
  let qq := xTilde ∘ Sum.inr
  have h1 : observerNonlinearRem xTilde ⬝ᵥ observerNonlinearRem xTilde =
      (quatKinMat qq *ᵥ qb) ⬝ᵥ (quatKinMat qq *ᵥ qb) := by
    simp [observerNonlinearRem_def, dotProduct, Fintype.sum_sum_type, qb, qq]
  have h2 : (quatKinMat qq *ᵥ qb) ⬝ᵥ (quatKinMat qq *ᵥ qb) =
      ((qq ⬝ᵥ qq) / 4) * (qb ⬝ᵥ qb) :=
    quatKinMat_mulVec_dot_self qq qb
  have hsplit : xTilde ⬝ᵥ xTilde = qb ⬝ᵥ qb + qq ⬝ᵥ qq := by
    simp [dotProduct, Fintype.sum_sum_type, qb, qq]
  rw [h1, h2, hsplit]
  nlinarith [sq_nonneg (qb ⬝ᵥ qb - qq ⬝ᵥ qq)]

/-! ### Symmetric positive-definite inverse bounds -/

/-- Any symmetric matrix satisfying `IsMatBound M cMin cMax` with `0 < cMin` is positive definite.
-/
theorem posDef_of_isMatBound {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {cMin cMax : ℝ}
    (hcMin : 0 < cMin) (hM : IsMatBound M cMin cMax) : M.PosDef := by
  rw [isMatBound_iff] at hM
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM.1, fun v hv => ?_⟩
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hcMin (dot_self_pos_of_ne_zero hv)) (hM.2 v).1

/-- Any symmetric matrix satisfying `IsMatBound M cMin cMax` with `0 < cMin` has unit determinant.
-/
theorem isUnit_det_of_isMatBound {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {cMin cMax : ℝ} (hcMin : 0 < cMin) (hM : IsMatBound M cMin cMax) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp (posDef_of_isMatBound hcMin hM).isUnit

/-- Inversion preserves symmetry and inverts spectral bounds:
if $c_{\min} I \preceq M \preceq c_{\max} I$ with $0 < c_{\min} \le c_{\max}$, then
$c_{\max}^{-1} I \preceq M^{-1} \preceq c_{\min}^{-1} I$. -/
theorem isMatBound_inv_of_isMatBound {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {cMin cMax : ℝ} (hcMin : 0 < cMin) (hcMax : cMin ≤ cMax) (hM : IsMatBound M cMin cMax) :
    IsMatBound M⁻¹ (1 / cMax) (1 / cMin) := by
  have hPD := posDef_of_isMatBound hcMin hM
  rw [isMatBound_iff] at hM
  have hcMax_pos : 0 < cMax := hcMin.trans_le hcMax
  refine (isMatBound_iff M⁻¹ (1 / cMax) (1 / cMin)).mpr ⟨hM.1.inv, fun v => ?_⟩
  simpa only [one_div] using
    Matrix.inv_rlsInfoIntegral_bounds hPD hcMin hcMax_pos (fun w => (hM.2 w).1)
      (fun w => (hM.2 w).2) v

/-- Lower quadratic bound on `‖M *ᵥ v‖₂²` from `IsMatBound M cMin cMax` (`0 ≤ cMin`):
$c_{\min}^2 \|v\|_2^2 \le \|M v\|_2^2$. -/
theorem dot_self_mulVec_ge_sq_of_isMatBound {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    {cMin cMax : ℝ} (hcMin : 0 ≤ cMin) (hM : IsMatBound M cMin cMax) (v : ι → ℝ) :
    cMin ^ 2 * (v ⬝ᵥ v) ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [isMatBound_iff] at hM
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < v ⬝ᵥ v := dot_self_pos_of_ne_zero hv
    have hlo : cMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := (hM.2 v).1
    have hcs := dot_sq_le_dot_mul_dot v (M *ᵥ v)
    have hsq : (cMin * (v ⬝ᵥ v)) ^ 2 ≤ (v ⬝ᵥ (M *ᵥ v)) ^ 2 := by
      nlinarith [mul_nonneg hcMin hv_pos.le]
    have hprod : cMin ^ 2 * (v ⬝ᵥ v) * (v ⬝ᵥ v) ≤ ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) * (v ⬝ᵥ v) := by
      calc cMin ^ 2 * (v ⬝ᵥ v) * (v ⬝ᵥ v)
          = (cMin * (v ⬝ᵥ v)) ^ 2 := by ring
        _ ≤ (v ⬝ᵥ (M *ᵥ v)) ^ 2 := hsq
        _ ≤ (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := hcs
        _ = ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) * (v ⬝ᵥ v) := by ring
    exact le_of_mul_le_mul_right hprod hv_pos

/-- Uniform spectral bounds on `(tunedMeasCov betaR q1 RBar)⁻¹` from uniform bounds on
`betaR`, `‖q1‖₂ = 1`, and `RBar` (Section 4.2, `\eqref{eq:Rnu}`). -/
theorem isMatBound_inv_tunedMeasCov {betaRMin betaRMax μRMin μRMax betaR : ℝ}
    {q1 : Fin 4 → ℝ} {RBar : Matrix (Fin 3) (Fin 3) ℝ}
    (hbeta_lo : 0 < betaRMin) (hbetaR_lo : betaRMin ≤ betaR) (hbetaR_hi : betaR ≤ betaRMax)
    (hμR_lo : 0 < μRMin) (hq1 : q1 ⬝ᵥ q1 = 1)
    (hRsym : RBar.IsSymm)
    (hR_lo : ∀ u : Fin 3 → ℝ, μRMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (RBar *ᵥ u))
    (hR_hi : ∀ u : Fin 3 → ℝ, u ⬝ᵥ (RBar *ᵥ u) ≤ μRMax * (u ⬝ᵥ u)) :
    let rMin := min (betaRMin ^ 2) (μRMin / 4)
    let rMax := max (betaRMax ^ 2) (μRMax / 4)
    0 < rMin ∧ rMin ≤ rMax ∧ IsMatBound (tunedMeasCov betaR q1 RBar)⁻¹ (1 / rMax) (1 / rMin) := by
  intro rMin rMax
  have hrMin_pos : 0 < rMin := lt_min (sq_pos_of_pos hbeta_lo) (by positivity)
  have hbeta_pos : 0 < betaR := hbeta_lo.trans_le hbetaR_lo
  have hrMin_le : rMin ≤ min (betaR ^ 2) (μRMin / 4) :=
    min_le_min (pow_le_pow_left₀ hbeta_lo.le hbetaR_lo 2) le_rfl
  have hrMax_ge : max (betaR ^ 2) (μRMax / 4) ≤ rMax :=
    max_le_max (pow_le_pow_left₀ hbeta_pos.le hbetaR_hi 2) le_rfl
  have hr_le : rMin ≤ rMax := by
    have h1 : rMin ≤ betaRMin ^ 2 := min_le_left _ _
    have h2 : betaRMin ^ 2 ≤ betaRMax ^ 2 :=
      pow_le_pow_left₀ hbeta_lo.le (hbetaR_lo.trans hbetaR_hi) 2
    exact h1.trans (h2.trans (le_max_left _ _))
  have hsym : (tunedMeasCov betaR q1 RBar).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, tunedMeasCov_def, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, smul_eq_mul, mul_comm (q1 j) (q1 i)]
    congr 1
    have ht : (quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) j i =
        (quatKinMat q1 * RBar * (quatKinMat q1)ᵀ)ᵀ i j := rfl
    rw [ht, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hRsym.eq,
      Matrix.mul_assoc]
  have hR_bnds : IsMatBound (tunedMeasCov betaR q1 RBar) rMin rMax := by
    rw [isMatBound_iff]
    refine ⟨hsym, fun w => ⟨?_, ?_⟩⟩
    · have hge := (tunedMeasCov_quadForm_ge hq1 hbeta_pos hμR_lo hR_lo w).2
      exact (mul_le_mul_of_nonneg_right hrMin_le (dot_self_nonneg w)).trans hge
    · have hle := tunedMeasCov_quadForm_le (betaR := betaR) hq1 hR_hi w
      exact hle.trans (mul_le_mul_of_nonneg_right hrMax_ge (dot_self_nonneg w))
  exact ⟨hrMin_pos, hr_le, isMatBound_inv_of_isMatBound hrMin_pos hr_le hR_bnds⟩

/-! ### Closed-loop EKF stability & ISS (Theorem 1 Parts (a)–(b)) -/

private lemma quat_sub_norm_le_segment {q : ℝ → Fin 4 → ℝ} {ωVec : ℝ → Fin 3 → ℝ}
    {ωTrueMax a b : ℝ} (hab : a ≤ b) (hωTrue : 0 ≤ ωTrueMax)
    (hq_unit : ∀ t ∈ Set.Icc a b, q t ⬝ᵥ q t = 1)
    (hω_bnd : ∀ t ∈ Set.Icc a b, ωVec t ⬝ᵥ ωVec t ≤ ωTrueMax ^ 2)
    (hq_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt q (quatKinMat (q t) *ᵥ ωVec t) (Set.Icc a b) t) :
    (q a - q b) ⬝ᵥ (q a - q b) ≤ (ωTrueMax / 2 * (b - a)) ^ 2 := by
  let qE : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => WithLp.toLp 2 (q t)
  let toLpCLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := WithLp.toLp 2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hqE_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt qE (WithLp.toLp 2 (quatKinMat (q t) *ᵥ ωVec t)) (Set.Icc a b) t :=
    fun t ht => toLpCLM.hasFDerivAt.comp_hasDerivWithinAt t (hq_deriv t ht)
  have hdiff : DifferentiableOn ℝ qE (Set.Icc a b) :=
    fun t ht => (hqE_deriv t ht).differentiableWithinAt
  have hderiv_bnd : ∀ t ∈ Set.Ico a b, ‖derivWithin qE (Set.Icc a b) t‖ ≤ ωTrueMax / 2 := by
    intro t ht
    have hmem : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
    have hlt : a < b := lt_of_le_of_lt ht.1 ht.2
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc a b) t :=
      (uniqueDiffOn_Icc hlt).uniqueDiffWithinAt hmem
    rw [(hqE_deriv t hmem).derivWithin huniq]
    have hnorm_sq : ‖WithLp.toLp 2 (quatKinMat (q t) *ᵥ ωVec t)‖ ^ 2 ≤ (ωTrueMax / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hdot : ∑ i : Fin 4, ‖(quatKinMat (q t) *ᵥ ωVec t) i‖ ^ 2 =
          (quatKinMat (q t) *ᵥ ωVec t) ⬝ᵥ (quatKinMat (q t) *ᵥ ωVec t) := by
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hdot, quatKinMat_mulVec_dot_self, hq_unit t hmem]
      calc (1 / 4 : ℝ) * (ωVec t ⬝ᵥ ωVec t)
          ≤ (1 / 4 : ℝ) * ωTrueMax ^ 2 := mul_le_mul_of_nonneg_left (hω_bnd t hmem) (by norm_num)
        _ = (ωTrueMax / 2) ^ 2 := by ring
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment hdiff hderiv_bnd b ⟨hab, le_rfl⟩
  have hnorm_ab : ‖qE b - qE a‖ ^ 2 = (q a - q b) ⬝ᵥ (q a - q b) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [qE, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hnorm_ab]
  exact pow_le_pow_left₀ (norm_nonneg _) hseg 2

private lemma uco_on_Icc_of_xTilde_ball
    {T ωTrueMax dBar : ℝ} (hωTrue : 0 ≤ ωTrueMax) (hdBar : dBar ≤ 1 / 2)
    {yg w : ℝ → Fin 3 → ℝ} {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {q1Meas : ℝ → Fin 4 → ℝ}
    (hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1)
    (hω_bnd : ∀ t ∈ Set.Ici (0 : ℝ),
      (yg t - x t ∘ Sum.inl - w t) ⬝ᵥ (yg t - x t ∘ Sum.inl - w t) ≤ ωTrueMax ^ 2)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ)
        (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
      (Set.Ici 0) t)
    (hd_bnd : ∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar)
    (hball : ∀ t ∈ Set.Icc 0 T, (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ (1 / 16 : ℝ) ^ 2) :
    let ωMax : ℝ := ωTrueMax + 2
    let δ : ℝ := min 1 (1 / (4 * ωMax))
    (∀ t ∈ Set.Icc 0 T, (1 / 2 : ℝ) ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) ∧
      (∀ t ∈ Set.Icc 0 T, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ (3 / 2 : ℝ) ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T, (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2) ∧
      (∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → b - a ≤ δ →
        ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
          ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ ((1 / 2 : ℝ) / 2) ^ 2) := by
  intro ωMax δ
  have hωMax_pos : 0 < ωMax := by dsimp [ωMax]; linarith
  have hqtilde_sq : ∀ t ∈ Set.Icc 0 T,
      ((xHat t - x t) ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr) ≤ (1 / 16 : ℝ) ^ 2 := fun t ht => by
    have hsplit : (xHat t - x t) ⬝ᵥ (xHat t - x t) =
        ((xHat t - x t) ∘ Sum.inl) ⬝ᵥ ((xHat t - x t) ∘ Sum.inl) +
          ((xHat t - x t) ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    linarith [hball t ht, dot_self_nonneg ((xHat t - x t) ∘ Sum.inl)]
  have hbtilde_sq : ∀ t ∈ Set.Icc 0 T,
      ((xHat t - x t) ∘ Sum.inl) ⬝ᵥ ((xHat t - x t) ∘ Sum.inl) ≤ (1 / 16 : ℝ) ^ 2 := fun t ht => by
    have hsplit : (xHat t - x t) ⬝ᵥ (xHat t - x t) =
        ((xHat t - x t) ∘ Sum.inl) ⬝ᵥ ((xHat t - x t) ∘ Sum.inl) +
          ((xHat t - x t) ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    linarith [hball t ht, dot_self_nonneg ((xHat t - x t) ∘ Sum.inr)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hq1 := hq_unit t ht.1
    have hqt := hqtilde_sq t ht
    have hcs := dot_sq_le_dot_mul_dot (x t ∘ Sum.inr) ((xHat t - x t) ∘ Sum.inr)
    have hneg : -((x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr)) ≤ 1 / 16 := by
      have hsq : ((x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        nlinarith
      have habs : |(x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr)| ≤ 1 / 16 :=
        abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
      exact (neg_le_abs _).trans habs
    have hxp : xHat t ∘ Sum.inr = x t ∘ Sum.inr + (xHat t - x t) ∘ Sum.inr := by
      ext i; simp
    rw [hxp, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm ((xHat t - x t) ∘ Sum.inr) (x t ∘ Sum.inr), hq1]
    nlinarith [dot_self_nonneg ((xHat t - x t) ∘ Sum.inr)]
  · intro t ht
    have hq1 := hq_unit t ht.1
    have hqt := hqtilde_sq t ht
    have hcs := dot_sq_le_dot_mul_dot (x t ∘ Sum.inr) ((xHat t - x t) ∘ Sum.inr)
    have hpos : (x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr) ≤ 1 / 16 := by
      have hsq : ((x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        nlinarith
      have habs : |(x t ∘ Sum.inr) ⬝ᵥ ((xHat t - x t) ∘ Sum.inr)| ≤ 1 / 16 :=
        abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
      exact (le_abs_self _).trans habs
    have hxp : xHat t ∘ Sum.inr = x t ∘ Sum.inr + (xHat t - x t) ∘ Sum.inr := by
      ext i; simp
    rw [hxp, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm ((xHat t - x t) ∘ Sum.inr) (x t ∘ Sum.inr), hq1]
    nlinarith
  · intro t ht
    have hωt := hω_bnd t ht.1
    have hwt := hd_bnd t ht.1
    have hw_dot : w t ⬝ᵥ w t ≤ 3 / 4 := by
      have hj : ∀ j : Fin 3, w t j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun j => by
        have hpi := norm_le_pi_norm (Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)) (Sum.inr j)
        rw [Real.norm_eq_abs] at hpi
        have h1 : |w t j| ≤ dBar := by simpa using hpi.trans hwt
        rw [← sq_abs (w t j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hdBar) 2
      calc w t ⬝ᵥ w t = ∑ j : Fin 3, w t j ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _ : Fin 3, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hj j
        _ = 3 / 4 := by norm_num
    have hbt := hbtilde_sq t ht
    let u := yg t - x t ∘ Sum.inl - w t
    let v := w t - (xHat t - x t) ∘ Sum.inl
    have hv_dot : v ⬝ᵥ v ≤ 4 := by
      have h2 := two_mul_dot_le_add_sq (w t) (-((xHat t - x t) ∘ Sum.inl))
      have hv_eq : v = w t + -((xHat t - x t) ∘ Sum.inl) := by rw [sub_eq_add_neg]; rfl
      rw [hv_eq, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (-((xHat t - x t) ∘ Sum.inl)) (w t)]
      have hneg : (-((xHat t - x t) ∘ Sum.inl)) ⬝ᵥ (-((xHat t - x t) ∘ Sum.inl)) =
          ((xHat t - x t) ∘ Sum.inl) ⬝ᵥ ((xHat t - x t) ∘ Sum.inl) := by
        rw [neg_dotProduct, dotProduct_neg, neg_neg]
      linarith [hneg]
    have hcs := dot_sq_le_dot_mul_dot u v
    have h_abs : |u ⬝ᵥ v| ≤ 2 * ωTrueMax := by
      have hsq : (u ⬝ᵥ v) ^ 2 ≤ (2 * ωTrueMax) ^ 2 := by
        calc (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := hcs
          _ ≤ ωTrueMax ^ 2 * 4 := mul_le_mul hωt hv_dot (dot_self_nonneg _) (sq_nonneg _)
          _ = (2 * ωTrueMax) ^ 2 := by ring
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    have hsplit : yg t - xHat t ∘ Sum.inl = u + v := by ext i; simp [u, v]
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    have hle_abs := le_abs_self (u ⬝ᵥ v)
    dsimp [ωMax]
    nlinarith [hωt, hv_dot, h_abs, hle_abs]
  · intro a b ha hb hab hba
    have hsub : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun τ hτ => ha.1.trans hτ.1
    let projInr : (Fin 3 ⊕ Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z => z ∘ Sum.inr
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hq_deriv : ∀ τ ∈ Set.Icc a b,
        HasDerivWithinAt (fun s => x s ∘ Sum.inr)
          (quatKinMat (x τ ∘ Sum.inr) *ᵥ (yg τ - x τ ∘ Sum.inl - w τ)) (Set.Icc a b) τ :=
      fun τ hτ =>
        ((projInr.hasFDerivAt.comp_hasDerivWithinAt τ (hx_deriv τ (hsub hτ))).mono hsub).congr_deriv
          (by ext i; simp [projInr])
    have hq_seg := quat_sub_norm_le_segment hab hωTrue
      (fun τ hτ => hq_unit τ (hsub hτ)) (fun τ hτ => hω_bnd τ (hsub hτ)) hq_deriv
    have hseg_18 : ((x a ∘ Sum.inr) - (x b ∘ Sum.inr)) ⬝ᵥ
        ((x a ∘ Sum.inr) - (x b ∘ Sum.inr)) ≤ (1 / 8 : ℝ) ^ 2 := by
      have hω_sub : ωTrueMax / 2 * (b - a) ≤ 1 / 8 := by
        have hδ_le : δ ≤ 1 / (4 * ωMax) := min_le_right _ _
        have h1 : b - a ≤ 1 / (4 * ωMax) := hba.trans hδ_le
        calc ωTrueMax / 2 * (b - a)
            ≤ ωTrueMax / 2 * (1 / (4 * ωMax)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ωTrueMax / (8 * (ωTrueMax + 2)) := by
              dsimp [ωMax]; field_simp [show ωTrueMax + 2 ≠ 0 by linarith]; ring
          _ ≤ (ωTrueMax + 2) / (8 * (ωTrueMax + 2)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 8 := by field_simp [hωMax_pos.ne']
      exact hq_seg.trans (pow_le_pow_left₀ (by positivity) hω_sub 2)
    let Δq : Fin 4 → ℝ := (x a ∘ Sum.inr) - (x b ∘ Sum.inr)
    let Δt : Fin 4 → ℝ := ((xHat a - x a) ∘ Sum.inr) - ((xHat b - x b) ∘ Sum.inr)
    have hΔt_dot : Δt ⬝ᵥ Δt ≤ (1 / 8 : ℝ) ^ 2 := by
      have ha_t := hqtilde_sq a ha
      have hb_t := hqtilde_sq b hb
      have h2 := two_mul_dot_le_add_sq ((xHat a - x a) ∘ Sum.inr) (-((xHat b - x b) ∘ Sum.inr))
      have hΔt_eq : Δt = ((xHat a - x a) ∘ Sum.inr) + (-((xHat b - x b) ∘ Sum.inr)) := by
        rw [sub_eq_add_neg]; rfl
      rw [hΔt_eq, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (-((xHat b - x b) ∘ Sum.inr)) _]
      have hneg : (-((xHat b - x b) ∘ Sum.inr)) ⬝ᵥ (-((xHat b - x b) ∘ Sum.inr)) =
          ((xHat b - x b) ∘ Sum.inr) ⬝ᵥ ((xHat b - x b) ∘ Sum.inr) := by
        rw [neg_dotProduct, dotProduct_neg, neg_neg]
      nlinarith [hneg]
    have h2 := two_mul_dot_le_add_sq Δq Δt
    have hsplit : ((xHat a ∘ Sum.inr) - (xHat b ∘ Sum.inr)) = Δq + Δt := by
      ext i; simp [Δq, Δt]; ring
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm Δt Δq]
    nlinarith

private lemma noiseGram_lower_closed {q0 : ℝ} (hq0 : 0 ≤ q0)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    q0 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) := by
  have hquad : v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) =
      ((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  let u := (observerNoiseMatrix xHat)ᵀ *ᵥ v
  have hu_inl : ∀ idx : Fin 3 ⊕ Fin 4, u (Sum.inl idx) = v idx := fun idx => by
    simp [u, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hu_ge : v ⬝ᵥ v ≤ u ⬝ᵥ u := by
    have hsplit : u ⬝ᵥ u = (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    have h1 : (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) = v ⬝ᵥ v := by simp [dotProduct, hu_inl]
    linarith [dot_self_nonneg (u ∘ Sum.inr)]
  exact (mul_le_mul_of_nonneg_left hu_ge hq0).trans (hQ_lo u)

private lemma ekf_lyapunov_deriv_ineq
    {lam q0 rInvMax sMin sMax μ K_d r₀ : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMax : 0 < rInvMax)
    (hsMin : 0 < sMin) (hsMax : sMin ≤ sMax)
    (hμ_eq : μ = lam * q0 * sMin ^ 2 / (6 * sMax))
    (hKd_eq : K_d = 4 * rInvMax + 9 / (4 * lam * q0))
    (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ (2 / 3) * lam * q0 * sMin)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {ygSig w : ℝ → Fin 3 → ℝ}
    {q1Meas : ℝ → Fin 4 → ℝ} {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    {t : ℝ} (ht : 0 ≤ t)
    (hRsym : (Rinv t).IsSymm) (hR_nonneg : ∀ u : Fin 4 → ℝ, 0 ≤ u ⬝ᵥ (Rinv t *ᵥ u))
    (hR_hi : ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u))
    (hS_bnd : IsMatBound (S t) sMin sMax)
    (hS_sol : HasDerivWithinAt (fun τ i j => S τ i j)
      (fun i j => riccatiRhs (ygSig t) lam Q (Rinv t) (xHat t) (S t) i j) (Set.Ici 0) t)
    (hx_deriv : HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ)
        (quatKinMat (x t ∘ Sum.inr) *ᵥ (ygSig t - x t ∘ Sum.inl - w t)))
      (Set.Ici 0) t)
    (hxHat_deriv : HasDerivWithinAt xHat
      (ekfRhs (ygSig t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t)
    (hq_unit : (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1)
    (hxTilde_ball : (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ r₀ ^ 2) :
    let xTilde := fun τ => xHat τ - x τ
    let V := fun τ => xTilde τ ⬝ᵥ (S τ *ᵥ xTilde τ)
    let nu := q1Meas t - x t ∘ Sum.inr
    ∃ V' : ℝ,
      HasDerivWithinAt V V' (Set.Ici t) t ∧
      V' ≤ -μ * V t + K_d * ‖Sum.elim nu (w t)‖ ^ 2 := by
  intro xTilde V nu
  have hsMax_pos : 0 < sMax := hsMin.trans_le hsMax
  have hS_unit := isUnit_det_of_isMatBound hsMin hS_bnd
  have hSSinv : S t * (S t)⁻¹ = 1 := Matrix.mul_nonsing_inv (S t) hS_unit
  rw [isMatBound_iff] at hS_bnd
  have hx_drift :
      Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ (ygSig t - x t ∘ Sum.inl - w t)) =
        observerDrift (ygSig t) (x t) -
          Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t) := by
    ext idx
    rcases idx with i | i
    · simp [observerDrift_inl]
    · simp [observerDrift_inr, Matrix.mulVec_sub]
  have hxTilde_deriv :
      HasDerivWithinAt xTilde
        (observerJacobian (ygSig t) (xHat t) *ᵥ xTilde t +
          ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-(observerOutputMatrix *ᵥ xTilde t) + nu) +
          observerNonlinearRem (xTilde t) +
          Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t))
        (Set.Ici t) t := by
    have hd := (hxHat_deriv.sub hx_deriv).mono (Set.Ici_subset_Ici.mpr ht)
    refine hd.congr_deriv ?_
    rw [hx_drift, ekfRhs_def]
    have hq_diff : q1Meas t - observerOutputMatrix *ᵥ xHat t =
        -(observerOutputMatrix *ᵥ xTilde t) + nu := by
      simp only [observerOutputMatrix_mulVec, xTilde, nu]
      ext i; simp
    rw [hq_diff]
    have hsub_eq : observerDrift (ygSig t) (xHat t) - observerDrift (ygSig t) (x t) =
        observerJacobian (ygSig t) (xHat t) *ᵥ xTilde t + observerNonlinearRem (xTilde t) :=
      observerDrift_sub_eq (ygSig t) (xHat t) (x t)
    dsimp [xTilde] at hsub_eq ⊢
    calc observerDrift (ygSig t) (xHat t) +
            ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ
              (-(observerOutputMatrix *ᵥ (xHat t - x t)) + nu) -
            (observerDrift (ygSig t) (x t) -
              Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t))
        = (observerDrift (ygSig t) (xHat t) - observerDrift (ygSig t) (x t)) +
            ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ
              (-(observerOutputMatrix *ᵥ (xHat t - x t)) + nu) +
            Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t) := by abel
      _ = observerJacobian (ygSig t) (xHat t) *ᵥ (xHat t - x t) +
            ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ
              (-(observerOutputMatrix *ᵥ (xHat t - x t)) + nu) +
            observerNonlinearRem (xHat t - x t) +
            Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t) := by
          rw [hsub_eq]; abel
  have hV_deriv := hasDerivWithinAt_riccati_quadForm
    (hS_sol.mono (Set.Ici_subset_Ici.mpr ht)) hS_bnd.1 hxTilde_deriv
  refine ⟨_, hV_deriv, ?_⟩
  let h : Fin 4 → ℝ := observerOutputMatrix *ᵥ xTilde t
  let Sx : Fin 3 ⊕ Fin 4 → ℝ := S t *ᵥ xTilde t
  let rem : Fin 3 ⊕ Fin 4 → ℝ := observerNonlinearRem (xTilde t)
  let wq : Fin 3 ⊕ Fin 4 → ℝ := Sum.elim (0 : Fin 3 → ℝ) (quatKinMat (x t ∘ Sum.inr) *ᵥ w t)
  have hdiff_eq : observerJacobian (ygSig t) (xHat t) *ᵥ xTilde t +
        ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu) + rem + wq -
        observerJacobian (ygSig t) (xHat t) *ᵥ xTilde t =
      ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu) + rem + wq := by
    abel
  have hK_term : Sx ⬝ᵥ (((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu)) =
      -(h ⬝ᵥ (Rinv t *ᵥ h)) + h ⬝ᵥ (Rinv t *ᵥ nu) := by
    have hmul : S t * ((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) =
        observerOutputMatrixᵀ * Rinv t := by
      simp only [← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
    calc Sx ⬝ᵥ (((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu))
        = xTilde t ⬝ᵥ (S t *ᵥ (((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu))) :=
          (symm_dotProduct_mulVec hS_bnd.1 (xTilde t) _).symm
      _ = xTilde t ⬝ᵥ ((observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu)) := by
          rw [Matrix.mulVec_mulVec, hmul]
      _ = (observerOutputMatrix *ᵥ xTilde t) ⬝ᵥ (Rinv t *ᵥ (-h + nu)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose]
      _ = h ⬝ᵥ (Rinv t *ᵥ (-h) + Rinv t *ᵥ nu) := by
          simp only [h, Matrix.mulVec_add]
      _ = -(h ⬝ᵥ (Rinv t *ᵥ h)) + h ⬝ᵥ (Rinv t *ᵥ nu) := by
          rw [dotProduct_add, Matrix.mulVec_neg, dotProduct_neg]
  have hR_cancel : 2 * (-(h ⬝ᵥ (Rinv t *ᵥ h)) + h ⬝ᵥ (Rinv t *ᵥ nu)) + h ⬝ᵥ (Rinv t *ᵥ h) ≤
      rInvMax * (nu ⬝ᵥ nu) := by
    have hdiff_nn : 0 ≤ (h - nu) ⬝ᵥ (Rinv t *ᵥ (h - nu)) := hR_nonneg (h - nu)
    have h_expand : (h - nu) ⬝ᵥ (Rinv t *ᵥ (h - nu)) =
        h ⬝ᵥ (Rinv t *ᵥ h) - 2 * (h ⬝ᵥ (Rinv t *ᵥ nu)) + nu ⬝ᵥ (Rinv t *ᵥ nu) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        symm_dotProduct_mulVec hRsym nu h, dotProduct_comm (Rinv t *ᵥ nu) h]
      ring
    linarith [hR_hi nu]
  have hc_pos : 0 < lam * q0 / 3 := by positivity
  have h_y1 := two_mul_dot_le_weighted hc_pos Sx rem
  have h_y2 := two_mul_dot_le_weighted hc_pos Sx wq
  have hQ_low := noiseGram_lower_closed hq0.le hQ_lo (xHat t) Sx
  have hlamQ : lam * (q0 * (Sx ⬝ᵥ Sx)) ≤
      lam * (Sx ⬝ᵥ ((observerNoiseMatrix (xHat t) * Q * (observerNoiseMatrix (xHat t))ᵀ) *ᵥ Sx)) :=
    mul_le_mul_of_nonneg_left hQ_low hlam.le
  have hSx_sq : sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t) ≤ Sx ⬝ᵥ Sx :=
    dot_self_mulVec_ge_sq_of_isMatBound hsMin.le ((isMatBound_iff _ _ _).mpr hS_bnd) (xTilde t)
  have hrem_le : rem ⬝ᵥ rem ≤ (1 / 16 : ℝ) * (xTilde t ⬝ᵥ xTilde t) ^ 2 :=
    observerNonlinearRem_dot_self_le (xTilde t)
  have hwq_eq : wq ⬝ᵥ wq = (1 / 4 : ℝ) * (w t ⬝ᵥ w t) := by
    have hdot : wq ⬝ᵥ wq =
        (quatKinMat (x t ∘ Sum.inr) *ᵥ w t) ⬝ᵥ (quatKinMat (x t ∘ Sum.inr) *ᵥ w t) := by
      simp [wq, dotProduct, Fintype.sum_sum_type]
    rw [hdot, quatKinMat_mulVec_dot_self, hq_unit]
  have hnu_le : nu ⬝ᵥ nu ≤ 4 * ‖Sum.elim nu (w t)‖ ^ 2 := by
    have hi : ∀ i : Fin 4, nu i ^ 2 ≤ ‖Sum.elim nu (w t)‖ ^ 2 := fun i => by
      have hpi := norm_le_pi_norm (Sum.elim nu (w t)) (Sum.inl i)
      rw [Real.norm_eq_abs] at hpi
      have h1 : |nu i| ≤ ‖Sum.elim nu (w t)‖ := by simpa using hpi
      rw [← sq_abs (nu i)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc nu ⬝ᵥ nu = ∑ i : Fin 4, nu i ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _ : Fin 4, ‖Sum.elim nu (w t)‖ ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = 4 * ‖Sum.elim nu (w t)‖ ^ 2 := by simp
  have hw_le : w t ⬝ᵥ w t ≤ 3 * ‖Sum.elim nu (w t)‖ ^ 2 := by
    have hj : ∀ j : Fin 3, w t j ^ 2 ≤ ‖Sum.elim nu (w t)‖ ^ 2 := fun j => by
      have hpi := norm_le_pi_norm (Sum.elim nu (w t)) (Sum.inr j)
      rw [Real.norm_eq_abs] at hpi
      have h1 : |w t j| ≤ ‖Sum.elim nu (w t)‖ := by simpa using hpi
      rw [← sq_abs (w t j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc w t ⬝ᵥ w t = ∑ j : Fin 3, w t j ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _ : Fin 3, ‖Sum.elim nu (w t)‖ ^ 2 := Finset.sum_le_sum fun j _ => hj j
      _ = 3 * ‖Sum.elim nu (w t)‖ ^ 2 := by simp
  have hquad_nl : (1 / (lam * q0 / 3)) * ((1 / 16 : ℝ) * (xTilde t ⬝ᵥ xTilde t) ^ 2) ≤
      (lam * q0 / 6) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) := by
    have hr₀2 : xTilde t ⬝ᵥ xTilde t ≤ (4 / 9 : ℝ) * (lam * q0 * sMin) ^ 2 := by
      have hsq : r₀ ^ 2 ≤ ((2 / 3 : ℝ) * lam * q0 * sMin) ^ 2 :=
        pow_le_pow_left₀ hr₀_nn hr₀_le 2
      exact hxTilde_ball.trans (hsq.trans_eq (by ring))
    have hcoeff : (3 / (16 * (lam * q0))) * (xTilde t ⬝ᵥ xTilde t) ≤
        (lam * q0 / 6) * sMin ^ 2 := by
      calc (3 / (16 * (lam * q0))) * (xTilde t ⬝ᵥ xTilde t)
          ≤ (3 / (16 * (lam * q0))) * ((4 / 9 : ℝ) * (lam * q0 * sMin) ^ 2) :=
            mul_le_mul_of_nonneg_left hr₀2 (by positivity)
        _ = (1 / 12 : ℝ) * (lam * q0) * sMin ^ 2 := by
            field_simp [hlam.ne', hq0.ne']; ring
        _ ≤ (lam * q0 / 6) * sMin ^ 2 := by
            nlinarith [mul_pos hlam hq0, sq_nonneg sMin]
    calc (1 / (lam * q0 / 3)) * ((1 / 16 : ℝ) * (xTilde t ⬝ᵥ xTilde t) ^ 2)
        = ((3 / (16 * (lam * q0))) * (xTilde t ⬝ᵥ xTilde t)) * (xTilde t ⬝ᵥ xTilde t) := by
          field_simp [hlam.ne', hq0.ne']
      _ ≤ ((lam * q0 / 6) * sMin ^ 2) * (xTilde t ⬝ᵥ xTilde t) :=
          mul_le_mul_of_nonneg_right hcoeff (dot_self_nonneg _)
      _ = (lam * q0 / 6) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) := by ring
  have hV_upper : μ * V t ≤ (lam * q0 / 6) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) := by
    have hV_le : V t ≤ sMax * (xTilde t ⬝ᵥ xTilde t) := (hS_bnd.2 (xTilde t)).2
    have hμ_nn : 0 ≤ μ := by rw [hμ_eq]; positivity
    calc μ * V t ≤ μ * (sMax * (xTilde t ⬝ᵥ xTilde t)) := mul_le_mul_of_nonneg_left hV_le hμ_nn
      _ = (lam * q0 / 6) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) := by
          rw [hμ_eq]; field_simp [hsMax_pos.ne']
  have hdist_le :
      rInvMax * (nu ⬝ᵥ nu) + (1 / (lam * q0 / 3)) * ((1 / 4 : ℝ) * (w t ⬝ᵥ w t)) ≤
        K_d * ‖Sum.elim nu (w t)‖ ^ 2 := by
    have h1 : rInvMax * (nu ⬝ᵥ nu) ≤ rInvMax * (4 * ‖Sum.elim nu (w t)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnu_le hrInvMax.le
    have h2 : (1 / (lam * q0 / 3)) * ((1 / 4 : ℝ) * (w t ⬝ᵥ w t)) ≤
        (1 / (lam * q0 / 3)) * ((1 / 4 : ℝ) * (3 * ‖Sum.elim nu (w t)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le (by norm_num)) (by positivity)
    have hid : rInvMax * (4 * ‖Sum.elim nu (w t)‖ ^ 2) +
          (1 / (lam * q0 / 3)) * ((1 / 4 : ℝ) * (3 * ‖Sum.elim nu (w t)‖ ^ 2)) =
        K_d * ‖Sum.elim nu (w t)‖ ^ 2 := by
      rw [hKd_eq]; field_simp [hlam.ne', hq0.ne']; ring
    linarith
  have hS_lin : 2 * (Sx ⬝ᵥ (((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu) + rem + wq)) =
      2 * (Sx ⬝ᵥ (((S t)⁻¹ * observerOutputMatrixᵀ * Rinv t) *ᵥ (-h + nu))) +
        2 * (Sx ⬝ᵥ rem) + 2 * (Sx ⬝ᵥ wq) := by
    rw [dotProduct_add, dotProduct_add]; ring
  rw [hdiff_eq, hS_lin, hK_term]
  have h1 : (1 / (lam * q0 / 3)) * (rem ⬝ᵥ rem) ≤
      (lam * q0 / 6) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) :=
    (mul_le_mul_of_nonneg_left hrem_le (by positivity)).trans hquad_nl
  have h2 : (1 / (lam * q0 / 3)) * (wq ⬝ᵥ wq) =
      (1 / (lam * q0 / 3)) * ((1 / 4 : ℝ) * (w t ⬝ᵥ w t)) := by rw [hwq_eq]
  have h3 : (lam * q0 / 3) * (sMin ^ 2 * (xTilde t ⬝ᵥ xTilde t)) ≤
      (lam * q0 / 3) * (Sx ⬝ᵥ Sx) :=
    mul_le_mul_of_nonneg_left hSx_sq (by positivity)
  linarith [hR_cancel, h_y1, h_y2, hlamQ, h1, h2, h3, hV_upper, hdist_le]

private lemma vec_const_of_hasDerivWithinAt_zero_Ici {f : ℝ → Fin 3 → ℝ}
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  ext i
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · let proj : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hcont : ContinuousOn (fun τ => f τ i) (Set.Icc 0 t) := fun τ hτ =>
      (proj.hasFDerivAt.comp_hasDerivWithinAt τ (hf τ hτ.1)).continuousWithinAt.mono
        Set.Icc_subset_Ici_self
    have hderiv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt (fun s => f s i) 0 τ := fun τ hτ =>
      ((proj.hasFDerivAt.comp_hasDerivWithinAt τ (hf τ hτ.1.le)).hasDerivAt
        (Ici_mem_nhds hτ.1)).congr_deriv (by simp [proj])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont hderiv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    linarith

private lemma limsup_le_of_eventually_le_tendsto {u g : ℝ → ℝ} {L : ℝ}
    (hu_nonneg : ∀ t : ℝ, 0 ≤ u t) (hbound : ∀ t ≥ 0, u t ≤ g t)
    (hg_lim : Filter.Tendsto g Filter.atTop (𝓝 L)) :
    Filter.limsup u Filter.atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall hu_nonneg)
  · have hev : ∀ᶠ t in Filter.atTop, g t < L + ε := hg_lim (Iio_mem_nhds (by linarith))
    filter_upwards [hev, Filter.eventually_ge_atTop (0 : ℝ)] with t hgt ht0
    exact (hbound t ht0).trans hgt.le

private lemma ekf_exit_ball_global
    {lam q0 rInvMin rInvMax sMin sMax μ K_d r₀ dBar : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hsMin : 0 < sMin) (hsMax : sMin ≤ sMax)
    (hμ_eq : μ = lam * q0 * sMin ^ 2 / (6 * sMax))
    (hKd_eq : K_d = 4 * rInvMax + 9 / (4 * lam * q0))
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ (2 / 3) * lam * q0 * sMin)
    (hdBar_sq : K_d * dBar ^ 2 / μ ≤ sMin * (r₀ / 2) ^ 2)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    {yg w : ℝ → Fin 3 → ℝ} {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {q1Meas : ℝ → Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, rInvMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rinv t *ᵥ u))
    (hR_hi : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u))
    (hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ)
        (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
      (Set.Ici 0) t)
    (hxHat_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xHat
      (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0))
    (hd_bnd : ∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar)
    (hx0_ball : (xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0) < r₀ ^ 2)
    (hV0_lt : (xHat 0 - x 0) ⬝ᵥ (S 0 *ᵥ (xHat 0 - x 0)) < sMin * (r₀ / 2) ^ 2)
    (hS_bound_of_ball : ∀ {T : ℝ}, 0 ≤ T →
      (∀ τ ∈ Set.Icc 0 T, (xHat τ - x τ) ⬝ᵥ (xHat τ - x τ) ≤ r₀ ^ 2) →
      ∀ τ ∈ Set.Icc 0 T, IsMatBound (S τ) sMin sMax) :
    (∀ t ∈ Set.Ici (0 : ℝ), (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ (r₀ / 2) ^ 2) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax) := by
  have hrInvMax_pos : 0 < rInvMax := hrInvMin.trans_le hrInvMax
  have hsMax_pos : 0 < sMax := hsMin.trans_le hsMax
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  have hKd_pos : 0 < K_d := by rw [hKd_eq]; positivity
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht => (hx_deriv t ht).continuousWithinAt
  have hxHat_cont : ContinuousOn xHat (Set.Ici 0) := fun t ht =>
    (hxHat_deriv t ht).continuousWithinAt
  have hS_cont : ContinuousOn (fun τ i j => S τ i j) (Set.Ici 0) := fun t ht =>
    ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS t ht).continuousWithinAt
  let xTilde : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun t => xHat t - x t
  let V : ℝ → ℝ := fun t => xTilde t ⬝ᵥ (S t *ᵥ xTilde t)
  have hxTilde_cont : ContinuousOn xTilde (Set.Ici 0) := hxHat_cont.sub hx_cont
  have hxTilde_sq_cont : ContinuousOn (fun t => xTilde t ⬝ᵥ xTilde t) (Set.Ici 0) :=
    continuousOn_finsetSum _ fun idx _ =>
      (continuousOn_vecEntry hxTilde_cont idx).mul (continuousOn_vecEntry hxTilde_cont idx)
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    change ContinuousOn
      (fun t => ∑ i : Fin 3 ⊕ Fin 4, xTilde t i * ∑ j : Fin 3 ⊕ Fin 4, S t i j * xTilde t j)
      (Set.Ici 0)
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (continuousOn_vecEntry hxTilde_cont i).mul (continuousOn_finsetSum _ fun j _ => ?_)
    exact (continuousOn_matEntry hS_cont i j).mul (continuousOn_vecEntry hxTilde_cont j)
  let B : ℝ := sMin * (r₀ / 2) ^ 2
  have hstrict : ∀ t ∈ Set.Ici (0 : ℝ), xTilde t ⬝ᵥ xTilde t < r₀ ^ 2 := by
    by_contra hne
    push Not at hne
    let exitSet : Set ℝ := {t : ℝ | 0 ≤ t ∧ r₀ ^ 2 ≤ xTilde t ⬝ᵥ xTilde t}
    have hexit_ne : exitSet.Nonempty := hne
    have hexit_bdd : BddBelow exitSet := ⟨0, fun _ ht => ht.1⟩
    let tstar : ℝ := sInf exitSet
    have hexit_closed : IsClosed (Set.Ici (0 : ℝ) ∩ {t : ℝ | r₀ ^ 2 ≤ xTilde t ⬝ᵥ xTilde t}) := by
      have hpre : Set.Ici (0 : ℝ) ∩ {t : ℝ | r₀ ^ 2 ≤ xTilde t ⬝ᵥ xTilde t} =
          Set.Ici (0 : ℝ) ∩ (fun t => xTilde t ⬝ᵥ xTilde t) ⁻¹' Set.Ici (r₀ ^ 2) := rfl
      rw [hpre]
      exact hxTilde_sq_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have htstar_mem : tstar ∈ exitSet := hexit_closed.csInf_mem hexit_ne hexit_bdd
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
      · exfalso; rw [← h0] at htstar_mem; linarith [htstar_mem.2, hx0_ball]
      · exact hpos
    have hlt_before : ∀ τ ∈ Set.Ico 0 tstar, xTilde τ ⬝ᵥ xTilde τ < r₀ ^ 2 := fun τ hτ => by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (csInf_le hexit_bdd ⟨hτ.1, hge⟩) hτ.2
    have hne_bot : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    have hle_at_tstar : xTilde tstar ⬝ᵥ xTilde tstar ≤ r₀ ^ 2 := by
      have htend : Filter.Tendsto (fun τ => xTilde τ ⬝ᵥ xTilde τ) (𝓝[Set.Ico 0 tstar] tstar)
          (𝓝 (xTilde tstar ⬝ᵥ xTilde tstar)) :=
        (hxTilde_sq_cont tstar htstar_mem.1).tendsto.mono_left
          (nhdsWithin_mono tstar fun τ hτ => hτ.1)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun τ hτ => (hlt_before τ hτ).le)
    have hball_Icc : ∀ τ ∈ Set.Icc 0 tstar, xTilde τ ⬝ᵥ xTilde τ ≤ r₀ ^ 2 := fun τ hτ => by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact hle_at_tstar
      · exact (hlt_before τ ⟨hτ.1, hlt⟩).le
    have hS_Icc := hS_bound_of_ball htstar_mem.1 hball_Icc
    have hIco_deriv : ∀ s ∈ Set.Ico 0 tstar, ∃ V' : ℝ,
        HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ -μ * V s + K_d * dBar ^ 2 := by
      intro s hs
      have hs_mem : s ∈ Set.Icc 0 tstar := Set.Ico_subset_Icc_self hs
      obtain ⟨V', hVd, hVle⟩ := ekf_lyapunov_deriv_ineq hlam hq0 hrInvMax_pos hsMin hsMax
        hμ_eq hKd_eq hr₀_pos.le hr₀_le hQ_lo hs.1 (hRsym s hs.1)
        (fun u => (mul_nonneg hrInvMin.le (dot_self_nonneg u)).trans (hR_lo s hs.1 u))
        (hR_hi s hs.1) (hS_Icc s hs_mem)
        ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS s hs.1)
        (hx_deriv s hs.1) (hxHat_deriv s hs.1) (hq_unit s hs.1) (hball_Icc s hs_mem)
      have hd_sq : ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ dBar ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hd_bnd s hs.1) 2
      have hKd_le : K_d * ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ K_d * dBar ^ 2 :=
        mul_le_mul_of_nonneg_left hd_sq hKd_pos.le
      exact ⟨V', hVd, by linarith⟩
    let V' : ℝ → ℝ := fun s => if hs : s ∈ Set.Ico 0 tstar then (hIco_deriv s hs).choose else 0
    have hVd : ∀ s ∈ Set.Ico 0 tstar, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs => by
      dsimp only [V']; rw [dite_eq_left hs]; exact (hIco_deriv s hs).choose_spec.1
    have hVle : ∀ s ∈ Set.Ico 0 tstar, V' s ≤ -μ * V s + K_d * dBar ^ 2 := fun s hs => by
      dsimp only [V']; rw [dite_eq_left hs]; exact (hIco_deriv s hs).choose_spec.2
    have hV_Ico_le : ∀ s ∈ Set.Ico 0 tstar, V s ≤ B := fun s hs => by
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ_pos
        (hV_cont.mono fun τ hτ => hτ.1) hVd hVle hs
      have hexp_pos : 0 < Real.exp (-μ * (s - 0)) := Real.exp_pos _
      have hexp_le1 : Real.exp (-μ * (s - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hμ_pos])
      calc V s ≤ V 0 * Real.exp (-μ * (s - 0)) +
              (K_d * dBar ^ 2 / μ) * (1 - Real.exp (-μ * (s - 0))) := by
            simpa [sub_zero] using haff
        _ ≤ B * Real.exp (-μ * (s - 0)) + B * (1 - Real.exp (-μ * (s - 0))) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hV0_lt.le hexp_pos.le)
              (mul_le_mul_of_nonneg_right hdBar_sq (by linarith))
        _ = B := by ring
    have hVtstar_le : V tstar ≤ B := by
      have htend : Filter.Tendsto V (𝓝[Set.Ico 0 tstar] tstar) (𝓝 (V tstar)) :=
        (hV_cont tstar htstar_mem.1).tendsto.mono_left
          (nhdsWithin_mono tstar fun τ hτ => hτ.1)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hV_Ico_le)
    have hS_tstar := ((isMatBound_iff _ _ _).mp (hS_Icc tstar ⟨htstar_mem.1, le_rfl⟩)).2
      (xTilde tstar) |>.1
    have hcontra : xTilde tstar ⬝ᵥ xTilde tstar ≤ (r₀ / 2) ^ 2 :=
      le_of_mul_le_mul_left (hS_tstar.trans hVtstar_le) hsMin
    have hlt_r0 : (r₀ / 2) ^ 2 < r₀ ^ 2 := by nlinarith [hr₀_pos]
    exact not_lt_of_ge htstar_mem.2 (hcontra.trans_lt hlt_r0)
  have hball_global : ∀ t ∈ Set.Ici (0 : ℝ), xTilde t ⬝ᵥ xTilde t ≤ (r₀ / 2) ^ 2 := by
    have hV_Ici_deriv : ∀ s ∈ Set.Ici (0 : ℝ), ∃ V' : ℝ,
        HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ -μ * V s + K_d * dBar ^ 2 := by
      intro s hs
      have hball_s : ∀ τ ∈ Set.Icc 0 s, xTilde τ ⬝ᵥ xTilde τ ≤ r₀ ^ 2 :=
        fun τ hτ => (hstrict τ hτ.1).le
      have hSs := hS_bound_of_ball hs hball_s s ⟨hs, le_rfl⟩
      obtain ⟨V', hVd, hVle⟩ := ekf_lyapunov_deriv_ineq hlam hq0 hrInvMax_pos hsMin hsMax
        hμ_eq hKd_eq hr₀_pos.le hr₀_le hQ_lo hs (hRsym s hs)
        (fun u => (mul_nonneg hrInvMin.le (dot_self_nonneg u)).trans (hR_lo s hs u))
        (hR_hi s hs) hSs ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS s hs)
        (hx_deriv s hs) (hxHat_deriv s hs) (hq_unit s hs) (hstrict s hs).le
      have hd_sq : ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ dBar ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hd_bnd s hs) 2
      have hKd_le : K_d * ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ K_d * dBar ^ 2 :=
        mul_le_mul_of_nonneg_left hd_sq hKd_pos.le
      exact ⟨V', hVd, by linarith⟩
    let V' : ℝ → ℝ := fun s => if hs : s ∈ Set.Ici (0 : ℝ) then (hV_Ici_deriv s hs).choose else 0
    have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs => by
      dsimp only [V']; rw [dite_eq_left hs]; exact (hV_Ici_deriv s hs).choose_spec.1
    have hVle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -μ * V s + K_d * dBar ^ 2 := fun s hs => by
      dsimp only [V']; rw [dite_eq_left hs]; exact (hV_Ici_deriv s hs).choose_spec.2
    intro t ht
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos hV_cont hVd hVle ht
    have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
    have hexp_le1 : Real.exp (-μ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t from ht, hμ_pos])
    have hVt : V t ≤ B := by
      calc V t ≤ V 0 * Real.exp (-μ * t) + (K_d * dBar ^ 2 / μ) * (1 - Real.exp (-μ * t)) := haff
        _ ≤ B * Real.exp (-μ * t) + B * (1 - Real.exp (-μ * t)) :=
            add_le_add (mul_le_mul_of_nonneg_right hV0_lt.le hexp_pos.le)
              (mul_le_mul_of_nonneg_right hdBar_sq (by linarith))
        _ = B := by ring
    have hSt := (isMatBound_iff _ _ _).mp
      (hS_bound_of_ball ht (fun τ hτ => (hstrict τ hτ.1).le) t ⟨ht, le_rfl⟩)
    exact le_of_mul_le_mul_left ((hSt.2 (xTilde t)).1.trans hVt) hsMin
  have hS_global : ∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax := fun t ht =>
    hS_bound_of_ball ht (fun τ hτ => (hball_global τ hτ.1).trans
      (pow_le_pow_left₀ (by positivity) (half_le_self hr₀_pos.le) 2)) t ⟨ht, le_rfl⟩
  exact ⟨hball_global, hS_global⟩

private lemma ekf_state_bounded_of_ball {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    {yg w : ℝ → Fin 3 → ℝ} {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    (hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ)
        (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
      (Set.Ici 0) t)
    (hball : ∀ t ∈ Set.Ici (0 : ℝ), (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ (r₀ / 2) ^ 2) :
    ∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M := by
  let projInl : (Fin 3 ⊕ Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z ∘ Sum.inl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hb_const : ∀ t ∈ Set.Ici (0 : ℝ), x t ∘ Sum.inl = x 0 ∘ Sum.inl :=
    fun t ht => vec_const_of_hasDerivWithinAt_zero_Ici (fun τ hτ => by
      refine (projInl.hasFDerivAt.comp_hasDerivWithinAt τ (hx_deriv τ hτ)).congr_deriv ?_
      ext i; simp [projInl]) ht
  let M : ℝ := max (‖x 0 ∘ Sum.inl‖ + r₀ / 2 + 1) (1 + r₀ / 2 + 1)
  refine ⟨M, by dsimp [M]; positivity, fun t ht => ?_⟩
  have hxTilde_norm : ∀ idx : Fin 3 ⊕ Fin 4, |(xHat t - x t) idx| ≤ r₀ / 2 := fun idx => by
    have hsq : (xHat t - x t) idx ^ 2 ≤ (xHat t - x t) ⬝ᵥ (xHat t - x t) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun j _ => mul_self_nonneg ((xHat t - x t) j)) (Finset.mem_univ idx)
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans (hball t ht)) (by positivity))
  refine (pi_norm_le_iff_of_nonneg (by dsimp [M]; positivity)).2 fun idx => ?_
  rw [Real.norm_eq_abs]
  have hsplit : xHat t idx = x t idx + (xHat t - x t) idx := by simp
  have htri : |xHat t idx| ≤ |x t idx| + |(xHat t - x t) idx| := by
    rw [hsplit]; exact abs_add_le _ _
  rcases idx with i | i
  · have hbi : |x t (Sum.inl i)| ≤ ‖x 0 ∘ Sum.inl‖ := by
      change |(x t ∘ Sum.inl) i| ≤ ‖x 0 ∘ Sum.inl‖
      rw [hb_const t ht]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x 0 ∘ Sum.inl) i
    exact htri.trans (by
      have hsub := hxTilde_norm (Sum.inl i)
      dsimp only [Pi.sub_apply] at hsub
      dsimp [M]; exact le_trans (by linarith) (le_max_left _ _))
  · have hqi : |x t (Sum.inr i)| ≤ 1 := by
      have hsq : (x t (Sum.inr i)) ^ 2 ≤ 1 ^ 2 := by
        have h1 : (x t ∘ Sum.inr) i ^ 2 ≤ (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun j _ => mul_self_nonneg ((x t ∘ Sum.inr) j))
              (Finset.mem_univ i)
        exact h1.trans_eq (by rw [hq_unit t ht, one_pow])
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
    exact htri.trans (by
      have hsub := hxTilde_norm (Sum.inr i)
      dsimp only [Pi.sub_apply] at hsub
      dsimp [M]; exact le_trans (by linarith) (le_max_right _ _))

private lemma ekf_iss_limsup_bound
    {lam q0 rInvMin rInvMax sMin sMax μ K_d r₀ dBar : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hsMin : 0 < sMin) (hsMax : sMin ≤ sMax)
    (hμ_eq : μ = lam * q0 * sMin ^ 2 / (6 * sMax))
    (hKd_eq : K_d = 4 * rInvMax + 9 / (4 * lam * q0))
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ (2 / 3) * lam * q0 * sMin)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    {yg w : ℝ → Fin 3 → ℝ} {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {q1Meas : ℝ → Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hR_lo : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, rInvMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rinv t *ᵥ u))
    (hR_hi : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u))
    (hq_unit : ∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1)
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
      (Sum.elim (0 : Fin 3 → ℝ)
        (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
      (Set.Ici 0) t)
    (hxHat_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xHat
      (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t)
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0))
    (hS_global : ∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax)
    (hball : ∀ t ∈ Set.Ici (0 : ℝ), (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ (r₀ / 2) ^ 2)
    (hd_bnd : ∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar) :
    let dInf : ℝ :=
      ⨆ s : {t : ℝ // 0 ≤ t}, ‖Sum.elim (q1Meas s.1 - x s.1 ∘ Sum.inr) (w s.1)‖
    let cGain : ℝ := Real.sqrt (K_d / (μ * sMin))
    Filter.limsup (fun t => ‖xHat t ∘ Sum.inr - x t ∘ Sum.inr‖) Filter.atTop ≤ cGain * dInf ∧
      Filter.limsup
        (fun t => Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
          (xHat t ∘ Sum.inr - x t ∘ Sum.inr))) Filter.atTop ≤ cGain * dInf := by
  intro dInf cGain
  have hrInvMax_pos : 0 < rInvMax := hrInvMin.trans_le hrInvMax
  have hsMax_pos : 0 < sMax := hsMin.trans_le hsMax
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  have hKd_pos : 0 < K_d := by rw [hKd_eq]; positivity
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht => (hx_deriv t ht).continuousWithinAt
  have hxHat_cont : ContinuousOn xHat (Set.Ici 0) := fun t ht =>
    (hxHat_deriv t ht).continuousWithinAt
  have hS_cont : ContinuousOn (fun τ i j => S τ i j) (Set.Ici 0) := fun t ht =>
    ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS t ht).continuousWithinAt
  let xTilde : ℝ → Fin 3 ⊕ Fin 4 → ℝ := fun t => xHat t - x t
  let V : ℝ → ℝ := fun t => xTilde t ⬝ᵥ (S t *ᵥ xTilde t)
  have hxTilde_cont : ContinuousOn xTilde (Set.Ici 0) := hxHat_cont.sub hx_cont
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    change ContinuousOn
      (fun t => ∑ i : Fin 3 ⊕ Fin 4, xTilde t i * ∑ j : Fin 3 ⊕ Fin 4, S t i j * xTilde t j)
      (Set.Ici 0)
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (continuousOn_vecEntry hxTilde_cont i).mul (continuousOn_finsetSum _ fun j _ => ?_)
    exact (continuousOn_matEntry hS_cont i j).mul (continuousOn_vecEntry hxTilde_cont j)
  have hd_bdd : BddAbove
      (Set.range fun s : {t : ℝ // 0 ≤ t} =>
        ‖Sum.elim (q1Meas s.1 - x s.1 ∘ Sum.inr) (w s.1)‖) :=
    ⟨dBar, fun _ ⟨s, hs⟩ => hs ▸ hd_bnd s.1 s.2⟩
  have hdInf_nn : 0 ≤ dInf := by
    have h0 : 0 ≤ ‖Sum.elim (q1Meas 0 - x 0 ∘ Sum.inr) (w 0)‖ := norm_nonneg _
    exact h0.trans (le_ciSup hd_bdd ⟨0, le_rfl⟩)
  have hr₀_half_sq : (r₀ / 2) ^ 2 ≤ r₀ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (half_le_self hr₀_pos.le) 2
  have hV_Ici_dInf : ∀ s ∈ Set.Ici (0 : ℝ), ∃ V' : ℝ,
      HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ -μ * V s + K_d * dInf ^ 2 := by
    intro s hs
    have hball_s : (xHat s - x s) ⬝ᵥ (xHat s - x s) ≤ r₀ ^ 2 :=
      (hball s hs).trans hr₀_half_sq
    obtain ⟨V', hVd, hVle⟩ := ekf_lyapunov_deriv_ineq hlam hq0 hrInvMax_pos hsMin hsMax
      hμ_eq hKd_eq hr₀_pos.le hr₀_le hQ_lo hs (hRsym s hs)
      (fun u => (mul_nonneg hrInvMin.le (dot_self_nonneg u)).trans (hR_lo s hs u))
      (hR_hi s hs) (hS_global s hs) ((isRiccatiSolOn_iff _ _ _ _ _ _ _).mp hS s hs)
      (hx_deriv s hs) (hxHat_deriv s hs) (hq_unit s hs) hball_s
    have hd_s : ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ≤ dInf :=
      le_ciSup hd_bdd ⟨s, hs⟩
    have hd_sq : ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ dInf ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_s 2
    have hKd_le : K_d * ‖Sum.elim (q1Meas s - x s ∘ Sum.inr) (w s)‖ ^ 2 ≤ K_d * dInf ^ 2 :=
      mul_le_mul_of_nonneg_left hd_sq hKd_pos.le
    exact ⟨V', hVd, by linarith⟩
  let V' : ℝ → ℝ := fun s => if hs : s ∈ Set.Ici (0 : ℝ) then (hV_Ici_dInf s hs).choose else 0
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs => by
    dsimp only [V']; rw [dite_eq_left hs]; exact (hV_Ici_dInf s hs).choose_spec.1
  have hVle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -μ * V s + K_d * dInf ^ 2 := fun s hs => by
    dsimp only [V']; rw [dite_eq_left hs]; exact (hV_Ici_dInf s hs).choose_spec.2
  let g : ℝ → ℝ := fun t => Real.sqrt ((V 0 * Real.exp (-μ * t) + K_d * dInf ^ 2 / μ) / sMin)
  have hq_eucl_le : ∀ t ≥ (0 : ℝ),
      Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
        (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) ≤ g t := fun t ht => by
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos hV_cont hVd hVle ht
    have hS0_b := ((isMatBound_iff _ _ _).mp (hS_global 0 le_rfl)).2 (xTilde 0) |>.1
    have hV_nonneg : 0 ≤ V 0 := (mul_nonneg hsMin.le (dot_self_nonneg _)).trans hS0_b
    have hexp_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
    have hVt_le : V t ≤ V 0 * Real.exp (-μ * t) + K_d * dInf ^ 2 / μ := by
      have h1 : (K_d * dInf ^ 2 / μ) * (1 - Real.exp (-μ * t)) ≤ K_d * dInf ^ 2 / μ := by
        nlinarith [show 0 ≤ K_d * dInf ^ 2 / μ by positivity]
      linarith
    have hq_le_V : sMin * ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
        (xHat t ∘ Sum.inr - x t ∘ Sum.inr)) ≤ V t := by
      have hsub : (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ≤
          xTilde t ⬝ᵥ xTilde t := by
        have hs : xTilde t ⬝ᵥ xTilde t = (xTilde t ∘ Sum.inl) ⬝ᵥ (xTilde t ∘ Sum.inl) +
            (xTilde t ∘ Sum.inr) ⬝ᵥ (xTilde t ∘ Sum.inr) := by
          simp [dotProduct, Fintype.sum_sum_type]
        have hcomp : xTilde t ∘ Sum.inr = xHat t ∘ Sum.inr - x t ∘ Sum.inr := rfl
        rw [hcomp] at hs
        linarith [dot_self_nonneg (xTilde t ∘ Sum.inl)]
      have hSt := ((isMatBound_iff _ _ _).mp (hS_global t ht)).2 (xTilde t) |>.1
      exact (mul_le_mul_of_nonneg_left hsub hsMin.le).trans hSt
    have hdiv_le : (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ≤
        (V 0 * Real.exp (-μ * t) + K_d * dInf ^ 2 / μ) / sMin :=
      (le_div_iff₀ hsMin).mpr (by rw [mul_comm]; exact hq_le_V.trans hVt_le)
    exact Real.sqrt_le_sqrt hdiv_le
  have hq_pi_le : ∀ t ≥ (0 : ℝ), ‖xHat t ∘ Sum.inr - x t ∘ Sum.inr‖ ≤ g t := fun t ht => by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    have hsq : (xHat t ∘ Sum.inr - x t ∘ Sum.inr) i ^ 2 ≤
        (xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr - x t ∘ Sum.inr) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun j _ => mul_self_nonneg ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) j))
          (Finset.mem_univ i)
    exact (Real.sqrt_le_sqrt hsq).trans (hq_eucl_le t ht)
  have hg_lim : Filter.Tendsto g Filter.atTop (𝓝 (cGain * dInf)) := by
    have hneg : Filter.Tendsto (fun t : ℝ => -μ * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-μ * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have harg : Filter.Tendsto (fun t : ℝ => (V 0 * Real.exp (-μ * t) + K_d * dInf ^ 2 / μ) / sMin)
        Filter.atTop (𝓝 ((K_d / (μ * sMin)) * dInf ^ 2)) := by
      have hlim_eq : ((V 0 * 0 + K_d * dInf ^ 2 / μ) / sMin) = (K_d / (μ * sMin)) * dInf ^ 2 := by
        field_simp [hμ_pos.ne', hsMin.ne']; ring
      rw [← hlim_eq]
      exact (((tendsto_const_nhds.mul hexp).add tendsto_const_nhds).div_const sMin)
    have hsqrt : Filter.Tendsto g Filter.atTop (𝓝 (Real.sqrt ((K_d / (μ * sMin)) * dInf ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp harg
    have hβ_eq : Real.sqrt ((K_d / (μ * sMin)) * dInf ^ 2) = cGain * dInf := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hdInf_nn]
    exact hβ_eq ▸ hsqrt
  exact ⟨limsup_le_of_eventually_le_tendsto (fun t => norm_nonneg _) hq_pi_le hg_lim,
    limsup_le_of_eventually_le_tendsto (fun t => Real.sqrt_nonneg _) hq_eucl_le hg_lim⟩

/-- Target-radius version of Theorem 1 Parts (a)–(b), providing a simultaneous radius
`rBound ≤ rTarget` for the closed-loop error ball `‖\hat{x}(t) - x(t)‖₂ ≤ rBound / 2` together with
uniform DRE spectral bounds, state boundedness, and local ISS with linear class-$\mathcal{K}$
gain. -/
theorem ekf_iss_of_target
    {lam q0 q1 rInvMin rInvMax s0Min s0Max ωTrueMax rTarget : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max) (hωTrue : 0 ≤ ωTrueMax)
    (hrTarget : 0 < rTarget)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u)) :
    ∃ sMin > 0, ∃ sMax > 0, ∃ ρ > 0, ∃ dBar > 0, ∃ rBound > 0, rBound ≤ rTarget ∧
      ∃ β : ℝ → ℝ, ODE.IsClassK β ∧
      ∀ {yg w : ℝ → Fin 3 → ℝ} {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
        {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {q1Meas : ℝ → Fin 4 → ℝ}
        {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
        ContinuousOn yg (Set.Ici 0) → ContinuousOn Rinv (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, rInvMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rinv t *ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          (yg t - x t ∘ Sum.inl - w t) ⬝ᵥ (yg t - x t ∘ Sum.inl - w t) ≤ ωTrueMax ^ 2) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
          (Sum.elim (0 : Fin 3 → ℝ)
            (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
          (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xHat
          (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
        IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
        (S 0).IsSymm →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v)) →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) →
        ‖xHat 0 - x 0‖ ≤ ρ →
        (∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar) →
        let dInf : ℝ :=
          ⨆ s : {t : ℝ // 0 ≤ t}, ‖Sum.elim (q1Meas s.1 - x s.1 ∘ Sum.inr) (w s.1)‖
        (∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax) ∧
          (∀ t ∈ Set.Ici (0 : ℝ), (xHat t - x t) ⬝ᵥ (xHat t - x t) ≤ (rBound / 2) ^ 2) ∧
          (∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M) ∧
          Filter.limsup (fun t => ‖xHat t ∘ Sum.inr - x t ∘ Sum.inr‖) Filter.atTop ≤ β dInf ∧
          Filter.limsup
            (fun t => Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
              (xHat t ∘ Sum.inr - x t ∘ Sum.inr))) Filter.atTop ≤ β dInf := by
  let ωMax : ℝ := ωTrueMax + 2
  let δ : ℝ := min 1 (1 / (4 * ωMax))
  have hωMax_pos : 0 < ωMax := by dsimp [ωMax]; linarith
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hqMin : (0 : ℝ) < 1 / 2 := by norm_num
  have hqMax : (1 / 2 : ℝ) ≤ 3 / 2 := by norm_num
  obtain ⟨sMin, hsMin, sMax, hsMax, hsMin_le, hDRE⟩ :=
    riccatiSol_bounds_of_Icc_uniform hδ hlam hq0 hq1 hrInvMin hrInvMax hqMin hqMax hωMax_pos.le
      hs0Min hs0Max hQsym hQ_lo hQ_hi
  let r₀ : ℝ := min (1 / 16) (min rTarget ((2 / 3) * lam * q0 * sMin))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (lt_min hrTarget (by positivity))
  have hr₀_le_16 : r₀ ≤ 1 / 16 := min_le_left _ _
  have hr₀_le_target : r₀ ≤ rTarget := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_nl : r₀ ≤ (2 / 3) * lam * q0 * sMin :=
    (min_le_right _ _).trans (min_le_right _ _)
  let μ : ℝ := lam * q0 * sMin ^ 2 / (6 * sMax)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hrInvMax_pos : 0 < rInvMax := hrInvMin.trans_le hrInvMax
  let K_d : ℝ := 4 * rInvMax + 9 / (4 * lam * q0)
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  let ρ : ℝ := (r₀ / 6) * Real.sqrt (sMin / sMax)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  let dBar : ℝ := min (1 / 2) ((r₀ / 2) * Real.sqrt (sMin * μ / K_d))
  have hdBar_pos : 0 < dBar := lt_min (by norm_num) (by positivity)
  let cGain : ℝ := Real.sqrt (K_d / (μ * sMin))
  have hcGain_pos : 0 < cGain := by dsimp [cGain]; positivity
  let β : ℝ → ℝ := fun r => cGain * r
  refine ⟨sMin, hsMin, sMax, hsMax, ρ, hρ_pos, dBar, hdBar_pos, r₀, hr₀_pos, hr₀_le_target, β,
    ODE.isClassK_mul_left hcGain_pos, ?_⟩
  intro yg w Rinv x xHat q1Meas S hyg hRinv hRsym hR_lo hR_hi hq_unit hω_bnd hx_deriv
    hxHat_deriv hS hS0sym hS0_lo hS0_hi hx0 hd_bnd dInf
  have hxHat_cont : ContinuousOn xHat (Set.Ici 0) := fun t ht =>
    (hxHat_deriv t ht).continuousWithinAt
  have hx0_dot : (xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0) ≤ 7 * ρ ^ 2 := by
    have hi : ∀ idx : Fin 3 ⊕ Fin 4, (xHat 0 - x 0) idx ^ 2 ≤ ρ ^ 2 := fun idx => by
      have h1 : |(xHat 0 - x 0) idx| ≤ ‖xHat 0 - x 0‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (xHat 0 - x 0) idx
      rw [← sq_abs ((xHat 0 - x 0) idx)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hx0) 2
    calc (xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0) = ∑ idx : Fin 3 ⊕ Fin 4, (xHat 0 - x 0) idx ^ 2 := by
          simp [dotProduct, sq]
      _ ≤ ∑ _ : Fin 3 ⊕ Fin 4, ρ ^ 2 := Finset.sum_le_sum fun idx _ => hi idx
      _ = 7 * ρ ^ 2 := by simp [Fintype.card_sum]
  have hρ_sq : 7 * ρ ^ 2 = (7 / 36 : ℝ) * (sMin / sMax) * r₀ ^ 2 := by
    dsimp [ρ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hx0_ball : (xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0) < r₀ ^ 2 := by
    have h7 : (7 / 36 : ℝ) * (sMin / sMax) ≤ 7 / 36 := by
      have hs : sMin / sMax ≤ 1 := (div_le_one hsMax).mpr hsMin_le
      nlinarith
    have hr0_sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
    nlinarith [hx0_dot, hρ_sq]
  have hdBar_le_12 : dBar ≤ 1 / 2 := min_le_left _ _
  have hdBar_sq : K_d * dBar ^ 2 / μ ≤ sMin * (r₀ / 2) ^ 2 := by
    have hd1 : dBar ≤ (r₀ / 2) * Real.sqrt (sMin * μ / K_d) := min_le_right _ _
    have hd2 : dBar ^ 2 ≤ ((r₀ / 2) * Real.sqrt (sMin * μ / K_d)) ^ 2 :=
      pow_le_pow_left₀ hdBar_pos.le hd1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hd2
    calc K_d * dBar ^ 2 / μ
        ≤ K_d * ((r₀ / 2) ^ 2 * (sMin * μ / K_d)) / μ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hKd_pos.le) hμ_pos.le
      _ = sMin * (r₀ / 2) ^ 2 := by field_simp [hKd_pos.ne', hμ_pos.ne']
  have hS_bound_of_ball : ∀ {T : ℝ}, 0 ≤ T →
      (∀ τ ∈ Set.Icc 0 T, (xHat τ - x τ) ⬝ᵥ (xHat τ - x τ) ≤ r₀ ^ 2) →
      ∀ τ ∈ Set.Icc 0 T, IsMatBound (S τ) sMin sMax := fun {T} hT hball_T => by
    have hball_16 : ∀ τ ∈ Set.Icc 0 T, (xHat τ - x τ) ⬝ᵥ (xHat τ - x τ) ≤ (1 / 16 : ℝ) ^ 2 :=
      fun τ hτ => (hball_T τ hτ).trans (pow_le_pow_left₀ hr₀_pos.le hr₀_le_16 2)
    have huco :=
      uco_on_Icc_of_xTilde_ball hωTrue hdBar_le_12 hq_unit hω_bnd hx_deriv hd_bnd hball_16
    have hsub : Set.Icc 0 T ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
    exact hDRE hT (hyg.mono hsub) (hRinv.mono hsub) (hxHat_cont.mono hsub)
      (fun τ hτ => hRsym τ (hsub hτ)) (fun τ hτ => hR_lo τ (hsub hτ))
      (fun τ hτ => hR_hi τ (hsub hτ)) huco.1 huco.2.1 huco.2.2.1 huco.2.2.2
      (hS.mono hsub) hS0sym hS0_lo hS0_hi
  have hS0_isMat : IsMatBound (S 0) sMin sMax :=
    hS_bound_of_ball le_rfl (fun τ hτ => by
      have h0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst h0; exact hx0_ball.le) 0 ⟨le_rfl, le_rfl⟩
  have hV0_lt : (xHat 0 - x 0) ⬝ᵥ (S 0 *ᵥ (xHat 0 - x 0)) < sMin * (r₀ / 2) ^ 2 := by
    have h1 : (xHat 0 - x 0) ⬝ᵥ (S 0 *ᵥ (xHat 0 - x 0)) ≤
        sMax * ((xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0)) :=
      ((isMatBound_iff _ _ _).mp hS0_isMat).2 (xHat 0 - x 0) |>.2
    have h2 : sMax * ((xHat 0 - x 0) ⬝ᵥ (xHat 0 - x 0)) ≤ sMax * (7 * ρ ^ 2) :=
      mul_le_mul_of_nonneg_left hx0_dot hsMax.le
    have h3 : sMax * (7 * ρ ^ 2) = (7 / 36 : ℝ) * sMin * r₀ ^ 2 := by
      rw [hρ_sq]; field_simp [hsMax.ne']
    have hB_eq : sMin * (r₀ / 2) ^ 2 = (9 / 36 : ℝ) * sMin * r₀ ^ 2 := by ring
    have hpos : 0 < sMin * r₀ ^ 2 := mul_pos hsMin (sq_pos_of_pos hr₀_pos)
    linarith
  obtain ⟨hball_global, hS_global⟩ := ekf_exit_ball_global hlam hq0 hrInvMin hrInvMax hsMin hsMin_le
    rfl rfl hr₀_pos hr₀_le_nl hdBar_sq hQ_lo hRsym hR_lo hR_hi hq_unit hx_deriv
    hxHat_deriv hS hd_bnd hx0_ball hV0_lt hS_bound_of_ball
  obtain ⟨M, hM_pos, hM_bnd⟩ := ekf_state_bounded_of_ball hr₀_pos hq_unit hx_deriv hball_global
  obtain ⟨hlim_pi, hlim_l2⟩ := ekf_iss_limsup_bound hlam hq0 hrInvMin hrInvMax hsMin hsMin_le
    rfl rfl hr₀_pos hr₀_le_nl hQ_lo hRsym hR_lo hR_hi hq_unit hx_deriv hxHat_deriv hS
    hS_global hball_global hd_bnd
  exact ⟨hS_global, hball_global, ⟨M, hM_pos, hM_bnd⟩, hlim_pi, hlim_l2⟩

/-- **Theorem 1 Parts (a)–(b) (Closed-loop DRE spectral bounds, boundedness, and local ISS)**:
under Assumptions 1–3 (`Q, S_0, R(t) ≻ 0`, uniform bounds on `Q, R^{-1}(t), S_0`, and bounded
true angular velocity `ω(t) = y_g(t) - \bar{b}_g - w(t)`), there exist `sMin, sMax, ρ, dBar > 0`
and a class-$\mathcal{K}$ function `β` such that whenever `‖\hat{x}(0) - x(0)‖ ≤ ρ` and
`‖\mathtt{col}(\nu(t), w(t))‖ ≤ dBar` for all `t ≥ 0`:
(a) `sMin I ⪯ S(t) ⪯ sMax I` holds uniformly for all `t ≥ 0` along the closed-loop trajectory;
(b) `\hat{x}(t)` remains uniformly bounded on `[0, ∞)` and
    `\limsup_{t → ∞} ‖\hat{q}(t) - q(t)‖ ≤ β(‖\mathtt{col}(\nu, w)‖_∞)` (in both `ℓ^∞` and `ℓ^2`).
-/
theorem theorem1_ekf_stability
    {lam q0 q1 rInvMin rInvMax s0Min s0Max ωTrueMax : ℝ}
    (hlam : 0 < lam) (hq0 : 0 < q0) (hq1 : q0 ≤ q1)
    (hrInvMin : 0 < rInvMin) (hrInvMax : rInvMin ≤ rInvMax)
    (hs0Min : 0 < s0Min) (hs0Max : s0Min ≤ s0Max) (hωTrue : 0 ≤ ωTrueMax)
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQsym : Q.IsSymm)
    (hQ_lo : ∀ u, q0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u))
    (hQ_hi : ∀ u, u ⬝ᵥ (Q *ᵥ u) ≤ q1 * (u ⬝ᵥ u)) :
    ∃ sMin > 0, ∃ sMax > 0, ∃ ρ > 0, ∃ dBar > 0, ∃ β : ℝ → ℝ, ODE.IsClassK β ∧
      ∀ {yg w : ℝ → Fin 3 → ℝ} {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
        {x xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {q1Meas : ℝ → Fin 4 → ℝ}
        {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ},
        ContinuousOn yg (Set.Ici 0) → ContinuousOn Rinv (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, rInvMin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Rinv t *ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ u : Fin 4 → ℝ, u ⬝ᵥ (Rinv t *ᵥ u) ≤ rInvMax * (u ⬝ᵥ u)) →
        (∀ t ∈ Set.Ici (0 : ℝ), (x t ∘ Sum.inr) ⬝ᵥ (x t ∘ Sum.inr) = 1) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          (yg t - x t ∘ Sum.inl - w t) ⬝ᵥ (yg t - x t ∘ Sum.inl - w t) ≤ ωTrueMax ^ 2) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x
          (Sum.elim (0 : Fin 3 → ℝ)
            (quatKinMat (x t ∘ Sum.inr) *ᵥ (yg t - x t ∘ Sum.inl - w t)))
          (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt xHat
          (ekfRhs (yg t) (q1Meas t) (S t)⁻¹ (Rinv t) (xHat t)) (Set.Ici 0) t) →
        IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) →
        (S 0).IsSymm →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, s0Min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S 0 *ᵥ v)) →
        (∀ v : Fin 3 ⊕ Fin 4 → ℝ, v ⬝ᵥ (S 0 *ᵥ v) ≤ s0Max * (v ⬝ᵥ v)) →
        ‖xHat 0 - x 0‖ ≤ ρ →
        (∀ t ∈ Set.Ici (0 : ℝ), ‖Sum.elim (q1Meas t - x t ∘ Sum.inr) (w t)‖ ≤ dBar) →
        let dInf : ℝ :=
          ⨆ s : {t : ℝ // 0 ≤ t}, ‖Sum.elim (q1Meas s.1 - x s.1 ∘ Sum.inr) (w s.1)‖
        (∀ t ∈ Set.Ici (0 : ℝ), IsMatBound (S t) sMin sMax) ∧
          (∃ M > 0, ∀ t ∈ Set.Ici (0 : ℝ), ‖xHat t‖ ≤ M) ∧
          Filter.limsup (fun t => ‖xHat t ∘ Sum.inr - x t ∘ Sum.inr‖) Filter.atTop ≤ β dInf ∧
          Filter.limsup
            (fun t => Real.sqrt ((xHat t ∘ Sum.inr - x t ∘ Sum.inr) ⬝ᵥ
              (xHat t ∘ Sum.inr - x t ∘ Sum.inr))) Filter.atTop ≤ β dInf := by
  obtain ⟨sMin, hsMin, sMax, hsMax, ρ, hρ, dBar, hdBar, _, _, _, β, hβ, hmain⟩ :=
    ekf_iss_of_target hlam hq0 hq1 hrInvMin hrInvMax hs0Min hs0Max hωTrue zero_lt_one
      hQsym hQ_lo hQ_hi
  refine ⟨sMin, hsMin, sMax, hsMax, ρ, hρ, dBar, hdBar, β, hβ, fun hyg hRinv hRsym hR_lo hR_hi
      hq_unit hω_bnd hx_deriv hxHat_deriv hS hS0sym hS0_lo hS0_hi hx0 hd_bnd => ?_⟩
  obtain ⟨h1, _, h3, h4, h5⟩ := hmain hyg hRinv hRsym hR_lo hR_hi hq_unit hω_bnd hx_deriv
    hxHat_deriv hS hS0sym hS0_lo hS0_hi hx0 hd_bnd
  exact ⟨h1, h3, h4, h5⟩

end

end Papers.arxiv_2302_06265

end
