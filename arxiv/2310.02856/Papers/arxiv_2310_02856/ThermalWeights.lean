module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ThermalFourier

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Davies Clamped Exponential Weights, Semigroup Continuity, and Analytic Helpers

This module provides the bounded Davies clamped exponential weights `F_R(μ)`, strong continuity of
`thermalSemigroup`, the clamped twisted discrete Laplacian `F_R(μ/2) Δ_lat F_R(-μ/2)` together with
its uniform `R`-independent operator norm bound and interior translation-invariance agreement, and
reusable Grönwall and hyperbolic analytic bounds shared across the thermal locality proofs of
`arXiv:2310.02856v1` (Appendix A).

## Main declarations

* **Semigroup continuity**: `continuous_thermalSemigroup`, `continuousOn_thermalSemigroup`.
* **Clamped coordinates and exponential multipliers**: `clampInt`, `clampInt_apply`,
  `clampInt_bounds`, `abs_clampInt_le`, `abs_clampInt_le_abs`, `clampInt_eq_of_natAbs_le`,
  `abs_clampInt_sub_clampInt_le`, `clamped_exp_lower`, `clamped_exp_upper`, `clampedExpWeight`,
  `clampedExpWeight_apply`, `clampedExpWeight_lpKet`, `isSelfAdjoint_clampedExpWeight`,
  `adjoint_clampedExpWeight`, `clampedExpWeight_comp`, `clampedExpWeight_zero_right`,
  `clampedExpWeight_apply_neg`, `norm_coord_le_norm`, `norm_sq_clampedExpWeight_half_lpKet`,
  `exp_mul_norm_sq_inner_lpKet_le_clampedExpWeight`.
* **Clamped twisted Laplacian**: `clampedTwistedLaplacian`, `clampedTwistedLaplacian_apply`,
  `adjoint_clampedTwistedLaplacian`, `clampedTwistedLaplacian_pow_eq`,
  `norm_clampedTwistedLaplacian_le`, `clampedTwistedLaplacian_pow_agree_interior`.
* **Shared analytic and matrix-element helpers**: `le_zero_at_of_hasDerivAt_nonpos`,
  `gronwall_linear_inhomog`, `cosh_sub_one_nonneg`, `cosh_mono_nonneg`, `cosh_le_cosh_of_abs_le`,
  `sinh_le_cosh_mul`, `cosh_sub_one_le_sq`, `norm_op_pow_le`,
  `norm_inner_thermalSemigroup_lpKet_symm`, `thermalSemigroup_matrixElement_sq_abs_of_ordered`.

## Source correspondence

Supports Appendix A (lines 665–762) of `main.tex`
(`arXiv:2310.02856v1`).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Continuity of `thermalSemigroup` and Davies Clamped Exponential Weights -/

section ClampedWeightsAndContinuity

/-- Strong continuity of `s ↦ thermalSemigroup H hH s φ` on `ℝ` for any self-adjoint operator `H`
and state `φ`. -/
theorem continuous_thermalSemigroup {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℋ) :
    Continuous (fun s : ℝ ↦ thermalSemigroup H hH s φ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt]
  simp only [thermalSemigroup_def]
  set P := H.realSpectralPVM hH
  refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ?_ ?_ φ
  · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun t ↦ ?_
    rw [expNegClampedBBF_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right s 0, le_max_right t 0])
  · refine Eventually.of_forall fun t ↦ ?_
    simp only [expNegClampedBBF_apply]
    have hcont : Continuous (fun s : ℝ ↦ ((Real.exp (-max s 0 * max t 0) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_id.max continuous_const).neg).mul continuous_const))
    exact hcont.tendsto s₀

/-- Strong continuity of `s ↦ thermalSemigroup H hH s φ` on `[0, ∞)`. -/
theorem continuousOn_thermalSemigroup {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (φ : ℋ) :
    ContinuousOn (fun s : ℝ ↦ thermalSemigroup H hH s φ) (Set.Ici 0) :=
  (continuous_thermalSemigroup H hH φ).continuousOn

/-- Symmetric cutoff `clampInt R k = max (-R) (min R k)` clamping `k : ℤ` to `[-R, R]`. -/
def clampInt (R : ℕ) (k : ℤ) : ℝ :=
  max (-(R : ℝ)) (min (R : ℝ) (k : ℝ))

/-- Pointwise unfolding of `clampInt`. -/
@[simp]
theorem clampInt_apply (R : ℕ) (k : ℤ) :
    clampInt R k = max (-(R : ℝ)) (min (R : ℝ) (k : ℝ)) := by
  rfl

/-- Two-sided cutoff bounds `-(R : ℝ) ≤ clampInt R k ≤ (R : ℝ)`. -/
theorem clampInt_bounds (R : ℕ) (k : ℤ) :
    -(R : ℝ) ≤ clampInt R k ∧ clampInt R k ≤ (R : ℝ) := by
  rw [clampInt_apply]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith [Nat.cast_nonneg (α := ℝ) R]

/-- Absolute bound `|clampInt R k| ≤ R`. -/
theorem abs_clampInt_le (R : ℕ) (k : ℤ) : |clampInt R k| ≤ (R : ℝ) :=
  abs_le.mpr (clampInt_bounds R k)

/-- Monotonicity `|clampInt R k| ≤ |k|`. -/
theorem abs_clampInt_le_abs (R : ℕ) (k : ℤ) : |clampInt R k| ≤ |(k : ℝ)| := by
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  rw [clampInt_apply]
  rcases le_total (R : ℝ) (k : ℝ) with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hR, abs_of_nonneg (by linarith)]
    exact h1
  · rw [min_eq_right h1]
    rcases le_total (-(R : ℝ)) (k : ℝ) with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]
      linarith

/-- Inside `[-R, R]`, `clampInt R k` agrees identically with `(k : ℝ)`. -/
theorem clampInt_eq_of_natAbs_le {R : ℕ} {k : ℤ} (hk : k.natAbs ≤ R) :
    clampInt R k = (k : ℝ) := by
  have habs : |(k : ℝ)| ≤ (R : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hk
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  rw [clampInt_apply, min_eq_right h2, max_eq_right h1]

/-- Lipschitz contraction `|clampInt R k - clampInt R m| ≤ |k - m|` of the symmetric cutoff. -/
theorem abs_clampInt_sub_clampInt_le (R : ℕ) (k m : ℤ) :
    |clampInt R k - clampInt R m| ≤ |(k - m : ℝ)| := by
  rw [clampInt_apply, clampInt_apply, abs_le]
  set a : ℝ := -(R : ℝ)
  set b : ℝ := (R : ℝ)
  set x : ℝ := (k : ℝ)
  set y : ℝ := (m : ℝ)
  have hd : |(k - m : ℝ)| = |x - y| := by rfl
  rw [hd]
  have hxy := le_abs_self (x - y)
  have hyx := neg_le_abs (x - y)
  constructor <;>
    rcases le_total b x with hbx | hbx <;>
    rcases le_total b y with hby | hby <;>
    simp only [min_eq_left, min_eq_right, hbx, hby] <;>
    rcases le_total a b with hab | hab <;>
    rcases le_total a x with hax | hax <;>
    rcases le_total a y with hay | hay <;>
    simp only [max_eq_left, max_eq_right, hab, hax, hay] <;>
    linarith

/-- Uniform positive lower bound `exp(-|μ| R) ≤ exp(μ clampInt R k)`. -/
theorem clamped_exp_lower (R : ℕ) (μ : ℝ) (k : ℤ) :
    Real.exp (-|μ| * (R : ℝ)) ≤ Real.exp (μ * clampInt R k) := by
  apply Real.exp_le_exp.mpr
  have h1 : |μ * clampInt R k| ≤ |μ| * (R : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_clampInt_le R k) (abs_nonneg μ)
  linarith [(abs_le.mp h1).1]

/-- Uniform upper bound `exp(μ clampInt R k) ≤ exp(|μ| R)`. -/
theorem clamped_exp_upper (R : ℕ) (μ : ℝ) (k : ℤ) :
    Real.exp (μ * clampInt R k) ≤ Real.exp (|μ| * (R : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have h1 : |μ * clampInt R k| ≤ |μ| * (R : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_clampInt_le R k) (abs_nonneg μ)
  exact (le_abs_self _).trans h1

/-- Bounded Davies clamped exponential weight `F_R(μ) = ∑_k e^{μ clamp_R(k)} |k⟩⟨k|` on `ℓ²(ℤ)`. -/
def clampedExpWeight (R : ℕ) (μ : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpBoundedDiag (fun k : ℤ ↦ Real.exp (μ * clampInt R k)) (Real.exp_nonneg _)
    (clamped_exp_lower R μ) (clamped_exp_upper R μ)

/-- Pointwise coordinate formula `(clampedExpWeight R μ ψ) k = e^{μ clamp_R(k)} ψ k`. -/
@[simp]
theorem clampedExpWeight_apply (R : ℕ) (μ : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    clampedExpWeight R μ ψ k = ((Real.exp (μ * clampInt R k) : ℝ) : ℂ) * ψ k := by
  simp [clampedExpWeight]

/-- Action of `clampedExpWeight R μ` on a basis ket `lpKet ℤ n`. -/
theorem clampedExpWeight_lpKet (R : ℕ) (μ : ℝ) (n : ℤ) :
    clampedExpWeight R μ (lpKet ℤ n) = ((Real.exp (μ * clampInt R n) : ℝ) : ℂ) • lpKet ℤ n :=
  lpBoundedDiag_lpKet _ _ _ _ n

/-- `clampedExpWeight R μ` is self-adjoint on `ℓ²(ℤ)`. -/
@[simp]
theorem isSelfAdjoint_clampedExpWeight (R : ℕ) (μ : ℝ) :
    IsSelfAdjoint (clampedExpWeight R μ) :=
  isSelfAdjoint_lpBoundedDiag _ _ _ _

/-- The Hilbert-space adjoint of `clampedExpWeight R μ` is itself. -/
@[simp]
theorem adjoint_clampedExpWeight (R : ℕ) (μ : ℝ) :
    ContinuousLinearMap.adjoint (clampedExpWeight R μ) = clampedExpWeight R μ :=
  adjoint_lpBoundedDiag _ _ _ _

/-- Multiplicative group law `clampedExpWeight R μ₁ ∘ clampedExpWeight R μ₂ =
clampedExpWeight R (μ₁ + μ₂)`. -/
theorem clampedExpWeight_comp (R : ℕ) (μ₁ μ₂ : ℝ) :
    (clampedExpWeight R μ₁).comp (clampedExpWeight R μ₂) = clampedExpWeight R (μ₁ + μ₂) := by
  ext ψ k
  simp only [ContinuousLinearMap.comp_apply, clampedExpWeight_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [add_mul]

/-- At `μ = 0`, `clampedExpWeight R 0` is the identity operator on `ℓ²(ℤ)`. -/
@[simp]
theorem clampedExpWeight_zero_right (R : ℕ) :
    clampedExpWeight R 0 = ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := by
  ext ψ k
  simp [clampedExpWeight_apply]

/-- Inverse relation `clampedExpWeight R (-μ) (clampedExpWeight R μ ψ) = ψ`. -/
theorem clampedExpWeight_apply_neg (R : ℕ) (μ : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    clampedExpWeight R (-μ) (clampedExpWeight R μ ψ) = ψ := by
  have h := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T ψ)
    (clampedExpWeight_comp R (-μ) μ)
  simpa [neg_add_cancel] using h

/-- `clampedExpWeight R μ` preserves the domain of any real diagonal operator `lpRealDiag g`. -/
theorem clampedExpWeight_mem_lpRealDiag_domain (g : ℤ → ℝ) (R : ℕ) (μ : ℝ)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ (lpRealDiag g).domain) :
    clampedExpWeight R μ ψ ∈ (lpRealDiag g).domain :=
  lpBoundedDiag_mem_lpRealDiag_domain g _ (Real.exp_nonneg _)
    (clamped_exp_lower R μ) (clamped_exp_upper R μ) hψ

/-- `clampedExpWeight R μ` commutes with `lpRealDiag g` on `(lpRealDiag g).domain`. -/
theorem lpRealDiag_clampedExpWeight_eq (g : ℤ → ℝ) (R : ℕ) (μ : ℝ)
    (ψ : (lpRealDiag g).domain) :
    clampedExpWeight R μ (lpRealDiag g ψ) =
      lpRealDiag g ⟨clampedExpWeight R μ ψ.1,
        clampedExpWeight_mem_lpRealDiag_domain g R μ ψ.2⟩ :=
  (lpRealDiag_lpBoundedDiag_eq g _ (Real.exp_nonneg _)
    (clamped_exp_lower R μ) (clamped_exp_upper R μ) ψ).symm

/-- Coordinate-norm domination `‖ψ k‖ ≤ ‖ψ‖` in `ℓ²(ℤ)`. -/
theorem norm_coord_le_norm (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    ‖ψ k‖ ≤ ‖ψ‖ := by
  rw [← inner_lpKet_left k ψ]
  exact (norm_inner_le_norm (lpKet ℤ k) ψ).trans_eq (by rw [norm_lpKet, one_mul])

/-- Norm squared of `clampedExpWeight R (μ / 2)` on `|q⟩` when `q.natAbs ≤ R`. -/
theorem norm_sq_clampedExpWeight_half_lpKet {R : ℕ} {q : ℤ} (hq : q.natAbs ≤ R) (μ : ℝ) :
    ‖clampedExpWeight R (μ / 2) (lpKet ℤ q)‖ ^ 2 = Real.exp (μ * (q : ℝ)) := by
  rw [clampedExpWeight_lpKet, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_lpKet, mul_one, ← Real.exp_nat_mul,
    clampInt_eq_of_natAbs_le hq]
  congr 1; push_cast; ring

/-- Weighted `ℓ²` norm dominates the exponentially weighted site probability at `p` when
`p.natAbs ≤ R`. -/
theorem exp_mul_norm_sq_inner_lpKet_le_clampedExpWeight {R : ℕ} {p : ℤ} (hp : p.natAbs ≤ R)
    (μ : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Real.exp (μ * (p : ℝ)) * ‖⟪lpKet ℤ p, ψ⟫_ℂ‖ ^ 2 ≤
      ‖clampedExpWeight R (μ / 2) ψ‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_coord_le_norm (clampedExpWeight R (μ / 2) ψ) p) 2
  rw [clampedExpWeight_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul,
    clampInt_eq_of_natAbs_le hp, ← inner_lpKet_left p] at h1
  have h2 : (2 : ℕ) * (μ / 2 * (p : ℝ)) = μ * (p : ℝ) := by push_cast; ring
  rwa [h2] at h1

/-- Clamped twisted discrete Laplacian `F_R(μ/2) Δ_lat F_R(-μ/2)` on `ℓ²(ℤ)`. -/
def clampedTwistedLaplacian (R : ℕ) (μ : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (clampedExpWeight R (μ / 2)).comp (latticeLaplacian.comp (clampedExpWeight R (-μ / 2)))

/-- Pointwise coordinate formula for `clampedTwistedLaplacian R μ`. -/
@[simp]
theorem clampedTwistedLaplacian_apply (R : ℕ) (μ : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    clampedTwistedLaplacian R μ ψ k =
      2 * ψ k -
        ((Real.exp ((μ / 2) * (clampInt R k - clampInt R (k + 1))) : ℝ) : ℂ) * ψ (k + 1) -
        ((Real.exp ((μ / 2) * (clampInt R k - clampInt R (k - 1))) : ℝ) : ℂ) * ψ (k - 1) := by
  change clampedExpWeight R (μ / 2) (latticeLaplacian (clampedExpWeight R (-μ / 2) ψ)) k = _
  rw [clampedExpWeight_apply, latticeLaplacian_apply, clampedExpWeight_apply,
    clampedExpWeight_apply, clampedExpWeight_apply]
  have h0 : ((Real.exp (μ / 2 * clampInt R k) : ℝ) : ℂ) *
      (2 * (((Real.exp (-μ / 2 * clampInt R k) : ℝ) : ℂ) * ψ k)) = 2 * ψ k := by
    calc ((Real.exp (μ / 2 * clampInt R k) : ℝ) : ℂ) *
            (2 * (((Real.exp (-μ / 2 * clampInt R k) : ℝ) : ℂ) * ψ k))
        = 2 * (((Real.exp (μ / 2 * clampInt R k) *
            Real.exp (-μ / 2 * clampInt R k) : ℝ) : ℂ) * ψ k) := by push_cast; ring
      _ = 2 * ψ k := by
          rw [← Real.exp_add, show μ / 2 * clampInt R k + -μ / 2 * clampInt R k = 0 by ring,
            Real.exp_zero, Complex.ofReal_one, one_mul]
  have hstep (m : ℤ) :
      ((Real.exp (μ / 2 * clampInt R k) : ℝ) : ℂ) *
          (((Real.exp (-μ / 2 * clampInt R m) : ℝ) : ℂ) * ψ m) =
        ((Real.exp ((μ / 2) * (clampInt R k - clampInt R m)) : ℝ) : ℂ) * ψ m := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    rw [show -μ / 2 = -(μ / 2) by ring, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  linear_combination h0 - hstep (k + 1) - hstep (k - 1)

/-- Adjoint symmetry `(clampedTwistedLaplacian R μ)† = clampedTwistedLaplacian R (-μ)`. -/
@[simp]
theorem adjoint_clampedTwistedLaplacian (R : ℕ) (μ : ℝ) :
    ContinuousLinearMap.adjoint (clampedTwistedLaplacian R μ) =
      clampedTwistedLaplacian R (-μ) := by
  have hadj_lap : ContinuousLinearMap.adjoint latticeLaplacian = latticeLaplacian :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_latticeLaplacian
  simp only [clampedTwistedLaplacian, ContinuousLinearMap.adjoint_comp, adjoint_clampedExpWeight,
    hadj_lap, neg_neg, ContinuousLinearMap.comp_assoc, show -μ / 2 = -(μ / 2) by ring]

/-- Power conjugation identity
`F_R(μ/2) (Δ_lat ^ α) F_R(-μ/2) = (clampedTwistedLaplacian R μ) ^ α`. -/
theorem clampedTwistedLaplacian_pow_eq (R : ℕ) (μ : ℝ) (α : ℕ) :
    (clampedExpWeight R (μ / 2)).comp
        ((latticeLaplacian ^ α).comp (clampedExpWeight R (-μ / 2))) =
      clampedTwistedLaplacian R μ ^ α := by
  induction α with
  | zero =>
    have hcomp := clampedExpWeight_comp R (μ / 2) (-μ / 2)
    rw [show μ / 2 + -μ / 2 = 0 by ring, clampedExpWeight_zero_right] at hcomp
    ext ψ k
    simpa [pow_zero, ContinuousLinearMap.one_def] using
      congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T ψ k) hcomp
  | succ α ih =>
    have hcancel : (clampedExpWeight R (-μ / 2)).comp (clampedExpWeight R (μ / 2)) =
        ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := by
      rw [clampedExpWeight_comp, show -μ / 2 + μ / 2 = 0 by ring, clampedExpWeight_zero_right]
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← ih]
    ext ψ k
    simp only [clampedTwistedLaplacian, ContinuousLinearMap.comp_apply]
    have hc := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦
      T ((latticeLaplacian ^ α) (clampedExpWeight R (-μ / 2) ψ))) hcancel
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [hc]

/-- **Uniform `R`-independent operator norm bound**:
`‖clampedTwistedLaplacian R μ‖ ≤ 2 + 2 * exp(|μ| / 2)`. -/
theorem norm_clampedTwistedLaplacian_le (R : ℕ) (μ : ℝ) :
    ‖clampedTwistedLaplacian R μ‖ ≤ 2 + 2 * Real.exp (|μ| / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  have hd_step (s : ℤ) (hs : |(s : ℝ)| ≤ 1) (k : ℤ) :
      Real.exp ((μ / 2) * (clampInt R k - clampInt R (k + s))) ≤ Real.exp (|μ| / 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : |clampInt R k - clampInt R (k + s)| ≤ 1 := by
      refine (abs_clampInt_sub_clampInt_le R k (k + s)).trans ?_
      have hsub : ((k : ℝ) - ((k + s : ℤ) : ℝ)) = -(s : ℝ) := by push_cast; ring
      rwa [hsub, abs_neg]
    have h2 : |(μ / 2) * (clampInt R k - clampInt R (k + s))| ≤ |μ| / 2 := by
      rw [abs_mul, abs_div, abs_two]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
    exact (le_abs_self _).trans h2
  have hd_pos (k : ℤ) :
      Real.exp ((μ / 2) * (clampInt R k - clampInt R (k + 1))) ≤ Real.exp (|μ| / 2) :=
    hd_step 1 (by norm_num) k
  have hd_neg (k : ℤ) :
      Real.exp ((μ / 2) * (clampInt R k - clampInt R (k - 1))) ≤ Real.exp (|μ| / 2) := by
    simpa [sub_eq_add_neg] using hd_step (-1) (by norm_num) k
  let Dpos := lpBoundedDiag
    (fun k : ℤ ↦ Real.exp ((μ / 2) * (clampInt R k - clampInt R (k + 1))))
    le_rfl (fun _ ↦ Real.exp_nonneg _) hd_pos
  let Dneg := lpBoundedDiag
    (fun k : ℤ ↦ Real.exp ((μ / 2) * (clampInt R k - clampInt R (k - 1))))
    le_rfl (fun _ ↦ Real.exp_nonneg _) hd_neg
  have hdecomp : clampedTwistedLaplacian R μ ψ =
      (2 : ℂ) • ψ - Dpos (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ) -
        Dneg (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) ψ) := by
    ext k
    simp only [clampedTwistedLaplacian_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, Dpos, Dneg, lpBoundedDiag_apply, lpShiftEquiv_apply,
      Equiv.coe_addRight, ← sub_eq_add_neg]
  have hnorm_diag_shift (f : ℤ → ℝ) (hf_nn : ∀ k, 0 ≤ f k)
      (hf_ub : ∀ k, f k ≤ Real.exp (|μ| / 2)) (s : ℤ) :
      ‖lpBoundedDiag f le_rfl hf_nn hf_ub
          (lpShiftEquiv (Equiv.addRight s) ψ)‖ ≤ Real.exp (|μ| / 2) * ‖ψ‖ := by
    calc ‖lpBoundedDiag f le_rfl hf_nn hf_ub
            (lpShiftEquiv (Equiv.addRight s) ψ)‖
        ≤ ‖((Real.exp (|μ| / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight s) ψ‖ := by
          refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
          simp only [lpBoundedDiag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
            Real.norm_of_nonneg (hf_nn k)]
          exact mul_le_mul_of_nonneg_right (hf_ub k) (norm_nonneg _)
      _ = Real.exp (|μ| / 2) * ‖ψ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
            norm_lpShiftEquiv_apply]
  have hnorm_Dpos := hnorm_diag_shift _ (fun _ ↦ Real.exp_nonneg _) hd_pos 1
  have hnorm_Dneg := hnorm_diag_shift _ (fun _ ↦ Real.exp_nonneg _) hd_neg (-1)
  rw [hdecomp]
  calc ‖(2 : ℂ) • ψ - Dpos (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ) -
          Dneg (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) ψ)‖
      ≤ ‖(2 : ℂ) • ψ - Dpos (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ)‖ +
          ‖Dneg (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) ψ)‖ := norm_sub_le _ _
    _ ≤ ‖(2 : ℂ) • ψ‖ + ‖Dpos (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ)‖ +
          ‖Dneg (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) ψ)‖ := by
        linarith [norm_sub_le ((2 : ℂ) • ψ) (Dpos (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ))]
    _ ≤ 2 * ‖ψ‖ + Real.exp (|μ| / 2) * ‖ψ‖ + Real.exp (|μ| / 2) * ‖ψ‖ := by
        rw [norm_smul, Complex.norm_ofNat]
        linarith
    _ = (2 + 2 * Real.exp (|μ| / 2)) * ‖ψ‖ := by ring

/-- Interior translation-invariance agreement: on sites `k` with `k.natAbs + α ≤ R`,
`(clampedTwistedLaplacian R μ ^ α) ψ k = (twistedLaplacian μ ^ α) ψ k`. -/
theorem clampedTwistedLaplacian_pow_agree_interior (R : ℕ) (μ : ℝ) (α : ℕ)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) {k : ℤ} (hk : k.natAbs + α ≤ R) :
    (clampedTwistedLaplacian R μ ^ α) ψ k = (twistedLaplacian μ ^ α) ψ k := by
  induction α generalizing k with
  | zero => simp
  | succ α ih =>
    have hk0 : k.natAbs ≤ R := by omega
    have hk_p1 : (k + 1).natAbs ≤ R := by
      have := Int.natAbs_add_le k 1; omega
    have hk_m1 : (k - 1).natAbs ≤ R := by
      have : (k - 1).natAbs ≤ k.natAbs + 1 := by simpa using Int.natAbs_sub_le k 1
      omega
    have hc0 : clampInt R k = (k : ℝ) := clampInt_eq_of_natAbs_le hk0
    have hcp : clampInt R (k + 1) = ((k + 1 : ℤ) : ℝ) := clampInt_eq_of_natAbs_le hk_p1
    have hcm : clampInt R (k - 1) = ((k - 1 : ℤ) : ℝ) := clampInt_eq_of_natAbs_le hk_m1
    have ih0 : (clampedTwistedLaplacian R μ ^ α) ψ k = (twistedLaplacian μ ^ α) ψ k :=
      ih (by omega)
    have ihp : (clampedTwistedLaplacian R μ ^ α) ψ (k + 1) = (twistedLaplacian μ ^ α) ψ (k + 1) :=
      ih (by have := Int.natAbs_add_le k 1; omega)
    have ihm : (clampedTwistedLaplacian R μ ^ α) ψ (k - 1) = (twistedLaplacian μ ^ α) ψ (k - 1) :=
      ih (by have : (k - 1).natAbs ≤ k.natAbs + 1 := by simpa using Int.natAbs_sub_le k 1
             omega)
    have hd1 : (μ / 2) * (clampInt R k - clampInt R (k + 1)) = -μ / 2 := by
      rw [hc0, hcp]; push_cast; ring
    have hd2 : (μ / 2) * (clampInt R k - clampInt R (k - 1)) = μ / 2 := by
      rw [hc0, hcm]; push_cast; ring
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      clampedTwistedLaplacian_apply, twistedLaplacian_apply, hd1, hd2, ih0, ihp, ihm]

end ClampedWeightsAndContinuity

/-! ### 2. Shared Analytic, Grönwall, Hyperbolic, and Symmetry Helpers -/

section AnalyticHelpers

/-- Mean-value monotonicity on `[0, b]`: a continuous function with nonpositive derivative on
`(0, b)` satisfies `f b ≤ f 0`. -/
theorem le_zero_at_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hcont : ContinuousOn f (Set.Icc 0 b))
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Set.Ioo 0 b, f' t ≤ 0) :
    f b ≤ f 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hb_pos hcont hderiv
    have hc_le := hnonpos c hc
    have hmul : f' c * b = f b - f 0 := by
      rw [hslope, sub_zero, div_mul_cancel₀ _ hb_pos.ne']
    have hnp : f' c * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_le hb_pos.le
    linarith

/-- Inhomogeneous linear Grönwall inequality on `[0, b]`: if `0 ≤ B`, `0 ≤ ε`, and
`g' t ≤ B * g t + ε` on `(0, b)`, then `exp(-B * b) * g b ≤ g 0 + ε * b`. -/
theorem gronwall_linear_inhomog {g g' : ℝ → ℝ} {B ε b : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (hcont : ContinuousOn g (Set.Icc 0 b))
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Set.Ioo 0 b, g' t ≤ B * g t + ε) :
    Real.exp (-B * b) * g b ≤ g 0 + ε * b := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-B * t) * g t - ε * t
  let f' : ℝ → ℝ := fun t ↦
    (-B * Real.exp (-B * t)) * g t + Real.exp (-B * t) * g' t - ε
  have hcont_f : ContinuousOn f (Set.Icc 0 b) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont).sub
      (continuous_const.mul continuous_id).continuousOn
  have hderiv_f : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f (f' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-B * u)) (-B * Real.exp (-B * t)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ -B * u) (-B) t := by
        simpa using (hasDerivAt_id t).const_mul (-B)
      exact hd.exp.congr_deriv (by ring)
    have hlin : HasDerivAt (fun u : ℝ ↦ ε * u) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    exact (hexp.mul (hderiv t ht)).sub hlin
  have hnonpos : ∀ t ∈ Set.Ioo 0 b, f' t ≤ 0 := by
    intro t ht
    dsimp only [f']
    have hexp_le : Real.exp (-B * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hexp_pos : 0 < Real.exp (-B * t) := Real.exp_pos _
    have hgt := hineq t ht
    nlinarith
  have hle := le_zero_at_of_hasDerivAt_nonpos hb hcont_f hderiv_f hnonpos
  dsimp only [f] at hle
  rw [mul_zero, Real.exp_zero, one_mul, mul_zero, sub_zero] at hle
  linarith

/-- Hyperbolic cosine lower bound `0 ≤ Real.cosh x - 1`. -/
theorem cosh_sub_one_nonneg (x : ℝ) : 0 ≤ Real.cosh x - 1 := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have hp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq]
  nlinarith [sq_nonneg (Real.exp x - 1)]

/-- Monotonicity of `Real.cosh` on `[0, ∞)`. -/
theorem cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  have hb : 0 ≤ b := ha.trans hab
  have he_a : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have he_inv : Real.exp (-a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod_a : Real.exp a * Real.exp (-a - b) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod_b : Real.exp b * Real.exp (-a - b) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiff : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-a - b)) :=
    mul_nonneg (sub_nonneg.mpr he_a) (sub_nonneg.mpr he_inv)
  rw [Real.cosh_eq, Real.cosh_eq]
  nlinarith

/-- Comparison `Real.cosh a ≤ Real.cosh b` from `|a| ≤ |b|`. -/
theorem cosh_le_cosh_of_abs_le {a b : ℝ} (hab : |a| ≤ |b|) :
    Real.cosh a ≤ Real.cosh b := by
  rw [← Real.cosh_abs a, ← Real.cosh_abs b]
  exact cosh_mono_nonneg (abs_nonneg a) hab

/-- Linear-in-`u` upper bound `Real.sinh u ≤ Real.cosh U * u` for `0 ≤ u ≤ U`. -/
theorem sinh_le_cosh_mul {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    Real.sinh u ≤ Real.cosh U * u := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t - Real.cosh U * t
  let f' : ℝ → ℝ := fun t ↦ Real.cosh t - Real.cosh U
  have hcont : ContinuousOn f (Set.Icc 0 u) :=
    (Real.continuous_sinh.sub (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt f (f' t) t := fun t _ ↦
    (Real.hasDerivAt_sinh t).sub (by simpa using (hasDerivAt_id t).const_mul (Real.cosh U))
  have hnp : ∀ t ∈ Set.Ioo 0 u, f' t ≤ 0 := fun t ht ↦
    sub_nonpos.mpr (cosh_mono_nonneg ht.1.le (ht.2.le.trans huU))
  have hle := le_zero_at_of_hasDerivAt_nonpos hu hcont hderiv hnp
  dsimp only [f] at hle
  rw [Real.sinh_zero, mul_zero, sub_zero] at hle
  linarith

/-- Quadratic upper bound `Real.cosh u - 1 ≤ (Real.cosh U / 2) * u ^ 2` for `|u| ≤ U`. -/
theorem cosh_sub_one_le_sq {u U : ℝ} (hu : |u| ≤ U) :
    Real.cosh u - 1 ≤ (Real.cosh U / 2) * u ^ 2 := by
  rw [← Real.cosh_abs u, ← sq_abs u]
  let f : ℝ → ℝ := fun t ↦ (Real.cosh t - 1) - (Real.cosh U / 2) * t ^ 2
  let f' : ℝ → ℝ := fun t ↦ Real.sinh t - Real.cosh U * t
  have hcont : ContinuousOn f (Set.Icc 0 |u|) :=
    ((Real.continuous_cosh.sub continuous_const).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 |u|, HasDerivAt f (f' t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cosh t).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.cosh U / 2) * x ^ 2) (Real.cosh U * t) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hp.const_mul (Real.cosh U / 2)).congr_deriv (by ring)
    exact h1.sub h2
  have hnp : ∀ t ∈ Set.Ioo 0 |u|, f' t ≤ 0 := fun t ht ↦
    sub_nonpos.mpr (sinh_le_cosh_mul ht.1.le (ht.2.le.trans hu))
  have hle := le_zero_at_of_hasDerivAt_nonpos (abs_nonneg u) hcont hderiv hnp
  dsimp only [f] at hle
  rw [Real.cosh_zero, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hle
  linarith

/-- Submultiplicativity of operator norm on powers `‖A ^ n‖ ≤ ‖A‖ ^ n` in `ℓ²(ℤ)`. -/
theorem norm_op_pow_le {A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2} (n : ℕ) :
    ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero =>
    have h1 : ‖(1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_apply_eq_self, one_mul]
    simpa [pow_zero] using h1
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le A (A ^ n)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

/-- Symmetry of transition amplitudes `‖⟪|n⟩, e^{-β H} |m⟩⟫‖ = ‖⟪|m⟩, e^{-β H} |n⟩⟫‖`
for any self-adjoint operator `H` on `ℓ²(ι)`. -/
theorem norm_inner_thermalSemigroup_lpKet_symm {ι : Type*}
    {H : lp (fun _ : ι ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) (β : ℝ) (n m : ι) :
    ‖⟪lpKet ι n, thermalSemigroup H hH β (lpKet ι m)⟫_ℂ‖ =
      ‖⟪lpKet ι m, thermalSemigroup H hH β (lpKet ι n)⟫_ℂ‖ := by
  have hadj : ContinuousLinearMap.adjoint (thermalSemigroup H hH β) =
      thermalSemigroup H hH β :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_thermalSemigroup H hH β)
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← inner_conj_symm (lpKet ι m),
    RCLike.norm_conj]

/-- Symmetrizes an ordered off-diagonal bound `exp(C - μ (p - q))` to `exp(C - μ |n - m|)` for a
self-adjoint thermal semigroup on `ℓ²(ℤ)`. -/
theorem thermalSemigroup_matrixElement_sq_abs_of_ordered
    {H : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hH : IsSelfAdjoint H) {β C μ : ℝ}
    (hmain : ∀ p q : ℤ,
      ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤
        Real.exp (C - μ * ((p : ℝ) - (q : ℝ))))
    (n m : ℤ) :
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
      Real.exp (C - μ * |(n - m : ℝ)|) := by
  rcases le_total m n with hmn | hnm
  · have habs : |(n - m : ℝ)| = (n : ℝ) - (m : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hmn)
      simpa [Int.cast_sub] using abs_of_nonneg this
    rw [habs]
    exact hmain n m
  · have habs : |(n - m : ℝ)| = (m : ℝ) - (n : ℝ) := by
      have : (n : ℝ) - (m : ℝ) ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr hnm)
      calc |(n - m : ℝ)| = |(n : ℝ) - (m : ℝ)| := rfl
        _ = -((n : ℝ) - (m : ℝ)) := abs_of_nonpos this
        _ = (m : ℝ) - (n : ℝ) := by ring
    rw [norm_inner_thermalSemigroup_lpKet_symm hH β n m, habs]
    exact hmain m n

end AnalyticHelpers

end Papers.arxiv_2310_02856
end
