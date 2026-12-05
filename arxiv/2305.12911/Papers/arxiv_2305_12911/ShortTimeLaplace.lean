module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2305_12911.Problem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Time Laplace-Domain Approximations and Boundary Kernels

Formalization under standard Lean axioms of Section 5 of Kwassi Anani's
paper on short-time analytical approximations of operational solutions to bounded-interval
reaction--diffusion problems.

## Main declarations

* `Papers.arxiv_2305_12911.chi`, `Papers.arxiv_2305_12911.gammaKernel`,
  `Papers.arxiv_2305_12911.realLaplaceTransform_gammaKernel`: exponential Laplace kernel
  $\chi(\eta, p)$, time-domain kernel $\Gamma(t)$, exact Laplace transform identity, and
  super-polynomial decay at $p \to +\infty$ and $t \to 0^+$.
* `Papers.arxiv_2305_12911.reducedSystemMatrix`,
  `Papers.arxiv_2305_12911.det_reducedSystemMatrix`,
  `Papers.arxiv_2305_12911.laplaceInteriorApprox`,
  `Papers.arxiv_2305_12911.laplaceInteriorApprox_isLittleO`: reduced $4 \times 4$ system
  matrix $\mathcal{S}^a$, determinant formulas, nonvanishing criteria, and super-polynomial
  interior asymptotic expansion $U^a(x, p) = R(x, p) + o(p^{-n})$.
* `Papers.arxiv_2305_12911.laplaceKernelU1L1` through
  `Papers.arxiv_2305_12911.laplaceKernelUxL2`,
  `Papers.arxiv_2305_12911.timeKernelU1L1` through
  `Papers.arxiv_2305_12911.timeKernelUxL2`: all ten Laplace-domain boundary kernels, their
  explicit time-domain inverses, and exact `realLaplaceTransform` identities.

Rational multiplier $O(p^{-2})$ / $O(p^{-5/2})$ bounds, reduced-system solution identities, and
Cases 1--4 boundary approximations are formalized in
`Papers/arxiv_2305_12911/ShortTimeBoundaryApprox.lean`.

## Source correspondence

* Compiled `template.tex`, Section 5 (`\label{sec:5}`,
  eqs. 40--42 and Cases 1--4), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Section 1: Exponential Kernel $\chi(\eta, p)$ and Inverse Transform $\Gamma(t)$ -/

/-- Laplace-domain exponential attenuation kernel
$\chi(\eta, p) = \exp(-\eta \sqrt{b + p} / a)$. -/
def chi (a b eta p : ℝ) : ℝ := Real.exp (-eta * Real.sqrt (b + p) / a)

/-- Unfolding lemma for `chi`. -/
theorem chi_def (a b eta p : ℝ) :
    chi a b eta p = Real.exp (-eta * Real.sqrt (b + p) / a) := rfl

@[simp] theorem chi_zero_eta (a b p : ℝ) : chi a b 0 p = 1 := by simp [chi_def]
@[simp] theorem chi_zero_a (b eta p : ℝ) : chi 0 b eta p = 1 := by simp [chi_def]
theorem chi_pos (a b eta p : ℝ) : 0 < chi a b eta p := Real.exp_pos _

/-- Time-domain inverse Laplace kernel
$\Gamma(t) = \frac{1}{2} \frac{\eta \exp(-b t - \eta^2 / (4 a^2 t))}{a \sqrt{\pi} t^{3/2}}$
for `chi a b eta`. -/
def gammaKernel (a b eta t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (eta * Real.exp (-b * t - eta ^ 2 / (4 * a ^ 2 * t))) /
    (a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))

/-- Unfolding lemma for `gammaKernel`. -/
theorem gammaKernel_def (a b eta t : ℝ) :
    gammaKernel a b eta t = (1 / 2 : ℝ) * (eta * Real.exp (-b * t - eta ^ 2 / (4 * a ^ 2 * t))) /
      (a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ)) := rfl

/-- Exact algebraic relation `gammaKernel a b eta t = 2 * heatDoubleLayerKernel a b eta t`. -/
theorem gammaKernel_eq_two_mul_heatDoubleLayerKernel (a b eta t : ℝ) :
    gammaKernel a b eta t = 2 * LaplaceTransform.heatDoubleLayerKernel a b eta t := by
  rw [gammaKernel_def, LaplaceTransform.heatDoubleLayerKernel_def]; ring

@[simp] theorem gammaKernel_zero_a (b eta t : ℝ) :
    gammaKernel 0 b eta t = 0 := by simp [gammaKernel_eq_two_mul_heatDoubleLayerKernel]
@[simp] theorem gammaKernel_zero_eta (a b t : ℝ) :
    gammaKernel a b 0 t = 0 := by simp [gammaKernel_eq_two_mul_heatDoubleLayerKernel]
@[simp] theorem gammaKernel_of_nonpos (a b eta : ℝ) {t : ℝ} (ht : t ≤ 0) :
    gammaKernel a b eta t = 0 := by simp [gammaKernel_eq_two_mul_heatDoubleLayerKernel, ht]
theorem gammaKernel_zero_t (a b eta : ℝ) :
    gammaKernel a b eta 0 = 0 := gammaKernel_of_nonpos a b eta le_rfl

/-- Exponential-damped $L^1(0, \infty)$ integrability of `gammaKernel a b eta` when `a > 0`,
`eta > 0`, and `0 ≤ b + p`. -/
theorem integrableOn_exp_neg_mul_gammaKernel {a b eta p : ℝ} (ha : 0 < a) (heta : 0 < eta)
    (hbp : 0 ≤ b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * gammaKernel a b eta t) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((LaplaceTransform.integrableOn_exp_neg_mul_heatDoubleLayerKernel ha heta hbp).const_mul 2)
    (fun t _ ↦ by rw [gammaKernel_eq_two_mul_heatDoubleLayerKernel]; ring) measurableSet_Ioi

/-- Exact unilateral real Laplace transform of `gammaKernel a b eta`:
$\mathcal{L}_{\mathbb{R}}\{\Gamma\}(p) = \chi(\eta, p)$ for `a > 0`, `eta > 0`, and
`0 ≤ b + p`. -/
theorem realLaplaceTransform_gammaKernel {a b eta p : ℝ} (ha : 0 < a) (heta : 0 < eta)
    (hbp : 0 ≤ b + p) :
    LaplaceTransform.realLaplaceTransform (gammaKernel a b eta) p = chi a b eta p := by
  have hcongr : EqOn (gammaKernel a b eta)
      (fun t : ℝ ↦ 2 * LaplaceTransform.heatDoubleLayerKernel a b eta t) (Ioi 0) :=
    fun t _ ↦ gammaKernel_eq_two_mul_heatDoubleLayerKernel a b eta t
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr p,
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_heatDoubleLayerKernel ha heta hbp, chi_def]; ring

/-- Super-polynomial decay of $p \mapsto \chi(\eta, p)$ relative to $p^{-n}$ as $p \to +\infty$
for every `n : ℕ`. -/
theorem isLittleO_chi_atTop {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta) (n : ℕ) :
    (fun p : ℝ ↦ chi a b eta p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  simpa only [chi_def] using LaplaceTransform.isLittleO_exp_neg_sqrt_atTop ha heta n

/-- Limit $\lim_{p \to +\infty} p^n \chi(\eta, p) = 0$ for every `n : ℕ`. -/
theorem tendsto_pow_mul_chi_atTop {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta) (n : ℕ) :
    Tendsto (fun p : ℝ ↦ p ^ n * chi a b eta p) atTop (𝓝 0) := by
  refine (isLittleO_chi_atTop (b := b) ha heta n).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_ne : p ≠ 0 := by linarith
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]

/-- Super-polynomial right-hand vanishing of `gammaKernel a b eta` relative to $t^n$ as
$t \to 0^+$ for every `n : ℕ`. -/
theorem isLittleO_gammaKernel_nhdsGT {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta) (n : ℕ) :
    gammaKernel a b eta =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
  have h_eq : gammaKernel a b eta =
      fun t : ℝ ↦ 2 * LaplaceTransform.heatDoubleLayerKernel a b eta t :=
    funext fun t ↦ gammaKernel_eq_two_mul_heatDoubleLayerKernel a b eta t
  rw [h_eq]
  exact (LaplaceTransform.isLittleO_heatDoubleLayerKernel_nhdsGT ha heta n).const_mul_left 2

/-- Limit $\lim_{t \to 0^+} \Gamma(t) / t^n = 0$ for every `n : ℕ`. -/
theorem tendsto_gammaKernel_div_pow_nhdsGT {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ gammaKernel a b eta t / t ^ n) (𝓝[>] 0) (𝓝 0) :=
  (isLittleO_gammaKernel_nhdsGT ha heta n).tendsto_div_nhds_zero

/-! ### Section 2: Reduced $4 \times 4$ System Matrix $\mathcal{S}^a$ and Interior Expansion -/

/-- Reduced $4 \times 4$ Laplace-domain boundary system matrix $\mathcal{S}^a(p)$ obtained by
neglecting exponentially small boundary-coupling terms $\chi(l_2 - l_1, p)$ as $p \to +\infty$. -/
def reducedSystemMatrix (P : ReactionDiffusionParams) (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![P.α₁, P.β₁, 0, 0],
    ![0, 0, P.α₂, P.β₂],
    ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)), 0, 0],
    ![0, 0, 1 / 2, -P.a / (2 * Real.sqrt (P.b + p))]]

/-- Unfolding lemma for `reducedSystemMatrix`. -/
theorem reducedSystemMatrix_def (P : ReactionDiffusionParams) (p : ℝ) :
    reducedSystemMatrix P p =
      ![![P.α₁, P.β₁, 0, 0], ![0, 0, P.α₂, P.β₂],
        ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)), 0, 0],
        ![0, 0, 1 / 2, -P.a / (2 * Real.sqrt (P.b + p))]] := rfl

@[simp] theorem reducedSystemMatrix_apply (P : ReactionDiffusionParams) (p : ℝ) (i j : Fin 4) :
    reducedSystemMatrix P p i j =
      (![![P.α₁, P.β₁, 0, 0], ![0, 0, P.α₂, P.β₂],
        ![1 / 2, P.a / (2 * Real.sqrt (P.b + p)), 0, 0],
        ![0, 0, 1 / 2, -P.a / (2 * Real.sqrt (P.b + p))]] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

@[simp] theorem reducedSystemMatrix_mulVec (P : ReactionDiffusionParams) (p : ℝ) (x : Fin 4 → ℝ) :
    Matrix.mulVec (reducedSystemMatrix P p) x =
      ![P.α₁ * x 0 + P.β₁ * x 1, P.α₂ * x 2 + P.β₂ * x 3,
        (1 / 2 : ℝ) * x 0 + (P.a / (2 * Real.sqrt (P.b + p))) * x 1,
        (1 / 2 : ℝ) * x 2 - (P.a / (2 * Real.sqrt (P.b + p))) * x 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Factored determinant formula for the reduced $4 \times 4$ system matrix $\mathcal{S}^a(p)$. -/
theorem det_reducedSystemMatrix (P : ReactionDiffusionParams) (p : ℝ) :
    Matrix.det (reducedSystemMatrix P p) =
      -((P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ - (1 / 2 : ℝ) * P.β₁) *
        ((-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ - (1 / 2 : ℝ) * P.β₂) := by
  simp_rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.submatrix, Fin.succAbove]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Simplified rational determinant formula for $\mathcal{S}^a(p)$ when `0 < P.b + p`. -/
theorem det_reducedSystemMatrix_eq_neg_div (P : ReactionDiffusionParams) {p : ℝ}
    (hbp : 0 < P.b + p) :
    Matrix.det (reducedSystemMatrix P p) =
      -((P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁) *
          (P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂)) /
        (4 * (P.b + p)) := by
  rw [det_reducedSystemMatrix]
  have hs : Real.sqrt (P.b + p) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
  field_simp [hs]; rw [Real.sq_sqrt hbp.le]; ring

private lemma scaled_nondeg {a α β : ℝ} (ha : a ≠ 0) (h : α ^ 2 + β ^ 2 ≠ 0) :
    (a * α) ^ 2 + β ^ 2 ≠ 0 := fun h0 ↦
  have h1 : a * α = 0 := by nlinarith [sq_nonneg (a * α), sq_nonneg β]
  have h2 : β = 0 := by nlinarith [sq_nonneg (a * α), sq_nonneg β]
  h (by simp [(mul_eq_zero.mp h1).resolve_left ha, h2])

private lemma linear_sqrt_add_ne_zero_of_mul_nonneg {s α β : ℝ} (hs : 0 < s)
    (hnondeg : α ^ 2 + β ^ 2 ≠ 0) (hmul : 0 ≤ α * β) :
    β * s + α ≠ 0 := by
  intro hzero
  have heq : β * s = -α := eq_neg_of_add_eq_zero_left hzero
  have hsq : β ^ 2 * s = -(α * β) := by
    calc β ^ 2 * s = β * (β * s) := by ring
      _ = -(α * β) := by rw [heq]; ring
  have hle : β ^ 2 * s ≤ 0 := by rw [hsq, neg_nonpos]; exact hmul
  have hge : 0 ≤ β ^ 2 * s := mul_nonneg (sq_nonneg β) hs.le
  have hβ : β = 0 := (mul_eq_zero.mp (le_antisymm hle hge)).elim sq_eq_zero_iff.mp (absurd · hs.ne')
  have hα : α = 0 := by rw [hβ, zero_mul, eq_comm, neg_eq_zero] at heq; exact heq
  exact hnondeg (by simp [hα, hβ])

/-- Nonvanishing of $\det(\mathcal{S}^a(p))$ for all `p > 0` under dissipative Robin boundary
weights `P.α₁ * P.β₁ ≤ 0` and `0 ≤ P.α₂ * P.β₂`. -/
theorem det_reducedSystemMatrix_ne_zero_of_dissipative (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (h1 : P.α₁ * P.β₁ ≤ 0) (h2 : 0 ≤ P.α₂ * P.β₂)
    {p : ℝ} (hp : 0 < p) :
    Matrix.det (reducedSystemMatrix P p) ≠ 0 := by
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  rw [det_reducedSystemMatrix_eq_neg_div P hbp]
  have hs_pos : 0 < Real.sqrt (P.b + p) := Real.sqrt_pos.mpr hbp
  have hleft_nd : (-P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 :=
    scaled_nondeg (neg_ne_zero.mpr hP.a_ne_zero) hP.left_nondeg
  have hright_nd : (P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 :=
    scaled_nondeg hP.a_ne_zero hP.right_nondeg
  have hleft : P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁ ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using linear_sqrt_add_ne_zero_of_mul_nonneg hs_pos hleft_nd
      (by nlinarith [hP.a_pos] : 0 ≤ (-P.a * P.α₁) * P.β₁)
  have hright : P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂ ≠ 0 :=
    linear_sqrt_add_ne_zero_of_mul_nonneg hs_pos hright_nd
      (by rw [mul_assoc]; exact mul_nonneg hP.a_pos.le h2)
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hleft hright)) (by positivity)

private lemma linear_sqrt_sub_ne_zero_eventually (b c d : ℝ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    ∀ᶠ p : ℝ in atTop, d * Real.sqrt (b + p) - c ≠ 0 := by
  by_cases hd : d = 0
  · exact Eventually.of_forall fun p ↦ by simp [hd, show c ≠ 0 from fun h0 ↦ hcd (by simp [h0, hd])]
  · refine eventually_atTop.mpr ⟨(c / d) ^ 2 + 1 - b, fun p hp ↦ ?_⟩
    have hlt : |c / d| < Real.sqrt (b + p) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    intro hzero
    have heq : Real.sqrt (b + p) = c / d := by
      have h1 : d * Real.sqrt (b + p) = c := sub_eq_zero.mp hzero
      rw [mul_comm] at h1; field_simp [hd]; exact h1
    rw [heq] at hlt; exact (lt_abs.mpr (Or.inl hlt)).false

/-- Eventual nonvanishing of $\det(\mathcal{S}^a(p))$ as $p \to +\infty$ for any admissible
parameters `P`. -/
theorem det_reducedSystemMatrix_ne_zero_eventually (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] :
    ∀ᶠ p : ℝ in atTop, Matrix.det (reducedSystemMatrix P p) ≠ 0 := by
  have hleft_nd : (P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 :=
    scaled_nondeg hP.a_ne_zero hP.left_nondeg
  have hright_nd : (-P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 :=
    scaled_nondeg (neg_ne_zero.mpr hP.a_ne_zero) hP.right_nondeg
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    linear_sqrt_sub_ne_zero_eventually P.b (P.a * P.α₁) P.β₁ hleft_nd,
    linear_sqrt_sub_ne_zero_eventually P.b (-P.a * P.α₂) P.β₂ hright_nd]
    with p hp hL hR
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  rw [det_reducedSystemMatrix_eq_neg_div P hbp]
  have hR' : P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂ ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using hR
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hL hR')) (by positivity)

/-- Interior short-time Laplace approximation $U^a(x, p) = R(x, p)$ for $x \in (l_1, l_2)$. -/
def laplaceInteriorApprox (R : ℝ → ℝ → ℝ) (x p : ℝ) : ℝ := R x p

/-- Unfolding lemma for `laplaceInteriorApprox`. -/
theorem laplaceInteriorApprox_def (R : ℝ → ℝ → ℝ) (x p : ℝ) :
    laplaceInteriorApprox R x p = R x p := rfl

@[simp] theorem laplaceInteriorApprox_apply (R : ℝ → ℝ → ℝ) (x p : ℝ) :
    laplaceInteriorApprox R x p = R x p := rfl

private lemma isLittleO_poly_mul_chi {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta)
    {f : ℝ → ℝ} {k : ℤ} (hf : f =O[atTop] (fun p : ℝ ↦ p ^ k)) (n : ℕ) :
    (fun p : ℝ ↦ f p * chi a b eta p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  let m : ℕ := (n + k).toNat
  have hm_ge : (n : ℤ) + k ≤ (m : ℤ) := Int.self_le_toNat _
  refine (hf.mul_isLittleO (isLittleO_chi_atTop (b := b) ha heta m)).trans_isBigO
    (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
  have hp_pos : 0 < p := by linarith
  let d : ℕ := ((m : ℤ) - (n : ℤ) - k).toNat
  have hd : (-(d : ℤ)) = k - (m : ℤ) + (n : ℤ) := by omega
  have hinv : p ^ (-(d : ℤ)) = (p ^ d)⁻¹ := by simp
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (zpow_pos hp_pos _) (zpow_pos hp_pos _)),
    abs_of_pos (zpow_pos hp_pos _), ← zpow_add₀ hp_pos.ne',
    show k + -(m : ℤ) = -(n : ℤ) + (k - (m : ℤ) + (n : ℤ)) by ring,
    zpow_add₀ hp_pos.ne', ← hd, hinv]
  exact mul_le_of_le_one_right (zpow_pos hp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))

private lemma isBigO_diffusive_prefactor (a b : ℝ) (ha : 0 < a) :
    (fun p : ℝ ↦ a / (2 * Real.sqrt (b + p))) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (a / 2) ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 - b))] with p hp
  have hs1 : 1 ≤ Real.sqrt (b + p) :=
    Real.one_le_sqrt.mpr (by linarith [(le_max_right 1 (1 - b)).trans hp])
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (by positivity),
    show a / (2 * Real.sqrt (b + p)) = (a / 2) / Real.sqrt (b + p) by ring]
  exact div_le_self (by positivity) hs1

/-- Interior short-time Laplace-domain expansion (eq. 42): for `x ∈ (P.l₁, P.l₂)`, if `U x p`
satisfies the operational representation and the boundary traces `U_l1, U_l2, Ux_l1, Ux_l2` are
polynomially bounded as $p \to +\infty$, then `U x p - laplaceInteriorApprox R x p = o(p^{-n})`
for every `n : ℕ`. -/
theorem laplaceInteriorApprox_isLittleO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] {U R : ℝ → ℝ → ℝ} {U_l1 U_l2 Ux_l1 Ux_l2 : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Ioo P.l₁ P.l₂)
    (hU : ∀ᶠ p : ℝ in atTop,
      U x p = (P.a / (2 * Real.sqrt (P.b + p))) *
          (Ux_l2 p * chi P.a P.b (P.l₂ - x) p - Ux_l1 p * chi P.a P.b (x - P.l₁) p) +
        (1 / 2 : ℝ) * (U_l2 p * chi P.a P.b (P.l₂ - x) p + U_l1 p * chi P.a P.b (x - P.l₁) p) +
        R x p)
    {k₁ k₂ k₃ k₄ : ℤ}
    (hUl1 : U_l1 =O[atTop] (fun p : ℝ ↦ p ^ k₁))
    (hUl2 : U_l2 =O[atTop] (fun p : ℝ ↦ p ^ k₂))
    (hUxl1 : Ux_l1 =O[atTop] (fun p : ℝ ↦ p ^ k₃))
    (hUxl2 : Ux_l2 =O[atTop] (fun p : ℝ ↦ p ^ k₄))
    (n : ℕ) :
    (fun p : ℝ ↦ U x p - laplaceInteriorApprox R x p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  have hpref : ∀ {f : ℝ → ℝ} {k : ℤ} {eta : ℝ}, 0 < eta → f =O[atTop] (fun p : ℝ ↦ p ^ k) →
      (fun p : ℝ ↦ (P.a / (2 * Real.sqrt (P.b + p))) * (f p * chi P.a P.b eta p)) =o[atTop]
        (fun p : ℝ ↦ p ^ (-(n : ℤ))) := fun {f} {k} {eta} heta hf ↦ by
    have hmul : (fun p : ℝ ↦ (P.a / (2 * Real.sqrt (P.b + p))) * f p) =O[atTop]
        (fun p : ℝ ↦ p ^ k) := by
      simpa using (isBigO_diffusive_prefactor P.a P.b hP.a_pos).mul hf
    simpa only [mul_assoc] using isLittleO_poly_mul_chi hP.a_pos heta hmul n
  have hsum := (((hpref (sub_pos.mpr hx.2) hUxl2).sub (hpref (sub_pos.mpr hx.1) hUxl1)).add
    ((isLittleO_poly_mul_chi (b := P.b) hP.a_pos (sub_pos.mpr hx.2) hUl2 n).const_mul_left
      (1 / 2))).add
    ((isLittleO_poly_mul_chi (b := P.b) hP.a_pos (sub_pos.mpr hx.1) hUl1 n).const_mul_left (1 / 2))
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hU] with p hp; rw [hp, laplaceInteriorApprox_apply]; ring

/-! ### Section 3: Boundary Kernels and Exact Laplace Transforms -/

/-- Laplace-domain boundary kernel $U^{1l_1}(p)$ multiplying $G_1(p)$ in $U^a(l_1, p)$ when
$\beta_1 \ne 0$. -/
def laplaceKernelU1L1 (a b α₁ β₁ p : ℝ) : ℝ :=
  -(a / β₁) * Real.sqrt (1 / p) - a ^ 2 * α₁ / (β₁ ^ 2 * p) -
    (1 / β₁) * (-(1 / 2 : ℝ) * a * b + a ^ 3 * α₁ ^ 2 / β₁ ^ 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelU1L1`. -/
theorem laplaceKernelU1L1_def (a b α₁ β₁ p : ℝ) :
    laplaceKernelU1L1 a b α₁ β₁ p = -(a / β₁) * Real.sqrt (1 / p) - a ^ 2 * α₁ / (β₁ ^ 2 * p) -
      (1 / β₁) * (-(1 / 2 : ℝ) * a * b + a ^ 3 * α₁ ^ 2 / β₁ ^ 2) * (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelU1L1_zero_a (b α₁ β₁ p : ℝ) :
    laplaceKernelU1L1 0 b α₁ β₁ p = 0 := by simp [laplaceKernelU1L1_def]
@[simp] theorem laplaceKernelU1L1_zero_beta (a b α₁ p : ℝ) :
    laplaceKernelU1L1 a b α₁ 0 p = 0 := by simp [laplaceKernelU1L1_def]
@[simp] theorem laplaceKernelU1L1_zero_p (a b α₁ β₁ : ℝ) :
    laplaceKernelU1L1 a b α₁ β₁ 0 = 0 := by simp [laplaceKernelU1L1_def]

/-- Laplace-domain boundary kernel $U^{2l_1}(p)$ multiplying $R(l_1, p)$ in $U^a(l_1, p)$ when
$\beta_1 \ne 0$. -/
def laplaceKernelU2L1 (a b α₁ β₁ p : ℝ) : ℝ :=
  2 * (a * α₁ / β₁) * Real.sqrt (1 / p) + 2 * (a ^ 2 * α₁ ^ 2 / (β₁ ^ 2 * p)) +
    (2 / β₁) * (-(1 / 2 : ℝ) * a * α₁ * b + a ^ 3 * α₁ ^ 3 / β₁ ^ 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelU2L1`. -/
theorem laplaceKernelU2L1_def (a b α₁ β₁ p : ℝ) :
    laplaceKernelU2L1 a b α₁ β₁ p =
      2 * (a * α₁ / β₁) * Real.sqrt (1 / p) + 2 * (a ^ 2 * α₁ ^ 2 / (β₁ ^ 2 * p)) +
        (2 / β₁) * (-(1 / 2 : ℝ) * a * α₁ * b + a ^ 3 * α₁ ^ 3 / β₁ ^ 2) * (1 / p) ^ (3 / 2 : ℝ) :=
  rfl

@[simp] theorem laplaceKernelU2L1_zero_a (b α₁ β₁ p : ℝ) :
    laplaceKernelU2L1 0 b α₁ β₁ p = 0 := by simp [laplaceKernelU2L1_def]
@[simp] theorem laplaceKernelU2L1_zero_alpha (a b β₁ p : ℝ) :
    laplaceKernelU2L1 a b 0 β₁ p = 0 := by simp [laplaceKernelU2L1_def]
@[simp] theorem laplaceKernelU2L1_zero_beta (a b α₁ p : ℝ) :
    laplaceKernelU2L1 a b α₁ 0 p = 0 := by simp [laplaceKernelU2L1_def]
@[simp] theorem laplaceKernelU2L1_zero_p (a b α₁ β₁ : ℝ) :
    laplaceKernelU2L1 a b α₁ β₁ 0 = 0 := by simp [laplaceKernelU2L1_def]

/-- Laplace-domain boundary kernel $U^{1l_2}(p)$ multiplying $G_2(p)$ in $U^a(l_2, p)$ when
$\beta_2 \ne 0$. -/
def laplaceKernelU1L2 (a b α₂ β₂ p : ℝ) : ℝ :=
  (a / β₂) * Real.sqrt (1 / p) - a ^ 2 * α₂ / (β₂ ^ 2 * p) +
    (1 / β₂) * (-(1 / 2 : ℝ) * a * b + a ^ 3 * α₂ ^ 2 / β₂ ^ 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelU1L2`. -/
theorem laplaceKernelU1L2_def (a b α₂ β₂ p : ℝ) :
    laplaceKernelU1L2 a b α₂ β₂ p = (a / β₂) * Real.sqrt (1 / p) - a ^ 2 * α₂ / (β₂ ^ 2 * p) +
      (1 / β₂) * (-(1 / 2 : ℝ) * a * b + a ^ 3 * α₂ ^ 2 / β₂ ^ 2) * (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelU1L2_zero_a (b α₂ β₂ p : ℝ) :
    laplaceKernelU1L2 0 b α₂ β₂ p = 0 := by simp [laplaceKernelU1L2_def]
@[simp] theorem laplaceKernelU1L2_zero_beta (a b α₂ p : ℝ) :
    laplaceKernelU1L2 a b α₂ 0 p = 0 := by simp [laplaceKernelU1L2_def]
@[simp] theorem laplaceKernelU1L2_zero_p (a b α₂ β₂ : ℝ) :
    laplaceKernelU1L2 a b α₂ β₂ 0 = 0 := by simp [laplaceKernelU1L2_def]

/-- Laplace-domain boundary kernel $U^{2l_2}(p)$ multiplying $R(l_2, p)$ in $U^a(l_2, p)$ when
$\beta_2 \ne 0$. -/
def laplaceKernelU2L2 (a b α₂ β₂ p : ℝ) : ℝ :=
  -2 * (α₂ * a / β₂) * Real.sqrt (1 / p) + 2 * (a ^ 2 * α₂ ^ 2 / (β₂ ^ 2 * p)) +
    (2 / β₂) * ((1 / 2 : ℝ) * α₂ * a * b - α₂ ^ 3 * a ^ 3 / β₂ ^ 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelU2L2`. -/
theorem laplaceKernelU2L2_def (a b α₂ β₂ p : ℝ) :
    laplaceKernelU2L2 a b α₂ β₂ p =
      -2 * (α₂ * a / β₂) * Real.sqrt (1 / p) + 2 * (a ^ 2 * α₂ ^ 2 / (β₂ ^ 2 * p)) +
        (2 / β₂) * ((1 / 2 : ℝ) * α₂ * a * b - α₂ ^ 3 * a ^ 3 / β₂ ^ 2) * (1 / p) ^ (3 / 2 : ℝ) :=
  rfl

@[simp] theorem laplaceKernelU2L2_zero_a (b α₂ β₂ p : ℝ) :
    laplaceKernelU2L2 0 b α₂ β₂ p = 0 := by simp [laplaceKernelU2L2_def]
@[simp] theorem laplaceKernelU2L2_zero_alpha (a b β₂ p : ℝ) :
    laplaceKernelU2L2 a b 0 β₂ p = 0 := by simp [laplaceKernelU2L2_def]
@[simp] theorem laplaceKernelU2L2_zero_beta (a b α₂ p : ℝ) :
    laplaceKernelU2L2 a b α₂ 0 p = 0 := by simp [laplaceKernelU2L2_def]
@[simp] theorem laplaceKernelU2L2_zero_p (a b α₂ β₂ : ℝ) :
    laplaceKernelU2L2 a b α₂ β₂ 0 = 0 := by simp [laplaceKernelU2L2_def]

/-- Laplace-domain boundary flux kernel $U_x^{1l_1}(p)$ multiplying $G_1(p)$ in
$U_x^a(l_1, p)$ when $\beta_1 \ne 0$. -/
def laplaceKernelUx1L1 (a b α₁ β₁ p : ℝ) : ℝ :=
  (a * α₁ / β₁ ^ 2) * Real.sqrt (1 / p) + a ^ 2 * α₁ ^ 2 / (β₁ ^ 3 * p) +
    (1 / β₁) * (-(1 / 2 : ℝ) * (a * α₁ * b / β₁) + a ^ 3 * α₁ ^ 3 / β₁ ^ 3) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUx1L1`. -/
theorem laplaceKernelUx1L1_def (a b α₁ β₁ p : ℝ) :
    laplaceKernelUx1L1 a b α₁ β₁ p =
      (a * α₁ / β₁ ^ 2) * Real.sqrt (1 / p) + a ^ 2 * α₁ ^ 2 / (β₁ ^ 3 * p) +
        (1 / β₁) * (-(1 / 2 : ℝ) * (a * α₁ * b / β₁) + a ^ 3 * α₁ ^ 3 / β₁ ^ 3) *
          (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUx1L1_zero_a (b α₁ β₁ p : ℝ) :
    laplaceKernelUx1L1 0 b α₁ β₁ p = 0 := by simp [laplaceKernelUx1L1_def]
@[simp] theorem laplaceKernelUx1L1_zero_alpha (a b β₁ p : ℝ) :
    laplaceKernelUx1L1 a b 0 β₁ p = 0 := by simp [laplaceKernelUx1L1_def]
@[simp] theorem laplaceKernelUx1L1_zero_beta (a b α₁ p : ℝ) :
    laplaceKernelUx1L1 a b α₁ 0 p = 0 := by simp [laplaceKernelUx1L1_def]
@[simp] theorem laplaceKernelUx1L1_zero_p (a b α₁ β₁ : ℝ) :
    laplaceKernelUx1L1 a b α₁ β₁ 0 = 0 := by simp [laplaceKernelUx1L1_def]

/-- Laplace-domain boundary flux kernel $U_x^{2l_1}(p)$ multiplying $R(l_1, p)$ in
$U_x^a(l_1, p)$ when $\beta_1 \ne 0$. -/
def laplaceKernelUx2L1 (a b α₁ β₁ p : ℝ) : ℝ :=
  -2 * (α₁ ^ 2 * a / β₁ ^ 2) * Real.sqrt (1 / p) - 2 * (α₁ ^ 3 * a ^ 2 / (β₁ ^ 3 * p)) -
    (2 / β₁) * (-(1 / 2 : ℝ) * (α₁ ^ 2 * a * b / β₁) + α₁ ^ 4 * a ^ 3 / β₁ ^ 3) *
      (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUx2L1`. -/
theorem laplaceKernelUx2L1_def (a b α₁ β₁ p : ℝ) :
    laplaceKernelUx2L1 a b α₁ β₁ p =
      -2 * (α₁ ^ 2 * a / β₁ ^ 2) * Real.sqrt (1 / p) - 2 * (α₁ ^ 3 * a ^ 2 / (β₁ ^ 3 * p)) -
        (2 / β₁) * (-(1 / 2 : ℝ) * (α₁ ^ 2 * a * b / β₁) + α₁ ^ 4 * a ^ 3 / β₁ ^ 3) *
          (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUx2L1_zero_a (b α₁ β₁ p : ℝ) :
    laplaceKernelUx2L1 0 b α₁ β₁ p = 0 := by simp [laplaceKernelUx2L1_def]
@[simp] theorem laplaceKernelUx2L1_zero_alpha (a b β₁ p : ℝ) :
    laplaceKernelUx2L1 a b 0 β₁ p = 0 := by simp [laplaceKernelUx2L1_def]
@[simp] theorem laplaceKernelUx2L1_zero_beta (a b α₁ p : ℝ) :
    laplaceKernelUx2L1 a b α₁ 0 p = 0 := by simp [laplaceKernelUx2L1_def]
@[simp] theorem laplaceKernelUx2L1_zero_p (a b α₁ β₁ : ℝ) :
    laplaceKernelUx2L1 a b α₁ β₁ 0 = 0 := by simp [laplaceKernelUx2L1_def]

/-- Laplace-domain boundary flux kernel $U_x^{1l_2}(p)$ multiplying $G_2(p)$ in
$U_x^a(l_2, p)$ when $\beta_2 \ne 0$. -/
def laplaceKernelUx1L2 (a b α₂ β₂ p : ℝ) : ℝ :=
  -(α₂ * a / β₂ ^ 2) * Real.sqrt (1 / p) + a ^ 2 * α₂ ^ 2 / (β₂ ^ 3 * p) +
    (1 / β₂) * ((1 / 2 : ℝ) * (α₂ * a * b / β₂) - α₂ ^ 3 * a ^ 3 / β₂ ^ 3) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUx1L2`. -/
theorem laplaceKernelUx1L2_def (a b α₂ β₂ p : ℝ) :
    laplaceKernelUx1L2 a b α₂ β₂ p =
      -(α₂ * a / β₂ ^ 2) * Real.sqrt (1 / p) + a ^ 2 * α₂ ^ 2 / (β₂ ^ 3 * p) +
        (1 / β₂) * ((1 / 2 : ℝ) * (α₂ * a * b / β₂) - α₂ ^ 3 * a ^ 3 / β₂ ^ 3) *
          (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUx1L2_zero_a (b α₂ β₂ p : ℝ) :
    laplaceKernelUx1L2 0 b α₂ β₂ p = 0 := by simp [laplaceKernelUx1L2_def]
@[simp] theorem laplaceKernelUx1L2_zero_alpha (a b β₂ p : ℝ) :
    laplaceKernelUx1L2 a b 0 β₂ p = 0 := by simp [laplaceKernelUx1L2_def]
@[simp] theorem laplaceKernelUx1L2_zero_beta (a b α₂ p : ℝ) :
    laplaceKernelUx1L2 a b α₂ 0 p = 0 := by simp [laplaceKernelUx1L2_def]
@[simp] theorem laplaceKernelUx1L2_zero_p (a b α₂ β₂ : ℝ) :
    laplaceKernelUx1L2 a b α₂ β₂ 0 = 0 := by simp [laplaceKernelUx1L2_def]

/-- Laplace-domain boundary flux kernel $U_x^{2l_2}(p)$ multiplying $R(l_2, p)$ in
$U_x^a(l_2, p)$ when $\beta_2 \ne 0$. -/
def laplaceKernelUx2L2 (a b α₂ β₂ p : ℝ) : ℝ :=
  2 * (α₂ ^ 2 * a / β₂ ^ 2) * Real.sqrt (1 / p) - 2 * (α₂ ^ 3 * a ^ 2 / (β₂ ^ 3 * p)) -
    (2 / β₂) * ((1 / 2 : ℝ) * (α₂ ^ 2 * a * b / β₂) - α₂ ^ 4 * a ^ 3 / β₂ ^ 3) *
      (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUx2L2`. -/
theorem laplaceKernelUx2L2_def (a b α₂ β₂ p : ℝ) :
    laplaceKernelUx2L2 a b α₂ β₂ p =
      2 * (α₂ ^ 2 * a / β₂ ^ 2) * Real.sqrt (1 / p) - 2 * (α₂ ^ 3 * a ^ 2 / (β₂ ^ 3 * p)) -
        (2 / β₂) * ((1 / 2 : ℝ) * (α₂ ^ 2 * a * b / β₂) - α₂ ^ 4 * a ^ 3 / β₂ ^ 3) *
          (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUx2L2_zero_a (b α₂ β₂ p : ℝ) :
    laplaceKernelUx2L2 0 b α₂ β₂ p = 0 := by simp [laplaceKernelUx2L2_def]
@[simp] theorem laplaceKernelUx2L2_zero_alpha (a b β₂ p : ℝ) :
    laplaceKernelUx2L2 a b 0 β₂ p = 0 := by simp [laplaceKernelUx2L2_def]
@[simp] theorem laplaceKernelUx2L2_zero_beta (a b α₂ p : ℝ) :
    laplaceKernelUx2L2 a b α₂ 0 p = 0 := by simp [laplaceKernelUx2L2_def]
@[simp] theorem laplaceKernelUx2L2_zero_p (a b α₂ β₂ : ℝ) :
    laplaceKernelUx2L2 a b α₂ β₂ 0 = 0 := by simp [laplaceKernelUx2L2_def]

/-- Laplace-domain Dirichlet left-boundary flux kernel
$U_x^{l_1}(p) = \sqrt{1/p} + \frac{b}{2} (1/p)^{3/2}$ when $\beta_1 = 0$. -/
def laplaceKernelUxL1 (b p : ℝ) : ℝ :=
  Real.sqrt (1 / p) + (b / 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUxL1`. -/
theorem laplaceKernelUxL1_def (b p : ℝ) :
    laplaceKernelUxL1 b p = Real.sqrt (1 / p) + (b / 2) * (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUxL1_zero_b (p : ℝ) :
    laplaceKernelUxL1 0 p = Real.sqrt (1 / p) := by simp [laplaceKernelUxL1_def]
@[simp] theorem laplaceKernelUxL1_zero_p (b : ℝ) :
    laplaceKernelUxL1 b 0 = 0 := by simp [laplaceKernelUxL1_def]

/-- Laplace-domain Dirichlet right-boundary flux kernel
$U_x^{l_2}(p) = \sqrt{1/p} + \frac{b}{2} (1/p)^{3/2}$ when $\beta_2 = 0$. -/
def laplaceKernelUxL2 (b p : ℝ) : ℝ :=
  Real.sqrt (1 / p) + (b / 2) * (1 / p) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `laplaceKernelUxL2`. -/
theorem laplaceKernelUxL2_def (b p : ℝ) :
    laplaceKernelUxL2 b p = Real.sqrt (1 / p) + (b / 2) * (1 / p) ^ (3 / 2 : ℝ) := rfl

@[simp] theorem laplaceKernelUxL2_zero_b (p : ℝ) :
    laplaceKernelUxL2 0 p = Real.sqrt (1 / p) := by simp [laplaceKernelUxL2_def]
@[simp] theorem laplaceKernelUxL2_zero_p (b : ℝ) :
    laplaceKernelUxL2 b 0 = 0 := by simp [laplaceKernelUxL2_def]

theorem laplaceKernelUxL1_eq_laplaceKernelUxL2 (b p : ℝ) :
    laplaceKernelUxL1 b p = laplaceKernelUxL2 b p := rfl

private lemma sqrt_pi_mul_nonpos {t : ℝ} (ht : t ≤ 0) : Real.sqrt (Real.pi * t) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)

private lemma sqrt_div_pi_nonpos {t : ℝ} (ht : t ≤ 0) : Real.sqrt (t / Real.pi) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht Real.pi_pos.le)

/-- Time-domain inverse Laplace kernel $u^{1l_1}(t)$ corresponding to $U^{1l_1}(p)$. -/
def timeKernelU1L1 (a b α₁ β₁ t : ℝ) : ℝ :=
  -(a ^ 2 * α₁ / β₁ ^ 2) - a / (Real.sqrt (Real.pi * t) * β₁) +
    ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * a / β₁ ^ 3) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelU1L1`. -/
theorem timeKernelU1L1_def (a b α₁ β₁ t : ℝ) :
    timeKernelU1L1 a b α₁ β₁ t = -(a ^ 2 * α₁ / β₁ ^ 2) - a / (Real.sqrt (Real.pi * t) * β₁) +
      ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * a / β₁ ^ 3) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelU1L1_zero_a (b α₁ β₁ t : ℝ) :
    timeKernelU1L1 0 b α₁ β₁ t = 0 := by simp [timeKernelU1L1_def]
@[simp] theorem timeKernelU1L1_zero_beta (a b α₁ t : ℝ) :
    timeKernelU1L1 a b α₁ 0 t = 0 := by simp [timeKernelU1L1_def]
@[simp] theorem timeKernelU1L1_of_nonpos (a b α₁ β₁ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelU1L1 a b α₁ β₁ t = -(a ^ 2 * α₁ / β₁ ^ 2) := by
  rw [timeKernelU1L1_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelU1L1_zero_t (a b α₁ β₁ : ℝ) :
    timeKernelU1L1 a b α₁ β₁ 0 = -(a ^ 2 * α₁ / β₁ ^ 2) :=
  timeKernelU1L1_of_nonpos a b α₁ β₁ le_rfl

/-- Time-domain inverse Laplace kernel $u^{2l_1}(t)$ corresponding to $U^{2l_1}(p)$. -/
def timeKernelU2L1 (a b α₁ β₁ t : ℝ) : ℝ :=
  2 * (a * α₁ / (Real.sqrt (Real.pi * t) * β₁)) + 2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2) +
    2 * (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 3) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelU2L1`. -/
theorem timeKernelU2L1_def (a b α₁ β₁ t : ℝ) :
    timeKernelU2L1 a b α₁ β₁ t =
      2 * (a * α₁ / (Real.sqrt (Real.pi * t) * β₁)) + 2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2) +
        2 * (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 3) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelU2L1_zero_a (b α₁ β₁ t : ℝ) :
    timeKernelU2L1 0 b α₁ β₁ t = 0 := by simp [timeKernelU2L1_def]
@[simp] theorem timeKernelU2L1_zero_alpha (a b β₁ t : ℝ) :
    timeKernelU2L1 a b 0 β₁ t = 0 := by simp [timeKernelU2L1_def]
@[simp] theorem timeKernelU2L1_zero_beta (a b α₁ t : ℝ) :
    timeKernelU2L1 a b α₁ 0 t = 0 := by simp [timeKernelU2L1_def]
@[simp] theorem timeKernelU2L1_of_nonpos (a b α₁ β₁ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelU2L1 a b α₁ β₁ t = 2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2) := by
  rw [timeKernelU2L1_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelU2L1_zero_t (a b α₁ β₁ : ℝ) :
    timeKernelU2L1 a b α₁ β₁ 0 = 2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2) :=
  timeKernelU2L1_of_nonpos a b α₁ β₁ le_rfl

/-- Time-domain inverse Laplace kernel $u^{1l_2}(t)$ corresponding to $U^{1l_2}(p)$. -/
def timeKernelU1L2 (a b α₂ β₂ t : ℝ) : ℝ :=
  -(a ^ 2 * α₂ / β₂ ^ 2) + a / (Real.sqrt (Real.pi * t) * β₂) +
    (a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 3) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelU1L2`. -/
theorem timeKernelU1L2_def (a b α₂ β₂ t : ℝ) :
    timeKernelU1L2 a b α₂ β₂ t = -(a ^ 2 * α₂ / β₂ ^ 2) + a / (Real.sqrt (Real.pi * t) * β₂) +
      (a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 3) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelU1L2_zero_a (b α₂ β₂ t : ℝ) :
    timeKernelU1L2 0 b α₂ β₂ t = 0 := by simp [timeKernelU1L2_def]
@[simp] theorem timeKernelU1L2_zero_beta (a b α₂ t : ℝ) :
    timeKernelU1L2 a b α₂ 0 t = 0 := by simp [timeKernelU1L2_def]
@[simp] theorem timeKernelU1L2_of_nonpos (a b α₂ β₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelU1L2 a b α₂ β₂ t = -(a ^ 2 * α₂ / β₂ ^ 2) := by
  rw [timeKernelU1L2_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelU1L2_zero_t (a b α₂ β₂ : ℝ) :
    timeKernelU1L2 a b α₂ β₂ 0 = -(a ^ 2 * α₂ / β₂ ^ 2) :=
  timeKernelU1L2_of_nonpos a b α₂ β₂ le_rfl

/-- Time-domain inverse Laplace kernel $u^{2l_2}(t)$ corresponding to $U^{2l_2}(p)$. -/
def timeKernelU2L2 (a b α₂ β₂ t : ℝ) : ℝ :=
  -2 * (α₂ * a / (Real.sqrt (Real.pi * t) * β₂)) + 2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2) +
    2 * ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 3) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelU2L2`. -/
theorem timeKernelU2L2_def (a b α₂ β₂ t : ℝ) :
    timeKernelU2L2 a b α₂ β₂ t =
      -2 * (α₂ * a / (Real.sqrt (Real.pi * t) * β₂)) + 2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2) +
        2 * ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 3) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelU2L2_zero_a (b α₂ β₂ t : ℝ) :
    timeKernelU2L2 0 b α₂ β₂ t = 0 := by simp [timeKernelU2L2_def]
@[simp] theorem timeKernelU2L2_zero_alpha (a b β₂ t : ℝ) :
    timeKernelU2L2 a b 0 β₂ t = 0 := by simp [timeKernelU2L2_def]
@[simp] theorem timeKernelU2L2_zero_beta (a b α₂ t : ℝ) :
    timeKernelU2L2 a b α₂ 0 t = 0 := by simp [timeKernelU2L2_def]
@[simp] theorem timeKernelU2L2_of_nonpos (a b α₂ β₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelU2L2 a b α₂ β₂ t = 2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2) := by
  rw [timeKernelU2L2_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelU2L2_zero_t (a b α₂ β₂ : ℝ) :
    timeKernelU2L2 a b α₂ β₂ 0 = 2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2) :=
  timeKernelU2L2_of_nonpos a b α₂ β₂ le_rfl

/-- Time-domain inverse Laplace kernel $u_x^{1l_1}(t)$ corresponding to $U_x^{1l_1}(p)$. -/
def timeKernelUx1L1 (a b α₁ β₁ t : ℝ) : ℝ :=
  a * α₁ / (Real.sqrt (Real.pi * t) * β₁ ^ 2) + a ^ 2 * α₁ ^ 2 / β₁ ^ 3 +
    (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 4) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelUx1L1`. -/
theorem timeKernelUx1L1_def (a b α₁ β₁ t : ℝ) :
    timeKernelUx1L1 a b α₁ β₁ t =
      a * α₁ / (Real.sqrt (Real.pi * t) * β₁ ^ 2) + a ^ 2 * α₁ ^ 2 / β₁ ^ 3 +
        (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 4) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelUx1L1_zero_a (b α₁ β₁ t : ℝ) :
    timeKernelUx1L1 0 b α₁ β₁ t = 0 := by simp [timeKernelUx1L1_def]
@[simp] theorem timeKernelUx1L1_zero_alpha (a b β₁ t : ℝ) :
    timeKernelUx1L1 a b 0 β₁ t = 0 := by simp [timeKernelUx1L1_def]
@[simp] theorem timeKernelUx1L1_zero_beta (a b α₁ t : ℝ) :
    timeKernelUx1L1 a b α₁ 0 t = 0 := by simp [timeKernelUx1L1_def]
@[simp] theorem timeKernelUx1L1_of_nonpos (a b α₁ β₁ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUx1L1 a b α₁ β₁ t = a ^ 2 * α₁ ^ 2 / β₁ ^ 3 := by
  rw [timeKernelUx1L1_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelUx1L1_zero_t (a b α₁ β₁ : ℝ) :
    timeKernelUx1L1 a b α₁ β₁ 0 = a ^ 2 * α₁ ^ 2 / β₁ ^ 3 :=
  timeKernelUx1L1_of_nonpos a b α₁ β₁ le_rfl

/-- Time-domain inverse Laplace kernel $u_x^{2l_1}(t)$ corresponding to $U_x^{2l_1}(p)$. -/
def timeKernelUx2L1 (a b α₁ β₁ t : ℝ) : ℝ :=
  -2 * (α₁ ^ 2 * a / (Real.sqrt (Real.pi * t) * β₁ ^ 2)) - 2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3) +
    2 * ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * α₁ ^ 2 * a / β₁ ^ 4) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelUx2L1`. -/
theorem timeKernelUx2L1_def (a b α₁ β₁ t : ℝ) :
    timeKernelUx2L1 a b α₁ β₁ t =
      -2 * (α₁ ^ 2 * a / (Real.sqrt (Real.pi * t) * β₁ ^ 2)) - 2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3) +
        2 * ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * α₁ ^ 2 * a / β₁ ^ 4) * Real.sqrt (t / Real.pi) :=
  rfl

@[simp] theorem timeKernelUx2L1_zero_a (b α₁ β₁ t : ℝ) :
    timeKernelUx2L1 0 b α₁ β₁ t = 0 := by simp [timeKernelUx2L1_def]
@[simp] theorem timeKernelUx2L1_zero_alpha (a b β₁ t : ℝ) :
    timeKernelUx2L1 a b 0 β₁ t = 0 := by simp [timeKernelUx2L1_def]
@[simp] theorem timeKernelUx2L1_zero_beta (a b α₁ t : ℝ) :
    timeKernelUx2L1 a b α₁ 0 t = 0 := by simp [timeKernelUx2L1_def]
@[simp] theorem timeKernelUx2L1_of_nonpos (a b α₁ β₁ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUx2L1 a b α₁ β₁ t = -2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3) := by
  rw [timeKernelUx2L1_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelUx2L1_zero_t (a b α₁ β₁ : ℝ) :
    timeKernelUx2L1 a b α₁ β₁ 0 = -2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3) :=
  timeKernelUx2L1_of_nonpos a b α₁ β₁ le_rfl

/-- Time-domain inverse Laplace kernel $u_x^{1l_2}(t)$ corresponding to $U_x^{1l_2}(p)$. -/
def timeKernelUx1L2 (a b α₂ β₂ t : ℝ) : ℝ :=
  -(α₂ * a / (Real.sqrt (Real.pi * t) * β₂ ^ 2)) + a ^ 2 * α₂ ^ 2 / β₂ ^ 3 +
    ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 4) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelUx1L2`. -/
theorem timeKernelUx1L2_def (a b α₂ β₂ t : ℝ) :
    timeKernelUx1L2 a b α₂ β₂ t =
      -(α₂ * a / (Real.sqrt (Real.pi * t) * β₂ ^ 2)) + a ^ 2 * α₂ ^ 2 / β₂ ^ 3 +
        ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 4) * Real.sqrt (t / Real.pi) := rfl

@[simp] theorem timeKernelUx1L2_zero_a (b α₂ β₂ t : ℝ) :
    timeKernelUx1L2 0 b α₂ β₂ t = 0 := by simp [timeKernelUx1L2_def]
@[simp] theorem timeKernelUx1L2_zero_alpha (a b β₂ t : ℝ) :
    timeKernelUx1L2 a b 0 β₂ t = 0 := by simp [timeKernelUx1L2_def]
@[simp] theorem timeKernelUx1L2_zero_beta (a b α₂ t : ℝ) :
    timeKernelUx1L2 a b α₂ 0 t = 0 := by simp [timeKernelUx1L2_def]
@[simp] theorem timeKernelUx1L2_of_nonpos (a b α₂ β₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUx1L2 a b α₂ β₂ t = a ^ 2 * α₂ ^ 2 / β₂ ^ 3 := by
  rw [timeKernelUx1L2_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelUx1L2_zero_t (a b α₂ β₂ : ℝ) :
    timeKernelUx1L2 a b α₂ β₂ 0 = a ^ 2 * α₂ ^ 2 / β₂ ^ 3 :=
  timeKernelUx1L2_of_nonpos a b α₂ β₂ le_rfl

/-- Time-domain inverse Laplace kernel $u_x^{2l_2}(t)$ corresponding to $U_x^{2l_2}(p)$. -/
def timeKernelUx2L2 (a b α₂ β₂ t : ℝ) : ℝ :=
  2 * (α₂ ^ 2 * a / (Real.sqrt (Real.pi * t) * β₂ ^ 2)) - 2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3) +
    2 * (α₂ ^ 2 * a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 4) * Real.sqrt (t / Real.pi)

/-- Unfolding lemma for `timeKernelUx2L2`. -/
theorem timeKernelUx2L2_def (a b α₂ β₂ t : ℝ) :
    timeKernelUx2L2 a b α₂ β₂ t =
      2 * (α₂ ^ 2 * a / (Real.sqrt (Real.pi * t) * β₂ ^ 2)) - 2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3) +
        2 * (α₂ ^ 2 * a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 4) * Real.sqrt (t / Real.pi) :=
  rfl

@[simp] theorem timeKernelUx2L2_zero_a (b α₂ β₂ t : ℝ) :
    timeKernelUx2L2 0 b α₂ β₂ t = 0 := by simp [timeKernelUx2L2_def]
@[simp] theorem timeKernelUx2L2_zero_alpha (a b β₂ t : ℝ) :
    timeKernelUx2L2 a b 0 β₂ t = 0 := by simp [timeKernelUx2L2_def]
@[simp] theorem timeKernelUx2L2_zero_beta (a b α₂ t : ℝ) :
    timeKernelUx2L2 a b α₂ 0 t = 0 := by simp [timeKernelUx2L2_def]
@[simp] theorem timeKernelUx2L2_of_nonpos (a b α₂ β₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUx2L2 a b α₂ β₂ t = -2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3) := by
  rw [timeKernelUx2L2_def, sqrt_pi_mul_nonpos ht, sqrt_div_pi_nonpos ht]; ring
theorem timeKernelUx2L2_zero_t (a b α₂ β₂ : ℝ) :
    timeKernelUx2L2 a b α₂ β₂ 0 = -2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3) :=
  timeKernelUx2L2_of_nonpos a b α₂ β₂ le_rfl

/-- Time-domain Dirichlet left-boundary flux kernel $u_x^{l_1}(t) = \frac{b t + 1}{\sqrt{\pi t}}$
corresponding to $U_x^{l_1}(p)$ when $\beta_1 = 0$. -/
def timeKernelUxL1 (b t : ℝ) : ℝ :=
  (b * t + 1) / Real.sqrt (Real.pi * t)

/-- Unfolding lemma for `timeKernelUxL1`. -/
theorem timeKernelUxL1_def (b t : ℝ) :
    timeKernelUxL1 b t = (b * t + 1) / Real.sqrt (Real.pi * t) := rfl

@[simp] theorem timeKernelUxL1_zero_b (t : ℝ) :
    timeKernelUxL1 0 t = (Real.sqrt (Real.pi * t))⁻¹ := by simp [timeKernelUxL1_def]
@[simp] theorem timeKernelUxL1_of_nonpos (b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUxL1 b t = 0 := by rw [timeKernelUxL1_def, sqrt_pi_mul_nonpos ht, div_zero]
theorem timeKernelUxL1_zero_t (b : ℝ) :
    timeKernelUxL1 b 0 = 0 := timeKernelUxL1_of_nonpos b le_rfl

/-- Time-domain Dirichlet right-boundary flux kernel $u_x^{l_2}(t) = \frac{b t + 1}{\sqrt{\pi t}}$
corresponding to $U_x^{l_2}(p)$ when $\beta_2 = 0$. -/
def timeKernelUxL2 (b t : ℝ) : ℝ :=
  (b * t + 1) / Real.sqrt (Real.pi * t)

/-- Unfolding lemma for `timeKernelUxL2`. -/
theorem timeKernelUxL2_def (b t : ℝ) :
    timeKernelUxL2 b t = (b * t + 1) / Real.sqrt (Real.pi * t) := rfl

@[simp] theorem timeKernelUxL2_zero_b (t : ℝ) :
    timeKernelUxL2 0 t = (Real.sqrt (Real.pi * t))⁻¹ := by simp [timeKernelUxL2_def]
@[simp] theorem timeKernelUxL2_of_nonpos (b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeKernelUxL2 b t = 0 := by rw [timeKernelUxL2_def, sqrt_pi_mul_nonpos ht, div_zero]
theorem timeKernelUxL2_zero_t (b : ℝ) :
    timeKernelUxL2 b 0 = 0 := timeKernelUxL2_of_nonpos b le_rfl

theorem timeKernelUxL1_eq_timeKernelUxL2 (b t : ℝ) :
    timeKernelUxL1 b t = timeKernelUxL2 b t := rfl

private lemma integrableOn_exp_neg_mul_inv_sqrt_pi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (Real.sqrt (Real.pi * t))⁻¹) (Ioi 0) := by
  refine (LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl
    (by simpa using hp : 0 < (0 : ℝ) + p)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have hsqrt : Real.sqrt (Real.pi * t) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (mem_Ioi.mp ht))).ne'
  simp only [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self, Real.exp_zero, mul_one]
  field_simp [hsqrt]

private lemma integrableOn_exp_neg_mul_sqrt_div_pi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * Real.sqrt (t / Real.pi)) (Ioi 0) := by
  refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := Real.sqrt (2 / p))
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (t / Real.pi)).aestronglyMeasurable
    (fun t ht ↦ ?_) (half_lt_self hp)
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (t / Real.pi) ≤ Real.sqrt t :=
    Real.sqrt_le_sqrt (div_le_self ht_pos.le (by linarith [Real.two_le_pi]))
  have h2 : t = (2 / p) * ((p / 2) * t) := by field_simp [hp.ne']
  have h3 : Real.sqrt ((p / 2) * t) ≤ Real.exp ((p / 2) * t) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show 0 ≤ (p / 2) * t by positivity]⟩).trans
      (Real.add_one_le_exp _)
  calc Real.sqrt (t / Real.pi) ≤ Real.sqrt t := h1
    _ = Real.sqrt (2 / p) * Real.sqrt ((p / 2) * t) := by
        rw [← Real.sqrt_mul (by positivity), ← h2]
    _ ≤ Real.sqrt (2 / p) * Real.exp ((p / 2) * t) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)

private lemma realLaplaceTransform_threeTermTimeKernel (c₁ c₂ c₃ p : ℝ) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi)) p =
      c₁ * Real.sqrt (1 / p) + c₂ / p + c₃ * (1 / p) ^ (3 / 2 : ℝ) := by
  have hc : ∀ {f : ℝ → ℝ} (c : ℝ),
      IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f t) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (c * f t)) (Ioi 0) := fun c hf ↦
    IntegrableOn.congr_fun (hf.const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi
  have h1 := hc c₁ (integrableOn_exp_neg_mul_inv_sqrt_pi hp)
  have h2 := hc c₂ (IntegrableOn.congr_fun (exp_neg_integrableOn_Ioi 0 hp)
    (fun _ _ ↦ (mul_one _).symm) measurableSet_Ioi)
  have h3 := hc (2 * c₃) (integrableOn_exp_neg_mul_sqrt_div_pi hp)
  have h12 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      (c₁ * (Real.sqrt (Real.pi * t))⁻¹ + c₂ * (1 : ℝ))) (Ioi 0) :=
    IntegrableOn.congr_fun (h1.add h2) (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have h_eq : (fun t : ℝ ↦ c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi)) =
      (fun t : ℝ ↦ c₁ * (Real.sqrt (Real.pi * t))⁻¹ + c₂ * (1 : ℝ)) +
        (fun t : ℝ ↦ (2 * c₃) * Real.sqrt (t / Real.pi)) := by
    ext t; simp only [Pi.add_apply]; ring
  have h_eq12 : (fun t : ℝ ↦ c₁ * (Real.sqrt (Real.pi * t))⁻¹ + c₂ * (1 : ℝ)) =
      (fun t : ℝ ↦ c₁ * (Real.sqrt (Real.pi * t))⁻¹) + (fun t : ℝ ↦ c₂ * (1 : ℝ)) := rfl
  rw [h_eq, LaplaceTransform.realLaplaceTransform_add h12 h3, h_eq12,
    LaplaceTransform.realLaplaceTransform_add h1 h2,
    LaplaceTransform.realLaplaceTransform_const_mul c₁,
    LaplaceTransform.realLaplaceTransform_const_mul c₂,
    LaplaceTransform.realLaplaceTransform_const_mul (2 * c₃),
    LaplaceTransform.realLaplaceTransform_inv_sqrt_pi_eq_inv_sqrt hp,
    LaplaceTransform.realLaplaceTransform_one hp,
    LaplaceTransform.realLaplaceTransform_sqrt_div_pi hp]
  have hsqrt1 : Real.sqrt (1 / p) = (Real.sqrt p)⁻¹ := by rw [one_div, Real.sqrt_inv]
  have hrpow32 : (1 / p) ^ (3 / 2 : ℝ) = (p * Real.sqrt p)⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (one_div_pos.mpr hp),
      Real.rpow_one, ← Real.sqrt_eq_rpow, hsqrt1, one_div, mul_inv]
  rw [hsqrt1, hrpow32]; field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']

private lemma realLaplaceTransform_eq_of_threeTerm {f : ℝ → ℝ} (c₁ c₂ c₃ p : ℝ) (hp : 0 < p)
    (hf : f = fun t : ℝ ↦ c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi))
    {rhs : ℝ}
    (hrhs : c₁ * Real.sqrt (1 / p) + c₂ / p + c₃ * (1 / p) ^ (3 / 2 : ℝ) = rhs) :
    LaplaceTransform.realLaplaceTransform f p = rhs := by
  rw [hf, realLaplaceTransform_threeTermTimeKernel c₁ c₂ c₃ p hp, hrhs]

private lemma realLaplaceTransform_threeTerm_of_beta {f : ℝ → ℝ} (β c₁ c₂ c₃ p : ℝ) (hp : 0 < p)
    (hf : ∀ t, f t = c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi))
    {rhs : ℝ} (h0 : β = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ rhs = 0)
    (h1 : β ≠ 0 → c₁ * Real.sqrt (1 / p) + c₂ / p + c₃ * (1 / p) ^ (3 / 2 : ℝ) = rhs) :
    LaplaceTransform.realLaplaceTransform f p = rhs := by
  refine realLaplaceTransform_eq_of_threeTerm c₁ c₂ c₃ p hp (funext hf) ?_
  by_cases hβ : β = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0 hβ; simp
  · exact h1 hβ

/-- Exact unilateral real Laplace transform of `timeKernelU1L1`:
$\mathcal{L}_{\mathbb{R}}\{u^{1l_1}\}(p) = U^{1l_1}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelU1L1 (a b α₁ β₁ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelU1L1 a b α₁ β₁) p =
      laplaceKernelU1L1 a b α₁ β₁ p :=
  realLaplaceTransform_threeTerm_of_beta β₁ (-(a / β₁)) (-(a ^ 2 * α₁ / β₁ ^ 2))
    (((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * a / β₁ ^ 3) / 2) p hp
    (fun t ↦ by rw [timeKernelU1L1_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelU1L1_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelU2L1`:
$\mathcal{L}_{\mathbb{R}}\{u^{2l_1}\}(p) = U^{2l_1}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelU2L1 (a b α₁ β₁ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelU2L1 a b α₁ β₁) p =
      laplaceKernelU2L1 a b α₁ β₁ p :=
  realLaplaceTransform_threeTerm_of_beta β₁ (2 * (a * α₁ / β₁)) (2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2))
    (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 3) p hp
    (fun t ↦ by rw [timeKernelU2L1_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelU2L1_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelU1L2`:
$\mathcal{L}_{\mathbb{R}}\{u^{1l_2}\}(p) = U^{1l_2}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelU1L2 (a b α₂ β₂ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelU1L2 a b α₂ β₂) p =
      laplaceKernelU1L2 a b α₂ β₂ p :=
  realLaplaceTransform_threeTerm_of_beta β₂ (a / β₂) (-(a ^ 2 * α₂ / β₂ ^ 2))
    ((a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 3) / 2) p hp
    (fun t ↦ by rw [timeKernelU1L2_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelU1L2_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelU2L2`:
$\mathcal{L}_{\mathbb{R}}\{u^{2l_2}\}(p) = U^{2l_2}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelU2L2 (a b α₂ β₂ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelU2L2 a b α₂ β₂) p =
      laplaceKernelU2L2 a b α₂ β₂ p :=
  realLaplaceTransform_threeTerm_of_beta β₂ (-2 * (α₂ * a / β₂)) (2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2))
    ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 3) p hp
    (fun t ↦ by rw [timeKernelU2L2_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelU2L2_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelUx1L1`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{1l_1}\}(p) = U_x^{1l_1}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUx1L1 (a b α₁ β₁ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUx1L1 a b α₁ β₁) p =
      laplaceKernelUx1L1 a b α₁ β₁ p :=
  realLaplaceTransform_threeTerm_of_beta β₁ (a * α₁ / β₁ ^ 2) (a ^ 2 * α₁ ^ 2 / β₁ ^ 3)
    ((a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 4) / 2) p hp
    (fun t ↦ by rw [timeKernelUx1L1_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelUx1L1_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelUx2L1`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{2l_1}\}(p) = U_x^{2l_1}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUx2L1 (a b α₁ β₁ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUx2L1 a b α₁ β₁) p =
      laplaceKernelUx2L1 a b α₁ β₁ p :=
  realLaplaceTransform_threeTerm_of_beta β₁ (-2 * (α₁ ^ 2 * a / β₁ ^ 2))
    (-2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3))
    ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * α₁ ^ 2 * a / β₁ ^ 4) p hp
    (fun t ↦ by rw [timeKernelUx2L1_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelUx2L1_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelUx1L2`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{1l_2}\}(p) = U_x^{1l_2}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUx1L2 (a b α₂ β₂ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUx1L2 a b α₂ β₂) p =
      laplaceKernelUx1L2 a b α₂ β₂ p :=
  realLaplaceTransform_threeTerm_of_beta β₂ (-(α₂ * a / β₂ ^ 2)) (a ^ 2 * α₂ ^ 2 / β₂ ^ 3)
    (((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 4) / 2) p hp
    (fun t ↦ by rw [timeKernelUx1L2_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelUx1L2_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelUx2L2`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{2l_2}\}(p) = U_x^{2l_2}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUx2L2 (a b α₂ β₂ : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUx2L2 a b α₂ β₂) p =
      laplaceKernelUx2L2 a b α₂ β₂ p :=
  realLaplaceTransform_threeTerm_of_beta β₂ (2 * (α₂ ^ 2 * a / β₂ ^ 2))
    (-2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3))
    (α₂ ^ 2 * a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 4) p hp
    (fun t ↦ by rw [timeKernelUx2L2_def]; ring) (fun h ↦ by simp [h])
    (fun h ↦ by rw [laplaceKernelUx2L2_def]; field_simp [h]; ring)

/-- Exact unilateral real Laplace transform of `timeKernelUxL2`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{l_2}\}(p) = U_x^{l_2}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUxL2 (b : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUxL2 b) p =
      laplaceKernelUxL2 b p := by
  have h := realLaplaceTransform_threeTermTimeKernel 1 0 (b / 2) p hp
  have hcongr : EqOn (timeKernelUxL2 b)
      (fun t : ℝ ↦ 1 / Real.sqrt (Real.pi * t) + 0 + 2 * (b / 2) * Real.sqrt (t / Real.pi))
      (Ioi 0) := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    dsimp only
    rw [timeKernelUxL2_def, Real.sqrt_mul Real.pi_pos.le t, Real.sqrt_div ht_pos.le Real.pi]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
    rw [Real.sq_sqrt ht_pos.le]; ring
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr p, h, laplaceKernelUxL2_def]; ring

/-- Exact unilateral real Laplace transform of `timeKernelUxL1`:
$\mathcal{L}_{\mathbb{R}}\{u_x^{l_1}\}(p) = U_x^{l_1}(p)$ for `p > 0`. -/
theorem realLaplaceTransform_timeKernelUxL1 (b : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (timeKernelUxL1 b) p =
      laplaceKernelUxL1 b p :=
  realLaplaceTransform_timeKernelUxL2 b hp

end Papers.arxiv_2305_12911
