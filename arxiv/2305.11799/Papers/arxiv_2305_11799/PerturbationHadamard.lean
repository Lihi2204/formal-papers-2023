module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import Papers.arxiv_2305_11799.PerturbationPullback
public import Papers.arxiv_2305_11799.PerturbationSpectralGap

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2305_11799.ConstantWidthPullback

/-!
# Hadamard Matrix, First-Order Shape Bilinear Form, and Weighted `L²` Bounds (`arXiv:2305.11799`)

Formalizes the `2 × 2` Hadamard shape-derivative matrix `M` (`\eqref{eq:matrix}`), the
first-order Hadamard bilinear form `hadamardBilin` on `W^{1,2}(Q)`, its evaluation on the
eigenbasis `{u₁, u₂}` of `μ₂(Q) = μ₃(Q) = π²`, and the linear expansion and uniform bounds for
the pullback `L²` bilinear form `b_t`, for Section 5 of `arXiv:2305.11799v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.hadamardMatrix`, `hadamardMatrix_eq_diag`,
  `hadamardMatrix_alpha_ineq`: Hadamard shape-derivative matrix `\eqref{eq:matrix}`,
  diagonalization `diag(-α₁, -α₂)`, and `0 < α₁ < α₂`.
* `Papers.arxiv_2305_11799.hadamardBilin`: first-order shape-derivative bilinear form on
  `W^{1,2}(Q)`.

## Source correspondence

Corresponds to Section 5 (`\eqref{eq:matrix}`, `main.tex:966-995`) of
`main.tex` (`arXiv:2305.11799v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
  NeumannSpectrum
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real Topology

section HadamardMatrixSection

/-- The `2 × 2` Hadamard shape-derivative matrix `M` associated with the normal perturbation
`χ(x, 0) = (0, -f(x))` on `Γ₁ = [0, 1] × {0}` (`main.tex:969-989`). -/
def hadamardMatrix (f : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x,
     -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x;
     -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x,
     -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x]

/-- Definitional unfolding of `hadamardMatrix`. -/
theorem hadamardMatrix_def (f : ℝ → ℝ) : hadamardMatrix f =
    !![-2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x,
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x;
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x,
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x] := by
  exact rfl

@[simp] theorem hadamardMatrix_apply (f : ℝ → ℝ) : hadamardMatrix f =
    !![-2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x,
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x;
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x,
       -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x] := by
  exact rfl

private theorem integral_cos_pi_mul_eq_zero_of_symm {f : ℝ → ℝ}
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x = 0 := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x : ℝ ↦ Real.cos (Real.pi * x) * f x) (1 : ℝ)
  simp only [sub_self, sub_zero] at h1
  have hcongr : ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * (1 - x)) * f (1 - x) =
      -(∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hcos : Real.cos (Real.pi * (1 - x)) = -Real.cos (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.cos_pi_sub]
    rw [hcos, hsym x hx]; ring
  linarith

/-- Under midpoint symmetry `f(1 - x) = f(x)` on `[0, 1]`, the Hadamard matrix diagonalizes to
`diag(-2π² ∫₀¹ cos(2π x) f(x) dx, -2π² ∫₀¹ f(x) dx)` (`\eqref{eq:matrix}`). -/
theorem hadamardMatrix_eq_diag {f : ℝ → ℝ} (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) :
    hadamardMatrix f =
      !![-2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x, 0;
         0, -2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x] := by
  rw [hadamardMatrix_apply, integral_cos_pi_mul_eq_zero_of_symm hsym, mul_zero]

private theorem cos_two_pi_pos_of_mem_supp {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 4) ∪ Ioo (3 / 4) 1) :
    0 < Real.cos (2 * Real.pi * x) := by
  rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  · have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * x - 2 * Real.pi) := by
      rw [Real.cos_sub_two_pi]
    rw [hcos]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]

private theorem cos_two_pi_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.cos (2 * Real.pi * x) < 1 := by
  rcases lt_trichotomy (2 * Real.pi * x) Real.pi with h | h | h
  · have hsin : 0 < Real.sin (2 * Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx.1]) h
    have hsq : Real.cos (2 * Real.pi * x) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x), sq_pos_of_pos hsin]
    by_contra hge; push Not at hge
    nlinarith [Real.cos_le_one (2 * Real.pi * x)]
  · rw [h, Real.cos_pi]; norm_num
  · have hsin : 0 < Real.sin (2 * Real.pi - 2 * Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx.2]) (by linarith)
    have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi - 2 * Real.pi * x) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos]
    have hsq : Real.cos (2 * Real.pi - 2 * Real.pi * x) ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi - 2 * Real.pi * x), sq_pos_of_pos hsin]
    by_contra hge; push Not at hge
    nlinarith [Real.cos_le_one (2 * Real.pi - 2 * Real.pi * x)]

/-- When `f ≥ 0` on `[0, 1]`, `f(x₀) ≠ 0` at some `x₀ ∈ (0, 1)`, and
`tsupport f ⊆ (0, 1/4) ∪ (3/4, 1)`, the negated diagonal entries satisfy `0 < α₁ < α₂`
(`main.tex:990-999`). -/
theorem hadamardMatrix_alpha_ineq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (hsupp : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    let α₂ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x
    0 < α₁ ∧ α₁ < α₂ := by
  intro α₁ α₂
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hx₀_supp : x₀ ∈ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1 := hsupp (subset_tsupport f hx₀_ne)
  have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hnn x₀ (Ioo_subset_Icc_self hx₀)) hx₀_ne.symm
  have hpi2 : 0 < 2 * Real.pi ^ 2 := by positivity
  have hI₁ : 0 < ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x := by
    have hc : ContinuousOn (fun x ↦ Real.cos (2 * Real.pi * x) * f x) (Icc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).mul hf
    refine intervalIntegral.integral_pos zero_lt_one hc (fun x hx ↦ ?_)
      ⟨x₀, Ioo_subset_Icc_self hx₀, mul_pos (cos_two_pi_pos_of_mem_supp hx₀_supp) hx₀_pos⟩
    by_cases hxt : x ∈ tsupport f
    · exact mul_nonneg (cos_two_pi_pos_of_mem_supp (hsupp hxt)).le
        (hnn x (Ioc_subset_Icc_self hx))
    · have hfx0 : f x = 0 := Function.notMem_support.mp fun hs ↦ hxt (subset_tsupport f hs)
      simp [hfx0]
  have hI_diff : 0 < ∫ x in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * x)) * f x := by
    have hc : ContinuousOn (fun x ↦ (1 - Real.cos (2 * Real.pi * x)) * f x) (Icc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).mul hf
    refine intervalIntegral.integral_pos zero_lt_one hc
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
        (hnn x (Ioc_subset_Icc_self hx)))
      ⟨x₀, Ioo_subset_Icc_self hx₀,
        mul_pos (sub_pos.mpr (cos_two_pi_lt_one_of_mem_Ioo hx₀)) hx₀_pos⟩
  have hsub_eq : α₂ - α₁ = 2 * Real.pi ^ 2 *
      ∫ x in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * x)) * f x := by
    have hc1 : IntervalIntegrable (fun x ↦ Real.cos (2 * Real.pi * x) * f x) volume 0 1 :=
      ((Continuous.continuousOn (by fun_prop)).mul hf).intervalIntegrable_of_Icc zero_le_one
    have hc2 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
    dsimp only [α₁, α₂]
    rw [← mul_sub, ← intervalIntegral.integral_sub hc2 hc1]
    have hrew : (fun x : ℝ ↦ (1 - Real.cos (2 * Real.pi * x)) * f x) =
        fun x ↦ f x - Real.cos (2 * Real.pi * x) * f x := funext fun x ↦ by ring
    rw [hrew]
  exact ⟨mul_pos hpi2 hI₁, sub_pos.mp (hsub_eq ▸ mul_pos hpi2 hI_diff)⟩

end HadamardMatrixSection

section HadamardBilinearAndExpansions

/-- Finite-measure witness for `volume.restrict (unitSquareOpen : Set E2)`. -/
theorem isFiniteMeasure_unitSquareOpen :
    IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) := by
  rw [isFiniteMeasure_restrict, volume_unitSquareOpen_eq_one]; exact ENNReal.one_ne_top

/-- The constant Sobolev function `1 : W^{1,2}(Q)`. -/
def constOneW1p : W1p volume unitSquareOpen 2 :=
  have : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) :=
    isFiniteMeasure_unitSquareOpen
  W1p.const (1 : ℝ)

/-- The gradient of `constOneW1p` vanishes in `L²(Q)`. -/
theorem gradient_constOneW1p : W1p.gradient constOneW1p = 0 :=
  have : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) :=
    isFiniteMeasure_unitSquareOpen
  W1p.gradient_const (1 : ℝ)

/-- `constOneW1p` has value `1` a.e. on `unitSquareOpen`. -/
theorem value_constOneW1p_ae :
    (W1p.value constOneW1p : E2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun _ ↦ (1 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) :=
    isFiniteMeasure_unitSquareOpen
  have h1 := W1p.value_const (mu := volume) (Omega := unitSquareOpen) (p := 2) (1 : ℝ)
  have h2 := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (unitSquareOpen : Set E2)) (1 : ℝ)
  exact (ae_restrict_mem unitSquareOpen.isOpen.measurableSet).mp
    (h2.mono fun x hx _ ↦ by dsimp only [constOneW1p]; rw [h1]; exact hx)

/-- Orthonormality of `{constOneW1p, squareEig1W1p, squareEig2W1p}` in `L²(Q)`. -/
theorem unitSquare_basis_inner :
    let μQ := volume.restrict (unitSquareOpen : Set E2)
    let x₀ : Lp ℝ 2 μQ := W1p.value constOneW1p
    let x₁ : Lp ℝ 2 μQ := W1p.value squareEig1W1p
    let x₂ : Lp ℝ 2 μQ := W1p.value squareEig2W1p
    ⟪x₀, x₀⟫_ℝ = 1 ∧ ⟪x₀, x₁⟫_ℝ = 0 ∧ ⟪x₀, x₂⟫_ℝ = 0 ∧
      ⟪x₁, x₁⟫_ℝ = 1 ∧ ⟪x₁, x₂⟫_ℝ = 0 ∧ ⟪x₂, x₂⟫_ℝ = 1 := by
  intro μQ x₀ x₁ x₂
  have : IsFiniteMeasure μQ := isFiniteMeasure_unitSquareOpen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₀ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ] fun _ ↦ (1 : ℝ) :=
      value_constOneW1p_ae.mono fun y hy ↦ by
        dsimp only [x₀]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [L2.inner_def, integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real,
      volume_unitSquareOpen_eq_one, ENNReal.toReal_one, one_mul]
  · have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₁ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ] squareEig1 :=
      value_constOneW1p_ae.mp (value_squareEig1W1p_ae.mono fun y hy1 hy0 ↦ by
        dsimp only [x₀, x₁]; rw [hy0, hy1]; simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1]
  · have hae : (fun y : E2 ↦ ⟪(x₀ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ] squareEig2 :=
      value_constOneW1p_ae.mp (value_squareEig2W1p_ae.mono fun y hy2 hy0 ↦ by
        dsimp only [x₀, x₂]; rw [hy0, hy2]; simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig2]
  · have hae : (fun y : E2 ↦ ⟪(x₁ : E2 → ℝ) y, (x₁ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ]
        fun y ↦ squareEig1 y ^ 2 :=
      value_squareEig1W1p_ae.mono fun y hy ↦ by
        dsimp only [x₁]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1_sq]
  · have hae : (fun y : E2 ↦ ⟪(x₁ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ]
        fun y ↦ squareEig1 y * squareEig2 y :=
      value_squareEig1W1p_ae.mp (value_squareEig2W1p_ae.mono fun y hy2 hy1 ↦ by
        dsimp only [x₁, x₂]; rw [hy1, hy2]; simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig1_mul_squareEig2]
  · have hae : (fun y : E2 ↦ ⟪(x₂ : E2 → ℝ) y, (x₂ : E2 → ℝ) y⟫_ℝ) =ᵐ[μQ]
        fun y ↦ squareEig2 y ^ 2 :=
      value_squareEig2W1p_ae.mono fun y hy ↦ by
        dsimp only [x₂]; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [L2.inner_def, integral_congr_ae hae, integral_squareEig2_sq]

/-- Cauchy–Schwarz bound `∫ ‖g x‖ * ‖h x‖ ∂μ ≤ ‖g‖ * ‖h‖` in `L²`. -/
theorem integral_norm_mul_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (g h : Lp E 2 μ) :
    (∫ x, ‖g x‖ * ‖h x‖ ∂μ) ≤ ‖g‖ * ‖h‖ := by
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  let nh : Lp ℝ 2 μ := (Lp.memLp h).norm.toLp (fun x ↦ ‖h x‖)
  have h1 : (∫ x, ‖g x‖ * ‖h x‖ ∂μ) = ⟪ng, nh⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with x hg hh
    dsimp only [ng, nh]; rw [hg, hh, RCLike.inner_apply, conj_trivial, mul_comm]
  have hng : ‖ng‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm (⇑g)]
    exact Lp.aestronglyMeasurable g
  have hnh : ‖nh‖ = ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp h).norm.coeFn_toLp,
      eLpNorm_norm (⇑h)]
    exact Lp.aestronglyMeasurable h
  rw [h1, ← hng, ← hnh]; exact real_inner_le_norm _ _

private theorem abs_inner_perturbBMatrix_le {f η : ℝ → ℝ} {Mf Mf' Mη Mη' : ℝ}
    (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη') (u v y : E2) :
    |⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ u.ofLp), v⟫_ℝ| ≤
      2 * (Mf * Mη' + Mf' * Mη) * (‖u‖ * ‖v‖) := by
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMf'_nn : 0 ≤ Mf' := (abs_nonneg _).trans (hMf' 0)
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have ha0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)
  have ha1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (1 : Fin 2)
  have hb0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  have hb1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)
  have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
    rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
  have hq : |deriv f (y 0) * η (y 1)| ≤ Mf' * Mη := by
    rw [abs_mul]; exact mul_le_mul (hMf' _) (hMη _) (abs_nonneg _) hMf'_nn
  have hinner : ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ u.ofLp), v⟫_ℝ =
      -(f (y 0) * deriv η (y 1)) * (u 0 * v 0) +
        (deriv f (y 0) * η (y 1)) * (u 1 * v 0 + u 0 * v 1) +
        (f (y 0) * deriv η (y 1)) * (u 1 * v 1) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, dotProduct]; ring
  have h00 : |u 0 * v 0| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul ha0 hb0 (abs_nonneg _) (norm_nonneg _)
  have h10 : |u 1 * v 0| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul ha1 hb0 (abs_nonneg _) (norm_nonneg _)
  have h01 : |u 0 * v 1| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul ha0 hb1 (abs_nonneg _) (norm_nonneg _)
  have h11 : |u 1 * v 1| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (norm_nonneg _)
  rw [hinner]
  calc |-(f (y 0) * deriv η (y 1)) * (u 0 * v 0) +
        (deriv f (y 0) * η (y 1)) * (u 1 * v 0 + u 0 * v 1) +
        (f (y 0) * deriv η (y 1)) * (u 1 * v 1)|
      ≤ (|f (y 0) * deriv η (y 1)| * |u 0 * v 0| +
          |deriv f (y 0) * η (y 1)| * (|u 1 * v 0| + |u 0 * v 1|)) +
          |f (y 0) * deriv η (y 1)| * |u 1 * v 1| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_neg]
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        · rw [abs_mul]
    _ ≤ (Mf * Mη' * (‖u‖ * ‖v‖) + Mf' * Mη * (2 * (‖u‖ * ‖v‖))) + Mf * Mη' * (‖u‖ * ‖v‖) := by
        gcongr; linarith
    _ = 2 * (Mf * Mη' + Mf' * Mη) * (‖u‖ * ‖v‖) := by ring

/-- Integrability on `Q` of the first-order Hadamard integrand (`B`-term + `π² p u v`). -/
theorem integrable_hadamard {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    Integrable (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)))
      (volume.restrict (unitSquareOpen : Set E2)) := by
  let μQ := volume.restrict (unitSquareOpen : Set E2)
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hp_cont : Continuous (fun y : E2 ↦ f (y 0) * deriv η (y 1)) := by
    have := hf.continuous; have := hη.continuous_deriv (by simp); fun_prop
  have hq_cont : Continuous (fun y : E2 ↦ deriv f (y 0) * η (y 1)) := by
    have := hf.continuous_deriv (by simp); have := hη.continuous; fun_prop
  have hB_meas : AEStronglyMeasurable (fun y : E2 ↦
      ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
        W1p.gradient v y⟫_ℝ) μQ := by
    have hexp : (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
          W1p.gradient v y⟫_ℝ) =
        fun y ↦ -(f (y 0) * deriv η (y 1)) * ((W1p.gradient u y) 0 * (W1p.gradient v y) 0) +
          (deriv f (y 0) * η (y 1)) * ((W1p.gradient u y) 1 * (W1p.gradient v y) 0 +
            (W1p.gradient u y) 0 * (W1p.gradient v y) 1) +
          (f (y 0) * deriv η (y 1)) * ((W1p.gradient u y) 1 * (W1p.gradient v y) 1) := by
      ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, dotProduct]; ring
    rw [hexp]
    have hgu0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u)))
    have hgu1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u)))
    have hgv0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient v)))
    have hgv1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient v)))
    exact (((hp_cont.aestronglyMeasurable.neg.mul (hgu0.mul hgv0)).add
      (hq_cont.aestronglyMeasurable.mul ((hgu1.mul hgv0).add (hgu0.mul hgv1)))).add
      (hp_cont.aestronglyMeasurable.mul (hgu1.mul hgv1)))
  have hB_int : Integrable (fun y : E2 ↦
      ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
        W1p.gradient v y⟫_ℝ) μQ :=
    (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).const_mul (2 * (Mf * Mη' + Mf' * Mη))).mono' hB_meas
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_inner_perturbBMatrix_le hMf hMf' hMη hMη' (W1p.gradient u y) (W1p.gradient v y) y)
  have hP_int : Integrable (fun y : E2 ↦
      Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))) μQ := by
    refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).const_mul (Real.pi ^ 2 * (Mf * Mη'))).mono' ?_ ?_
    · exact ((hp_cont.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (W1p.value u)).mul
          (Lp.aestronglyMeasurable (W1p.value v)))).const_mul _)
    · refine .of_forall fun y ↦ ?_
      have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
        rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
      calc ‖Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))‖
          = Real.pi ^ 2 * (|f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖)) := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
        _ ≤ Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
            rw [mul_assoc (Real.pi ^ 2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp (by positivity)) (sq_nonneg Real.pi)
  exact hB_int.add hP_int

/-- First-order Hadamard bilinear form
`H(u, v) = ∫_Q (⟨B(y) ∇u(y), ∇v(y)⟩ + π² f(y₀) η'(y₁) u(y) v(y)) dy` on `W^{1,2}(Q)`. -/
@[expose] def hadamardBilin {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη') :
    LinearMap.BilinForm ℝ (W1p volume unitSquareOpen 2) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∫ y in (unitSquareOpen : Set E2),
      ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ +
        Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)))
    (fun u₁ u₂ v ↦ by
      have hae : (fun y : E2 ↦
          ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient (u₁ + u₂) y).ofLp),
            W1p.gradient v y⟫_ℝ +
            Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
              (W1p.value (u₁ + u₂) y * W1p.value v y))) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
          fun y ↦ (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u₁ y).ofLp),
              W1p.gradient v y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u₁ y * W1p.value v y))) +
            (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u₂ y).ofLp),
              W1p.gradient v y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u₂ y * W1p.value v y))) := by
        have hg : W1p.gradient (u₁ + u₂) = W1p.gradient u₁ + W1p.gradient u₂ := by
          simp only [← W1p.gradientL_apply, map_add]
        have hv : W1p.value (u₁ + u₂) = W1p.value u₁ + W1p.value u₂ := by
          simp only [← W1p.valueL_apply, map_add]
        filter_upwards [Lp.coeFn_add (W1p.gradient u₁) (W1p.gradient u₂),
          Lp.coeFn_add (W1p.value u₁) (W1p.value u₂)] with y hyg hyv
        rw [hg, hv, hyg, hyv, Pi.add_apply, Pi.add_apply]
        have hm : WithLp.toLp 2 (perturbBMatrix f η y *ᵥ
            (W1p.gradient u₁ y + W1p.gradient u₂ y).ofLp) =
            WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u₁ y).ofLp) +
              WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u₂ y).ofLp) := by
          ext i; simp [Matrix.mulVec_add]
        rw [hm, inner_add_left]; ring
      rw [integral_congr_ae hae, integral_add (integrable_hadamard hf hη hMf hMf' hMη hMη' u₁ v)
        (integrable_hadamard hf hη hMf hMf' hMη hMη' u₂ v)])
    (fun c u v ↦ by
      have hae : (fun y : E2 ↦
          ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient (c • u) y).ofLp),
            W1p.gradient v y⟫_ℝ +
            Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
              (W1p.value (c • u) y * W1p.value v y))) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
          fun y ↦ c * (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
              W1p.gradient v y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))) := by
        have hg : W1p.gradient (c • u) = c • W1p.gradient u := by
          simp only [← W1p.gradientL_apply, map_smul]
        have hv : W1p.value (c • u) = c • W1p.value u := by
          simp only [← W1p.valueL_apply, map_smul]
        filter_upwards [Lp.coeFn_smul c (W1p.gradient u),
          Lp.coeFn_smul c (W1p.value u)] with y hyg hyv
        rw [hg, hv, hyg, hyv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        have hm : WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (c • W1p.gradient u y).ofLp) =
            c • WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp) := by
          ext i; simp [Matrix.mulVec_smul]
        rw [hm, real_inner_smul_left]; ring
      rw [integral_congr_ae hae, integral_const_mul]; rfl)
    (fun u v₁ v₂ ↦ by
      have hae : (fun y : E2 ↦
          ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
            W1p.gradient (v₁ + v₂) y⟫_ℝ +
            Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
              (W1p.value u y * W1p.value (v₁ + v₂) y))) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
          fun y ↦ (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
              W1p.gradient v₁ y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v₁ y))) +
            (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
              W1p.gradient v₂ y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v₂ y))) := by
        have hg : W1p.gradient (v₁ + v₂) = W1p.gradient v₁ + W1p.gradient v₂ := by
          simp only [← W1p.gradientL_apply, map_add]
        have hv : W1p.value (v₁ + v₂) = W1p.value v₁ + W1p.value v₂ := by
          simp only [← W1p.valueL_apply, map_add]
        filter_upwards [Lp.coeFn_add (W1p.gradient v₁) (W1p.gradient v₂),
          Lp.coeFn_add (W1p.value v₁) (W1p.value v₂)] with y hyg hyv
        rw [hg, hv, hyg, hyv, Pi.add_apply, Pi.add_apply, inner_add_right]; ring
      rw [integral_congr_ae hae, integral_add (integrable_hadamard hf hη hMf hMf' hMη hMη' u v₁)
        (integrable_hadamard hf hη hMf hMf' hMη hMη' u v₂)])
    (fun c u v ↦ by
      have hae : (fun y : E2 ↦
          ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
            W1p.gradient (c • v) y⟫_ℝ +
            Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
              (W1p.value u y * W1p.value (c • v) y))) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
          fun y ↦ c * (⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp),
              W1p.gradient v y⟫_ℝ +
              Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))) := by
        have hg : W1p.gradient (c • v) = c • W1p.gradient v := by
          simp only [← W1p.gradientL_apply, map_smul]
        have hv : W1p.value (c • v) = c • W1p.value v := by
          simp only [← W1p.valueL_apply, map_smul]
        filter_upwards [Lp.coeFn_smul c (W1p.gradient v),
          Lp.coeFn_smul c (W1p.value v)] with y hyg hyv
        rw [hg, hv, hyg, hyv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          real_inner_smul_right]; ring
      rw [integral_congr_ae hae, integral_const_mul]; rfl)

/-- Definitional unfolding of `hadamardBilin`. -/
theorem hadamardBilin_def {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    hadamardBilin hf hη hMf hMf' hMη hMη' u v = ∫ y in (unitSquareOpen : Set E2),
      ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ +
        Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)) := rfl

@[simp] theorem hadamardBilin_apply {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    hadamardBilin hf hη hMf hMf' hMη hMη' u v = ∫ y in (unitSquareOpen : Set E2),
      ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ +
        Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)) := rfl

/-- Symmetry of the first-order Hadamard bilinear form. -/
theorem hadamardBilin_symm {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    hadamardBilin hf hη hMf hMf' hMη hMη' u v =
      hadamardBilin hf hη hMf hMf' hMη hMη' v u := by
  simp only [hadamardBilin_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two, dotProduct]; ring

/-- Cauchy–Schwarz bound on `hadamardBilin u v` in terms of `‖∇u‖, ‖∇v‖, ‖u‖, ‖v‖`. -/
theorem hadamardBilin_le {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    |hadamardBilin hf hη hMf hMf' hMη hMη' u v| ≤
      2 * (Mf * Mη' + Mf' * Mη) * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ +
        Real.pi ^ 2 * (Mf * Mη') * ‖W1p.value u‖ * ‖W1p.value v‖ := by
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hhi1 : Integrable (fun y : E2 ↦
      2 * (Mf * Mη' + Mf' * Mη) * (‖W1p.gradient u y‖ * ‖W1p.gradient v y‖))
      (volume.restrict (unitSquareOpen : Set E2)) :=
    ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).const_mul _
  have hhi2 : Integrable (fun y : E2 ↦
      Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖))
      (volume.restrict (unitSquareOpen : Set E2)) :=
    ((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).const_mul _
  simp only [hadamardBilin_apply]
  have hint_bnd : (∫ y in (unitSquareOpen : Set E2),
      |⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ +
        Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))|) ≤
      ∫ y in (unitSquareOpen : Set E2),
        2 * (Mf * Mη' + Mf' * Mη) * (‖W1p.gradient u y‖ * ‖W1p.gradient v y‖) +
          Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
    refine integral_mono_ae (integrable_hadamard hf hη hMf hMf' hMη hMη' u v).abs
      (hhi1.add hhi2) (.of_forall fun y ↦ ?_)
    have hB_bd :=
      abs_inner_perturbBMatrix_le hMf hMf' hMη hMη' (W1p.gradient u y) (W1p.gradient v y) y
    have hP_bd : |Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))| ≤
        Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
      have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
        rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
      calc |Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))|
          = Real.pi ^ 2 * (|f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖)) := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
        _ ≤ Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
            rw [mul_assoc (Real.pi ^ 2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp (by positivity)) (sq_nonneg Real.pi)
    exact (abs_add_le _ _).trans (add_le_add hB_bd hP_bd)
  have hsplit : (∫ y in (unitSquareOpen : Set E2),
      2 * (Mf * Mη' + Mf' * Mη) * (‖W1p.gradient u y‖ * ‖W1p.gradient v y‖) +
        Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖)) =
      2 * (Mf * Mη' + Mf' * Mη) *
          (∫ y in (unitSquareOpen : Set E2), ‖W1p.gradient u y‖ * ‖W1p.gradient v y‖) +
        Real.pi ^ 2 * (Mf * Mη') *
          (∫ y in (unitSquareOpen : Set E2), ‖W1p.value u y‖ * ‖W1p.value v y‖) := by
    rw [integral_add hhi1 hhi2, integral_const_mul, integral_const_mul]
  have h1 := integral_norm_mul_le (W1p.gradient u) (W1p.gradient v)
  have h2 := integral_norm_mul_le (W1p.value u) (W1p.value v)
  have hMf_nn' : 0 ≤ Mf * Mη' := mul_nonneg hMf_nn ((abs_nonneg _).trans (hMη' 0))
  have hMq_nn : 0 ≤ Mf' * Mη :=
    mul_nonneg ((abs_nonneg _).trans (hMf' 0)) ((abs_nonneg _).trans (hMη 0))
  calc |∫ y in (unitSquareOpen : Set E2), _|
      ≤ ∫ y in (unitSquareOpen : Set E2), |_| := abs_integral_le_integral_abs
    _ ≤ 2 * (Mf * Mη' + Mf' * Mη) *
          (∫ y in (unitSquareOpen : Set E2), ‖W1p.gradient u y‖ * ‖W1p.gradient v y‖) +
        Real.pi ^ 2 * (Mf * Mη') *
          (∫ y in (unitSquareOpen : Set E2), ‖W1p.value u y‖ * ‖W1p.value v y‖) :=
        hint_bnd.trans_eq hsplit
    _ ≤ 2 * (Mf * Mη' + Mf' * Mη) * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) +
          Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u‖ * ‖W1p.value v‖) := by gcongr
    _ = 2 * (Mf * Mη' + Mf' * Mη) * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ +
          Real.pi ^ 2 * (Mf * Mη') * ‖W1p.value u‖ * ‖W1p.value v‖ := by ring

private theorem integral_deriv_eta_eq_neg_one {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    ∫ y in (0 : ℝ)..1, deriv η y = -1 := by
  have hη1 : η 1 = 0 :=
    Function.notMem_support.mp fun hs ↦ by linarith [(hηsupp (subset_tsupport η hs)).2]
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt η (deriv η y) y := fun y _ ↦
    ((hη.differentiable (by simp)).differentiableAt).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hη.continuous_deriv (by simp)).intervalIntegrable 0 1), hη1, hη0]
  norm_num

/-- Restriction of `hadamardBilin` to the eigenspace basis `{u₁, u₂}` equals `hadamardMatrix f`.
-/
theorem hadamardBilin_eigs {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2))
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη') :
    let H := hadamardBilin hf hη hMf hMf' hMη hMη'
    H squareEig1W1p squareEig1W1p = hadamardMatrix f 0 0 ∧
      H squareEig1W1p squareEig2W1p = hadamardMatrix f 0 1 ∧
      H squareEig2W1p squareEig1W1p = hadamardMatrix f 1 0 ∧
      H squareEig2W1p squareEig2W1p = hadamardMatrix f 1 1 := by
  intro H
  have hfc := hf.continuous; have hf'c := hf.continuous_deriv (by simp)
  have hηc := hη.continuous; have hη'c := hη.continuous_deriv (by simp)
  have hη_int := integral_deriv_eta_eq_neg_one hη hη0 hηsupp
  have h00 : H squareEig1W1p squareEig1W1p = hadamardMatrix f 0 0 := by
    simp only [H, hadamardBilin_apply]
    have hae : (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient squareEig1W1p y).ofLp),
          W1p.gradient squareEig1W1p y⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
            (W1p.value squareEig1W1p y * W1p.value squareEig1W1p y))) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ (2 * Real.pi ^ 2) * ((Real.cos (2 * Real.pi * y 0) * f (y 0)) * deriv η (y 1)) := by
      filter_upwards [gradient_squareEig1W1p_ae, value_squareEig1W1p_ae] with y hgy hvy
      rw [hgy, hvy]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h2 := Real.cos_two_mul (Real.pi * y 0)
      rw [show 2 * (Real.pi * y 0) = 2 * Real.pi * y 0 by ring] at h2
      have hcs : Real.cos (Real.pi * y 0) ^ 2 - Real.sin (Real.pi * y 0) ^ 2 =
          Real.cos (2 * Real.pi * y 0) := by linarith [Real.sin_sq_add_cos_sq (Real.pi * y 0)]
      have hmid : ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ
            (!₂[-Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 0), 0] : E2).ofLp),
            !₂[-Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 0), 0]⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (squareEig1 y * squareEig1 y)) =
          Real.pi ^ 2 * Real.sqrt 2 ^ 2 * f (y 0) * deriv η (y 1) *
            (Real.cos (Real.pi * y 0) ^ 2 - Real.sin (Real.pi * y 0) ^ 2) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
          perturbBMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          squareEig1_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hmid, hsq, hcs]; ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_unitSquareOpen_prod (f := fun x ↦ Real.cos (2 * Real.pi * x) * f x) (g := deriv η)
        ((Continuous.continuousOn (by fun_prop)).mul hfc.continuousOn) hη'c.continuousOn,
      hη_int, hadamardMatrix_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]; ring
  have h11 : H squareEig2W1p squareEig2W1p = hadamardMatrix f 1 1 := by
    simp only [H, hadamardBilin_apply]
    have hae : (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient squareEig2W1p y).ofLp),
          W1p.gradient squareEig2W1p y⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
            (W1p.value squareEig2W1p y * W1p.value squareEig2W1p y))) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ (2 * Real.pi ^ 2) * (f (y 0) * deriv η (y 1)) := by
      filter_upwards [gradient_squareEig2W1p_ae, value_squareEig2W1p_ae] with y hgy hvy
      rw [hgy, hvy]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * y 1)
      have hmid : ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ
            (!₂[0, -Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 1)] : E2).ofLp),
            !₂[0, -Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 1)]⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (squareEig2 y * squareEig2 y)) =
          Real.pi ^ 2 * Real.sqrt 2 ^ 2 * f (y 0) * deriv η (y 1) *
            (Real.sin (Real.pi * y 1) ^ 2 + Real.cos (Real.pi * y 1) ^ 2) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
          perturbBMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          squareEig2_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hmid, hsq, hsc]; ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_unitSquareOpen_prod (f := f) (g := deriv η) hfc.continuousOn hη'c.continuousOn,
      hη_int, hadamardMatrix_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have h01 : H squareEig1W1p squareEig2W1p = hadamardMatrix f 0 1 := by
    simp only [H, hadamardBilin_apply]
    have hae : (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient squareEig1W1p y).ofLp),
          W1p.gradient squareEig2W1p y⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) *
            (W1p.value squareEig1W1p y * W1p.value squareEig2W1p y))) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ (2 * Real.pi ^ 2) * ((deriv f (y 0) * Real.sin (Real.pi * y 0)) *
            (η (y 1) * Real.sin (Real.pi * y 1))) +
          (2 * Real.pi ^ 2) * ((Real.cos (Real.pi * y 0) * f (y 0)) *
            (deriv η (y 1) * Real.cos (Real.pi * y 1))) := by
      filter_upwards [gradient_squareEig1W1p_ae, gradient_squareEig2W1p_ae,
        value_squareEig1W1p_ae, value_squareEig2W1p_ae] with y hgu1 hgu2 hvu1 hvu2
      rw [hgu1, hgu2, hvu1, hvu2]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hmid : ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ
            (!₂[-Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 0), 0] : E2).ofLp),
            !₂[0, -Real.pi * Real.sqrt 2 * Real.sin (Real.pi * y 1)]⟫_ℝ +
          Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (squareEig1 y * squareEig2 y)) =
          Real.pi ^ 2 * Real.sqrt 2 ^ 2 *
            ((deriv f (y 0) * Real.sin (Real.pi * y 0)) * (η (y 1) * Real.sin (Real.pi * y 1)) +
              (Real.cos (Real.pi * y 0) * f (y 0)) *
                (deriv η (y 1) * Real.cos (Real.pi * y 1))) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
          perturbBMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          squareEig1_apply, squareEig2_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hmid, hsq]; ring
    have hibp_f : (∫ x in (0 : ℝ)..1, deriv f x * Real.sin (Real.pi * x)) =
        -Real.pi * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x := by
      have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x ↦ Real.sin (Real.pi * x)) (u' := fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (v := f) (v' := deriv f)
        (fun x _ ↦ ((Real.hasDerivAt_sin (Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul Real.pi)).congr_deriv (by ring))
        (fun x _ ↦ ((hf.differentiable (by simp)).differentiableAt).hasDerivAt)
        ((Continuous.intervalIntegrable (by fun_prop) 0 1)) (hf'c.intervalIntegrable 0 1)
      have hpi_mul : (∫ x in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * x) * f x) =
          Real.pi * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) * f x := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
      have hrew : (fun x : ℝ ↦ Real.sin (Real.pi * x) * deriv f x) =
          fun x ↦ deriv f x * Real.sin (Real.pi * x) := funext fun x ↦ mul_comm _ _
      rw [hrew, hpi_mul] at hmul
      simp only [mul_one, mul_zero, Real.sin_pi, Real.sin_zero] at hmul
      linarith
    have hibp_η : (∫ y in (0 : ℝ)..1, deriv η y * Real.cos (Real.pi * y)) =
        -1 + Real.pi * ∫ y in (0 : ℝ)..1, η y * Real.sin (Real.pi * y) := by
      have hη1 : η 1 = 0 :=
        Function.notMem_support.mp fun hs ↦ by linarith [(hηsupp (subset_tsupport η hs)).2]
      have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun y ↦ Real.cos (Real.pi * y)) (u' := fun y ↦ -(Real.pi * Real.sin (Real.pi * y)))
        (v := η) (v' := deriv η)
        (fun y _ ↦ ((Real.hasDerivAt_cos (Real.pi * y)).comp y
          ((hasDerivAt_id y).const_mul Real.pi)).congr_deriv (by ring))
        (fun y _ ↦ ((hη.differentiable (by simp)).differentiableAt).hasDerivAt)
        ((Continuous.intervalIntegrable (by fun_prop) 0 1)) (hη'c.intervalIntegrable 0 1)
      have hpi_mul : (∫ y in (0 : ℝ)..1, -(Real.pi * Real.sin (Real.pi * y)) * η y) =
          -Real.pi * ∫ y in (0 : ℝ)..1, η y * Real.sin (Real.pi * y) := by
        simp_rw [show ∀ y, -(Real.pi * Real.sin (Real.pi * y)) * η y =
          (-Real.pi) * (η y * Real.sin (Real.pi * y)) from fun _ ↦ by ring]
        exact intervalIntegral.integral_const_mul _ _
      have hrew : (fun y : ℝ ↦ Real.cos (Real.pi * y) * deriv η y) =
          fun y ↦ deriv η y * Real.cos (Real.pi * y) := funext fun y ↦ mul_comm _ _
      rw [hrew, hpi_mul] at hmul
      simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero, hη1, hη0] at hmul
      linarith
    rw [integral_congr_ae hae,
      integral_unitSquareOpen_comb2
        (f₁ := fun x ↦ deriv f x * Real.sin (Real.pi * x))
        (g₁ := fun y ↦ η y * Real.sin (Real.pi * y))
        (f₂ := fun x ↦ Real.cos (Real.pi * x) * f x)
        (g₂ := fun y ↦ deriv η y * Real.cos (Real.pi * y))
        (hf'c.continuousOn.mul (Continuous.continuousOn (by fun_prop)))
        (hηc.continuousOn.mul (Continuous.continuousOn (by fun_prop)))
        ((Continuous.continuousOn (by fun_prop)).mul hfc.continuousOn)
        (hη'c.continuousOn.mul (Continuous.continuousOn (by fun_prop))),
      hibp_f, hibp_η, hadamardMatrix_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h10 : H squareEig2W1p squareEig1W1p = hadamardMatrix f 1 0 := by
    rw [hadamardBilin_symm, h01]; simp [hadamardMatrix_apply]
  exact ⟨h00, h01, h10, h11⟩

/-- Exact linear expansion of the pullback `L²` bilinear form `b_t`. -/
theorem weightedL2Bilin_perturb_eq {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hw : IsUniformlyBoundedPosWeight unitSquareOpen
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (u v : W1p volume unitSquareOpen 2) :
    weightedL2Bilin unitSquareOpen
        (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw u v =
      ⟪W1p.value u, W1p.value v⟫_ℝ - t * ∫ y in (unitSquareOpen : Set E2),
        f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y) := by
  let μQ := volume.restrict (unitSquareOpen : Set E2)
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hp_cont : Continuous (fun y : E2 ↦ f (y 0) * deriv η (y 1)) := by
    have := hf.continuous; have := hη.continuous_deriv (by simp); fun_prop
  have hi1 : Integrable (fun y : E2 ↦ W1p.value u y * W1p.value v y) μQ := by
    refine ((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).mono'
      ((Lp.aestronglyMeasurable (W1p.value u)).mul (Lp.aestronglyMeasurable (W1p.value v)))
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_mul]; rfl)
  have hi2 : Integrable (fun y : E2 ↦
      t * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))) μQ := by
    refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).const_mul (|t| * (Mf * Mη'))).mono'
      (((hp_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (W1p.value u)).mul
        (Lp.aestronglyMeasurable (W1p.value v))))).const_mul t) (.of_forall fun y ↦ ?_)
    have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
      rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
    calc ‖t * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))‖
        = |t| * (|f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖)) := by
          simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ |t| * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
          rw [mul_assoc |t|]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hp (by positivity)) (abs_nonneg t)
  rw [weightedL2Bilin_apply]
  have hae : (fun y : E2 ↦
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ *
        (W1p.value u y * W1p.value v y)) =ᵐ[μQ]
      fun y ↦ W1p.value u y * W1p.value v y -
        t * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)) := by
    refine .of_forall fun y ↦ ?_; dsimp only; rw [hwt y]; ring
  rw [integral_congr_ae hae, integral_sub hi1 hi2, integral_const_mul, L2.inner_def]
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Perturbation bound `|b_t(u, v) - ⟨u, v⟩_{L²}| ≤ |t| Mf Mη' ‖u‖ ‖v‖`. -/
theorem weightedL2Bilin_perturb_sub_le {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hw : IsUniformlyBoundedPosWeight unitSquareOpen
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (u v : W1p volume unitSquareOpen 2) :
    |weightedL2Bilin unitSquareOpen
        (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw u v -
        ⟪W1p.value u, W1p.value v⟫_ℝ| ≤
      |t| * (Mf * Mη') * ‖W1p.value u‖ * ‖W1p.value v‖ := by
  let μQ := volume.restrict (unitSquareOpen : Set E2)
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have hp_cont : Continuous (fun y : E2 ↦ f (y 0) * deriv η (y 1)) := by
    have := hf.continuous; have := hη.continuous_deriv (by simp); fun_prop
  have hi : Integrable (fun y : E2 ↦
      f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)) μQ := by
    refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
      (Lp.memLp (W1p.value v)).norm).const_mul (Mf * Mη')).mono'
      (hp_cont.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (W1p.value u)).mul (Lp.aestronglyMeasurable (W1p.value v))))
      (.of_forall fun y ↦ ?_)
    have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
      rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
    calc ‖f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)‖
        = |f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
          simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
  rw [weightedL2Bilin_perturb_eq hf hη hMf hMη' hw hwt u v, sub_sub_cancel_left, abs_neg, abs_mul]
  have hint : |∫ y in (unitSquareOpen : Set E2),
      f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)| ≤
      (Mf * Mη') * (‖W1p.value u‖ * ‖W1p.value v‖) := by
    calc |∫ y in (unitSquareOpen : Set E2), _|
        ≤ ∫ y in (unitSquareOpen : Set E2),
            |f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in (unitSquareOpen : Set E2),
            (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
          refine integral_mono hi.abs (((Lp.memLp (W1p.value u)).norm.integrable_mul
            (Lp.memLp (W1p.value v)).norm).const_mul (Mf * Mη')) fun y ↦ ?_
          have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
            rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
          calc |f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)|
              = |f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
                simp only [abs_mul, Real.norm_eq_abs]
            _ ≤ (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) :=
                mul_le_mul_of_nonneg_right hp (by positivity)
      _ = (Mf * Mη') * ∫ y in (unitSquareOpen : Set E2), ‖W1p.value u y‖ * ‖W1p.value v y‖ :=
          integral_const_mul _ _
      _ ≤ (Mf * Mη') * (‖W1p.value u‖ * ‖W1p.value v‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_le _ _) (by positivity)
  calc |t| * |∫ y in (unitSquareOpen : Set E2), _|
      ≤ |t| * ((Mf * Mη') * (‖W1p.value u‖ * ‖W1p.value v‖)) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg t)
    _ = |t| * (Mf * Mη') * ‖W1p.value u‖ * ‖W1p.value v‖ := by ring

/-- Two-sided quadratic coercion `(1/2) ‖u‖² ≤ b_t(u, u) ≤ (3/2) ‖u‖²` when `|t| Mf Mη' ≤ 1/2`. -/
theorem weightedL2Bilin_perturb_bounds {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (ht_bd : |t| * Mf * Mη' ≤ 1 / 2)
    (hw : IsUniformlyBoundedPosWeight unitSquareOpen
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (u : W1p volume unitSquareOpen 2) :
    (1 / 2 : ℝ) * ‖W1p.value u‖ ^ 2 ≤
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw u u ∧
    weightedL2Bilin unitSquareOpen
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw u u ≤
      (3 / 2 : ℝ) * ‖W1p.value u‖ ^ 2 := by
  have hsub := weightedL2Bilin_perturb_sub_le hf hη hMf hMη' hw hwt u u
  rw [real_inner_self_eq_norm_sq, mul_assoc (|t| * (Mf * Mη')), ← sq] at hsub
  have hle : |t| * (Mf * Mη') * ‖W1p.value u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [ht_bd]) (sq_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hsub.trans hle)
  exact ⟨by linarith, by linarith⟩

end HadamardBilinearAndExpansions

end Papers.arxiv_2305_11799
