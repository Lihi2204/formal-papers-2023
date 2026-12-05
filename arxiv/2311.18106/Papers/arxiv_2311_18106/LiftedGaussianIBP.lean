module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.LiftedGibbs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Coordinate-Wise Gaussian Integration by Parts and Chain Rules for Lifted Cascades

Establishes coordinate-wise Gaussian integration by parts on `gaussVecCascade N` for smooth
functionals of shifted two-level energy tables, evaluates `liftedZDerivTerm` at every hierarchy
level `p : Fin r` and coordinate `α : Fin N` in terms of `liftedExpect`, `liftedExpectSameRow`, and
`liftedExpect2`, proves the chain rule `hasDerivAt_liftedCascade_comp` (together with coordinate
and level-vector corollaries `hasDerivAt_liftedCascade_z_coord` and
`hasDerivAt_liftedCascade_z_vec`), and proves the outer quenched Gaussian integration-by-parts
differentiation formula `hasDerivAt_integral_liftedCascade_ibp` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.cascadeShift_update`,
  `Papers.arxiv_2311_18106.integral_mul_cascadeShift_eq_deriv`: coordinate decomposition of
  `cascadeShift` and Gaussian integration by parts on `gaussVecCascade N`.
- `Papers.arxiv_2311_18106.liftedZDerivTerm_eq`,
  `Papers.arxiv_2311_18106.abs_liftedZDerivTerm_le`,
  `Papers.arxiv_2311_18106.continuous_liftedZDerivTerm`: closed-form multi-replica representation,
  norm bound, and continuity of `liftedZDerivTerm`.
- `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_comp`,
  `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_z_coord`,
  `Papers.arxiv_2311_18106.hasDerivAt_liftedCascade_z_vec`: chain rule for `liftedCascade` along
  differentiable `(σ, D)` curves and single-coordinate / level-vector specializations.
- `Papers.arxiv_2311_18106.integral_outer_gaussian_ibp`,
  `Papers.arxiv_2311_18106.hasDerivAt_integral_liftedCascade_ibp`: outer Gaussian integration by
  parts and quenched parametric derivative of `liftedCascade`.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`):
- Section 3, Theorem 1, Eqs.,.
- Section 3, Theorem 2, Eqs.,,.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

section GaussianIBPAndChainRules

private lemma prodExpAbs_zero {N : ℕ} (z : Fin N → ℝ) : prodExpAbs 0 z = 1 := by
  simp [prodExpAbs_eq_exp]

private lemma hasDerivAt_cascadeShift {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    {a : ℝ → Fin N → ℝ} {a' : Fin N → ℝ} {t : ℝ} (z : Fin N → ℝ) (q : Fin l × Fin l)
    (ha : ∀ α, HasDerivAt (fun u ↦ a u α) (a' α) t) :
    HasDerivAt (fun u ↦ cascadeShift V (a u) z q) (cascadeShift V a' z q) t := by
  simp only [cascadeShift_def]
  exact HasDerivAt.fun_sum fun α _ ↦
    (((ha α).mul_const (V α q)).mul_const (z α)).congr_deriv (by ring)

private lemma integral_add₃ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ z, (f₁ z + f₂ z + f₃ z) ∂μ = (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) + ∫ z, f₃ z ∂μ := by
  rw [integral_add (f := fun z ↦ f₁ z + f₂ z) (g := f₃) (h₁.add h₂) h₃,
    integral_add (f := f₁) (g := f₂) h₁ h₂]

private lemma integral_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ z, (f₁ z + f₂ z - f₃ z) ∂μ = (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) - ∫ z, f₃ z ∂μ := by
  rw [integral_sub (f := fun z ↦ f₁ z + f₂ z) (g := f₃) (h₁.add h₂) h₃,
    integral_add (f := f₁) (g := f₂) h₁ h₂]

private lemma integral_add₃_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ z, (f₁ z + f₂ z + f₃ z - f₄ z) ∂μ =
      (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) + (∫ z, f₃ z ∂μ) - ∫ z, f₄ z ∂μ := by
  rw [integral_sub (f := fun z ↦ f₁ z + f₂ z + f₃ z) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add₃ h₁ h₂ h₃]

/-- Isolating coordinate `α` in `cascadeShift V a (Function.update z α y) p`. -/
lemma cascadeShift_update {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a z : Fin N → ℝ) (α : Fin N) (y : ℝ) (p : Fin l × Fin l) :
    cascadeShift V a (Function.update z α y) p =
      cascadeShift V a (Function.update z α 0) p + y * (a α * V α p) := by
  simp only [cascadeShift_def,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ a j * V j p * Function.update z α y j) (Finset.mem_univ α),
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ a j * V j p * Function.update z α 0 j) (Finset.mem_univ α)]
  rw [Function.update_self, Function.update_self, mul_zero, zero_add]
  have hrest : ∑ j ∈ Finset.univ.erase α, a j * V j p * Function.update z α y j =
      ∑ j ∈ Finset.univ.erase α, a j * V j p * Function.update z α 0 j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]; ring

/-- Coordinate-wise Gaussian integration by parts on `gaussVecCascade N` for any smooth functional
`Ψ` of the shifted energy table `fun p ↦ D p + cascadeShift V a z p` with exponential growth. -/
lemma integral_mul_cascadeShift_eq_deriv {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (D : Fin l × Fin l → ℝ) (α : Fin N)
    (Ψ Ψ' : (Fin l × Fin l → ℝ) → ℝ)
    (hΨ_cont : Continuous Ψ) (hΨ'_cont : Continuous Ψ')
    (hderiv : ∀ D' : Fin l × Fin l → ℝ,
      HasDerivAt (fun t : ℝ ↦ Ψ (fun p ↦ D' p + t * V α p)) (Ψ' D') 0)
    {C c : ℝ} (hc : 0 ≤ c)
    (hΨ_bnd : ∀ D', |Ψ D'| ≤ C * Real.exp (c * ‖D'‖))
    (hΨ'_bnd : ∀ D', |Ψ' D'| ≤ C * Real.exp (c * ‖D'‖)) :
    (∫ z : Fin N → ℝ, z α * Ψ (fun p ↦ D p + cascadeShift V a z p) ∂gaussVecCascade N) =
      a α * ∫ z : Fin N → ℝ, Ψ' (fun p ↦ D p + cascadeShift V a z p) ∂gaussVecCascade N := by
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg (Ψ 0)).trans (hΨ_bnd 0)
    simpa using h0
  have hnorm_shift (z : Fin N → ℝ) :
      Real.exp (c * ‖fun p ↦ D p + cascadeShift V a z p‖) ≤
        Real.exp (c * ‖D‖) * prodExpAbs (c * ‖a‖ * ‖V‖) z := by
    rw [prodExpAbs_eq_exp, ← Real.exp_add]
    have h1 : ‖fun p ↦ D p + cascadeShift V a z p‖ ≤ ‖D‖ + ‖a‖ * ‖V‖ * vecAbsSum z :=
      (norm_add_le D (fun p ↦ cascadeShift V a z p)).trans
        (add_le_add le_rfl (norm_cascadeShift_le V a z))
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hc])
  have hLHS_int : Integrable (fun z : Fin N → ℝ ↦
      z α * Ψ (fun p ↦ D p + cascadeShift V a z p)) (gaussVecCascade N) := by
    refine ((integrable_vecAbsSum_mul_prodExpAbs (c * ‖a‖ * ‖V‖)).const_mul
      (C * Real.exp (c * ‖D‖))).mono'
      ((continuous_apply α).mul (continuous_z_shift V a D hΨ_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hz : |z α| ≤ vecAbsSum z :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ α)
    have hΨz := (hΨ_bnd (fun p ↦ D p + cascadeShift V a z p)).trans
      (mul_le_mul_of_nonneg_left (hnorm_shift z) hC0)
    calc |z α| * |Ψ (fun p ↦ D p + cascadeShift V a z p)|
        ≤ vecAbsSum z * (C * (Real.exp (c * ‖D‖) * prodExpAbs (c * ‖a‖ * ‖V‖) z)) :=
          mul_le_mul hz hΨz (abs_nonneg _) (vecAbsSum_nonneg z)
      _ = C * Real.exp (c * ‖D‖) * (vecAbsSum z * prodExpAbs (c * ‖a‖ * ‖V‖) z) := by ring
  have hRHS_int : Integrable (fun z : Fin N → ℝ ↦
      a α * Ψ' (fun p ↦ D p + cascadeShift V a z p)) (gaussVecCascade N) := by
    refine ((integrable_prodExpAbs (c * ‖a‖ * ‖V‖)).const_mul
      (|a α| * C * Real.exp (c * ‖D‖))).mono'
      (continuous_const.mul (continuous_z_shift V a D hΨ'_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hΨ'z := (hΨ'_bnd (fun p ↦ D p + cascadeShift V a z p)).trans
      (mul_le_mul_of_nonneg_left (hnorm_shift z) hC0)
    calc |a α| * |Ψ' (fun p ↦ D p + cascadeShift V a z p)|
        ≤ |a α| * (C * (Real.exp (c * ‖D‖) * prodExpAbs (c * ‖a‖ * ‖V‖) z)) :=
          mul_le_mul_of_nonneg_left hΨ'z (abs_nonneg _)
      _ = |a α| * C * Real.exp (c * ‖D‖) * prodExpAbs (c * ‖a‖ * ‖V‖) z := by ring
  have hLHS := TauCeti.integral_integral_update_pi (fun _ : Fin N ↦ gaussianReal 0 1) α hLHS_int
  have hRHS := TauCeti.integral_integral_update_pi (fun _ : Fin N ↦ gaussianReal 0 1) α hRHS_int
  rw [← gaussVecCascade_def] at hLHS hRHS
  have h_each_z (z : Fin N → ℝ) :
      (∫ y : ℝ, Function.update z α y α *
        Ψ (fun p ↦ D p + cascadeShift V a (Function.update z α y) p) ∂gaussianReal 0 1) =
      ∫ y : ℝ, a α *
        Ψ' (fun p ↦ D p + cascadeShift V a (Function.update z α y) p) ∂gaussianReal 0 1 := by
    set D₀ : Fin l × Fin l → ℝ := fun p ↦ D p + cascadeShift V a (Function.update z α 0) p
    have hshift (y : ℝ) : (fun p ↦ D p + cascadeShift V a (Function.update z α y) p) =
        fun p ↦ D₀ p + (y * a α) * V α p := by
      ext p; rw [cascadeShift_update V a z α y p]; dsimp only [D₀]; ring
    set φ : ℝ → ℝ := fun y ↦ Ψ (fun p ↦ D p + cascadeShift V a (Function.update z α y) p)
    set φ' : ℝ → ℝ := fun y ↦ a α * Ψ' (fun p ↦ D p + cascadeShift V a (Function.update z α y) p)
    have hφ_deriv (y : ℝ) : HasDerivAt φ (φ' y) y := by
      set Dy : Fin l × Fin l → ℝ := fun p ↦ D p + cascadeShift V a (Function.update z α y) p
      have h0 : (y - y) * a α = 0 := by ring
      have hd0 : HasDerivAt (fun u : ℝ ↦ Ψ (fun p ↦ Dy p + u * V α p))
          (Ψ' Dy) ((y - y) * a α) := h0 ▸ hderiv Dy
      have hg : HasDerivAt (fun t : ℝ ↦ (t - y) * a α) (a α) y :=
        (((hasDerivAt_id y).sub_const y).mul_const (a α)).congr_deriv (by ring)
      have hcomp := hd0.comp y hg
      have hfun : ((fun u : ℝ ↦ Ψ (fun p ↦ Dy p + u * V α p)) ∘ fun t : ℝ ↦ (t - y) * a α) = φ := by
        ext t; dsimp only [φ, Dy, Function.comp_apply]; congr 1; ext p
        rw [cascadeShift_update V a z α y p, cascadeShift_update V a z α t p]; ring
      rw [hfun] at hcomp
      exact hcomp.congr_deriv (by dsimp only [φ', Dy]; ring)
    have hderiv_eq : deriv φ = φ' := funext fun y ↦ (hφ_deriv y).deriv
    have hnorm_y (y : ℝ) :
        Real.exp (c * ‖fun p ↦ D p + cascadeShift V a (Function.update z α y) p‖) ≤
          Real.exp (c * ‖D₀‖) * Real.exp ((c * |a α| * ‖V α‖) * |y|) := by
      rw [hshift y, ← Real.exp_add]
      have h1 : ‖fun p ↦ D₀ p + (y * a α) * V α p‖ ≤ ‖D₀‖ + |a α| * ‖V α‖ * |y| := by
        calc ‖fun p ↦ D₀ p + (y * a α) * V α p‖ ≤ ‖D₀‖ + ‖(y * a α) • V α‖ :=
              norm_add_le D₀ ((y * a α) • V α)
          _ = ‖D₀‖ + |a α| * ‖V α‖ * |y| := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]; ring
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hc])
    have hφ_cont : Continuous φ := by
      have heq : φ = fun y ↦ Ψ (fun p ↦ D₀ p + (y * a α) * V α p) :=
        funext fun y ↦ by dsimp only [φ]; rw [hshift y]
      rw [heq]
      exact hΨ_cont.comp (continuous_pi fun p ↦ continuous_const.add
        ((continuous_id.mul continuous_const).mul continuous_const))
    have hφ'_cont : Continuous φ' := by
      have heq : φ' = fun y ↦ a α * Ψ' (fun p ↦ D₀ p + (y * a α) * V α p) :=
        funext fun y ↦ by dsimp only [φ']; rw [hshift y]
      rw [heq]
      exact continuous_const.mul (hΨ'_cont.comp (continuous_pi fun p ↦ continuous_const.add
        ((continuous_id.mul continuous_const).mul continuous_const)))
    have hyφ_int : Integrable (fun y ↦ y * φ y) (gaussianReal 0 1) := by
      refine ((integrable_abs_mul_exp_abs_gaussianReal (c * |a α| * ‖V α‖)).const_mul
        (C * Real.exp (c * ‖D₀‖))).mono' (continuous_id.mul hφ_cont).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hφy := (hΨ_bnd _).trans (mul_le_mul_of_nonneg_left (hnorm_y y) hC0)
      calc |y| * |φ y|
          ≤ |y| * (C * (Real.exp (c * ‖D₀‖) * Real.exp ((c * |a α| * ‖V α‖) * |y|))) :=
            mul_le_mul_of_nonneg_left hφy (abs_nonneg y)
        _ = C * Real.exp (c * ‖D₀‖) * (|y| * Real.exp ((c * |a α| * ‖V α‖) * |y|)) := by ring
    have hφ'_int : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [hderiv_eq]
      refine ((integrable_exp_abs_mul_gaussianReal (c * |a α| * ‖V α‖)).const_mul
        (|a α| * C * Real.exp (c * ‖D₀‖))).mono' hφ'_cont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hφ'y := (hΨ'_bnd _).trans (mul_le_mul_of_nonneg_left (hnorm_y y) hC0)
      calc |a α| * |Ψ' (fun p ↦ D p + cascadeShift V a (Function.update z α y) p)|
          ≤ |a α| * (C * (Real.exp (c * ‖D₀‖) * Real.exp ((c * |a α| * ‖V α‖) * |y|))) :=
            mul_le_mul_of_nonneg_left hφ'y (abs_nonneg _)
        _ = |a α| * C * Real.exp (c * ‖D₀‖) * Real.exp ((c * |a α| * ‖V α‖) * |y|) := by ring
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
      (fun y ↦ (hφ_deriv y).differentiableAt) hyφ_int hφ'_int
    rw [hderiv_eq] at hibp
    simpa only [Function.update_self, φ, φ'] using hibp
  rw [← hLHS, integral_congr_ae (ae_of_all _ h_each_z), hRHS, integral_const_mul]

/-- Gaussian integration by parts for `liftedZDerivTerm` at every level `p : Fin r` and
coordinate `α : Fin N`. -/
theorem liftedZDerivTerm_eq {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (p : Fin r) (α : Fin N) :
    liftedZDerivTerm N l β s V r m σ D p α =
      s * β ^ 2 * σ p α *
        (liftedExpect N l β s V r m σ D (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r m σ D
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
            parisiDeltaM r m c *
              liftedExpect2 N l β s V r c m σ D (fun q₁ q₂ ↦ V α q₁ * V α q₂)
          else 0) := by
  induction r generalizing D with
  | zero => exact Fin.elim0 p
  | succ r ih =>
    set m' : Fin r → ℝ := fun j ↦ m j.succ
    have hm' : ∀ j, 0 < m' j := fun j ↦ hm j.succ
    set σ' : Fin r → Fin N → ℝ := fun j ↦ σ j.succ
    set V_1 : Fin l × Fin l → ℝ := fun q ↦ V α q * V α q
    set V_row : Fin l → Fin l → Fin l → ℝ := fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)
    set V_2 : (Fin l × Fin l) → (Fin l × Fin l) → ℝ := fun q₁ q₂ ↦ V α q₁ * V α q₂
    set E : (Fin N → ℝ) → ℝ := fun z ↦
      Real.exp (m 0 * liftedCascade N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q))
    have hD_pos : 0 < ∫ z, E z ∂gaussVecCascade N := integral_exp_liftedCascade_pos β s V hm σ D
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rw [liftedZDerivTerm_succ, Fin.cases_zero]
      set Ψ : (Fin l × Fin l → ℝ) → ℝ := fun D' ↦
        Real.exp (m 0 * liftedCascade N l β s V r m' σ' D') *
          liftedExpect N l β s V r m' σ' D' (V α)
      set Ψ' : (Fin l × Fin l → ℝ) → ℝ := fun D' ↦
        β * (Real.exp (m 0 * liftedCascade N l β s V r m' σ' D') *
          (liftedExpect N l β s V r m' σ' D' V_1 +
            (s - 1) * liftedExpectSameRow N l β s V r m' σ' D' V_row +
            m 0 * s * liftedExpect2 N l β s V r 0 m' σ' D' V_2 -
            s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              liftedExpect2 N l β s V r c m' σ' D' V_2))
      have hX_D' : Continuous (fun D' : Fin l × Fin l → ℝ ↦
          liftedCascade N l β s V r m' σ' D') :=
        (continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id)
      have hΨ_cont : Continuous Ψ :=
        (Real.continuous_exp.comp (continuous_const.mul hX_D')).mul
          ((continuous_liftedExpect β s V hm' (V α)).comp (continuous_const.prodMk continuous_id))
      have hΨ'_cont : Continuous Ψ' :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hX_D')).mul
          (((((continuous_liftedExpect β s V hm' V_1).comp
            (continuous_const.prodMk continuous_id)).add
            (continuous_const.mul ((continuous_liftedExpectSameRow β s V hm' V_row).comp
              (continuous_const.prodMk continuous_id)))).add
            (continuous_const.mul ((continuous_liftedExpect2 β s V hm' V_2).comp
              (continuous_const.prodMk continuous_id)))).sub
            (continuous_const.mul (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
              ((continuous_liftedExpect2 β s V hm' V_2).comp
                (continuous_const.prodMk continuous_id))))))
      have hΨ_deriv (D' : Fin l × Fin l → ℝ) :
          HasDerivAt (fun t : ℝ ↦ Ψ (fun q ↦ D' q + t * V α q)) (Ψ' D') 0 := by
        have hD'0 : (fun q ↦ D' q + (0 : ℝ) * V α q) = D' := by ext q; simp
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (m 0 * liftedCascade N l β s V r m' σ'
            (fun q ↦ D' q + t * V α q)))
            (Real.exp (m 0 * liftedCascade N l β s V r m' σ' D') *
              (m 0 * s * β * liftedExpect N l β s V r m' σ' D' (V α))) 0 :=
          (((hasDerivAt_liftedCascade_add_smul β s V hm' σ' D' (V α)).const_mul (m 0)).exp
            ).congr_deriv (by rw [hD'0]; ring)
        have h2 := hasDerivAt_liftedExpect_add_smul β s V hm' σ' D' (V α) (V α)
        have hpair : liftedExpect N l β s V r m' σ' D' (V α) *
            liftedExpect N l β s V r m' σ' D' (V α) =
            liftedExpect2 N l β s V r 0 m' σ' D' V_2 := by
          rw [liftedExpect2_zero, liftedExpectPair_mul]
        refine (h1.mul h2).congr_deriv ?_
        rw [hD'0]; dsimp only [Ψ', V_1, V_row, V_2] at *; rw [← hpair]; ring
      set K₀ : ℝ := |liftedCascade N l β s V r m' σ' 0|
      set B_Ψ' : ℝ := ‖V_1‖ + |s - 1| * ‖V_row‖ + m 0 * |s| * ‖V_2‖ +
        |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m' c| * ‖V_2‖
      set C_Ψ : ℝ := Real.exp (m 0 * K₀) * (‖V α‖ + |β| * B_Ψ')
      have hB_Ψ'0 : 0 ≤ B_Ψ' :=
        add_nonneg (add_nonneg (add_nonneg (norm_nonneg V_1)
          (mul_nonneg (abs_nonneg _) (norm_nonneg V_row)))
          (mul_nonneg (mul_nonneg (hm 0).le (abs_nonneg s)) (norm_nonneg V_2)))
          (mul_nonneg (abs_nonneg s)
            (Finset.sum_nonneg fun c _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg V_2)))
      have hE_D' (D' : Fin l × Fin l → ℝ) :
          Real.exp (m 0 * liftedCascade N l β s V r m' σ' D') ≤
            Real.exp (m 0 * K₀) * Real.exp ((m 0 * |s * β|) * ‖D'‖) := by
        rw [← Real.exp_add]
        have hlip := abs_liftedCascade_sub_le β s V hm' σ' D' 0
        rw [sub_zero] at hlip
        have hle : liftedCascade N l β s V r m' σ' D' ≤ K₀ + |s * β| * ‖D'‖ := by
          dsimp only [K₀]
          linarith [le_abs_self (liftedCascade N l β s V r m' σ' D'),
            abs_sub_abs_le_abs_sub (liftedCascade N l β s V r m' σ' D')
              (liftedCascade N l β s V r m' σ' 0)]
        exact Real.exp_le_exp.mpr (by nlinarith [hm 0])
      have hibp := integral_mul_cascadeShift_eq_deriv V (σ 0) D α Ψ Ψ' hΨ_cont hΨ'_cont hΨ_deriv
        (c := m 0 * |s * β|) (C := C_Ψ) (mul_nonneg (hm 0).le (abs_nonneg _))
        (fun D' ↦ by
          dsimp only [Ψ]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 := mul_le_mul (hE_D' D') (abs_liftedExpect_le β s V hm' σ' D' (V α))
            (abs_nonneg _) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
          refine h1.trans ((?_ : Real.exp (m 0 * K₀) * Real.exp (m 0 * |s * β| * ‖D'‖) * ‖V α‖ ≤
            Real.exp (m 0 * K₀) * Real.exp (m 0 * |s * β| * ‖D'‖) *
              (‖V α‖ + |β| * B_Ψ')).trans_eq (by dsimp only [C_Ψ]; ring))
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_nonneg (abs_nonneg β) hB_Ψ'0))
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
        (fun D' ↦ by
          dsimp only [Ψ']; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hcomb : |liftedExpect N l β s V r m' σ' D' V_1 +
              (s - 1) * liftedExpectSameRow N l β s V r m' σ' D' V_row +
              m 0 * s * liftedExpect2 N l β s V r 0 m' σ' D' V_2 -
              s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
                liftedExpect2 N l β s V r c m' σ' D' V_2| ≤ B_Ψ' := by
            refine (abs_sub _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add (abs_liftedExpect_le β s V hm' σ' D' V_1) ?_)) ?_)) ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpectSameRow_le β s V hm' σ' D' V_row) (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_pos (hm 0)]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpect2_le β s V hm' σ' D' V_2) (mul_nonneg (hm 0).le (abs_nonneg s))
            · rw [abs_mul]
              refine mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
                (abs_nonneg s)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpect2_le β s V hm' σ' D' V_2) (abs_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (hE_D' D') hcomb (abs_nonneg _)
            (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) (abs_nonneg β)
          refine (h1.trans_eq (by ring :
            |β| * (Real.exp (m 0 * K₀) * Real.exp (m 0 * |s * β| * ‖D'‖) * B_Ψ') =
              Real.exp (m 0 * K₀) * Real.exp (m 0 * |s * β| * ‖D'‖) * (|β| * B_Ψ'))).trans
            ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (V α)))
              (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq
                (by dsimp only [C_Ψ]; ring)))
      have hLHS_eq : (∫ z : Fin N → ℝ, E z *
          (z α * liftedExpect N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) (V α))
            ∂gaussVecCascade N) =
          ∫ z : Fin N → ℝ, z α * Ψ (fun q ↦ D q + cascadeShift V (σ 0) z q)
            ∂gaussVecCascade N :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [Ψ, E]; ring)
      rw [hLHS_eq, hibp]
      have hInt_1 : Integrable (fun z ↦ E z *
          liftedExpect N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) V_1)
          (gaussVecCascade N) :=
        integrable_exp_liftedCascade_mul_bdd β s V hm σ D
          (continuous_z_shift V (σ 0) D
            ((continuous_liftedExpect β s V hm' V_1).comp (continuous_const.prodMk continuous_id)))
          fun z ↦ abs_liftedExpect_le β s V hm' σ' _ V_1
      have hInt_row : Integrable (fun z ↦ E z *
          liftedExpectSameRow N l β s V r m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) V_row)
          (gaussVecCascade N) :=
        integrable_exp_liftedCascade_mul_bdd β s V hm σ D
          (continuous_z_shift V (σ 0) D ((continuous_liftedExpectSameRow β s V hm' V_row).comp
            (continuous_const.prodMk continuous_id)))
          fun z ↦ abs_liftedExpectSameRow_le β s V hm' σ' _ V_row
      have hInt_2 (c : ℕ) : Integrable (fun z ↦ E z *
          liftedExpect2 N l β s V r c m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) V_2)
          (gaussVecCascade N) :=
        integrable_exp_liftedCascade_mul_bdd β s V hm σ D
          (continuous_z_shift V (σ 0) D ((continuous_liftedExpect2 β s V hm' V_2).comp
            (continuous_const.prodMk continuous_id)))
          fun z ↦ abs_liftedExpect2_le β s V hm' σ' _ V_2
      have hΨ'_split : (∫ z : Fin N → ℝ,
          Ψ' (fun q ↦ D q + cascadeShift V (σ 0) z q) ∂gaussVecCascade N) /
          (∫ z, E z ∂gaussVecCascade N) =
          β * (liftedExpect N l β s V (r + 1) m σ D V_1 +
            (s - 1) * liftedExpectSameRow N l β s V (r + 1) m σ D V_row +
            m 0 * s * liftedExpect2 N l β s V (r + 1) 1 m σ D V_2 -
            s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              liftedExpect2 N l β s V (r + 1) (c + 1) m σ D V_2) := by
        have hsum_E (z : Fin N → ℝ) :
            E z * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              liftedExpect2 N l β s V r c m' σ' (fun q ↦ D q + cascadeShift V (σ 0) z q) V_2 =
            ∑ c : Fin (r + 1), parisiDeltaM r m' c *
              (E z * liftedExpect2 N l β s V r c m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q) V_2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        have hfun : (fun z ↦ Ψ' (fun q ↦ D q + cascadeShift V (σ 0) z q)) = fun z ↦
            β * (((E z * liftedExpect N l β s V r m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q) V_1 +
              (s - 1) * (E z * liftedExpectSameRow N l β s V r m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q) V_row)) +
              (m 0 * s) * (E z * liftedExpect2 N l β s V r 0 m' σ'
                (fun q ↦ D q + cascadeShift V (σ 0) z q) V_2)) -
              s * ∑ c : Fin (r + 1), parisiDeltaM r m' c *
                (E z * liftedExpect2 N l β s V r c m' σ'
                  (fun q ↦ D q + cascadeShift V (σ 0) z q) V_2)) := by
          ext z; dsimp only [Ψ', E]; rw [← hsum_E z]; ring
        rw [hfun, integral_const_mul, mul_div_assoc,
          integral_add₃_sub hInt_1 (hInt_row.const_mul _) ((hInt_2 0).const_mul _)
            ((integrable_finsetSum Finset.univ
              fun (c : Fin (r + 1)) _ ↦ (hInt_2 c).const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun (c : Fin (r + 1)) _ ↦ (hInt_2 c).const_mul _,
          sub_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, Finset.sum_div]
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl fun (c : Fin (r + 1)) _ ↦ ?_
        rw [integral_const_mul, mul_div_assoc]; rfl
      rw [← mul_assoc, mul_div_assoc, hΨ'_split]
      have hsum_lhs : (∑ c : Fin (r + 1), parisiDeltaM r m' c *
          liftedExpect2 N l β s V (r + 1) (c + 1) m σ D V_2) =
          parisiDeltaM r m' 0 * liftedExpect2 N l β s V (r + 1) 1 m σ D V_2 +
            ∑ j : Fin r, parisiDeltaM r m' j.succ *
              liftedExpect2 N l β s V (r + 1) (j.succ + 1) m σ D V_2 := by
        rw [Fin.sum_univ_succ]; simp
      have hsum_rhs : (∑ c : Fin (r + 1 + 1), if ((0 : Fin (r + 1)) : ℕ) < (c : ℕ) then
          parisiDeltaM (r + 1) m c * liftedExpect2 N l β s V (r + 1) c m σ D V_2 else 0) =
          (parisiDeltaM r m' 0 - m 0) * liftedExpect2 N l β s V (r + 1) 1 m σ D V_2 +
            ∑ j : Fin r, parisiDeltaM r m' j.succ *
              liftedExpect2 N l β s V (r + 1) (j.succ + 1) m σ D V_2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
        rw [Fin.sum_univ_succ, parisiDeltaM_succ_one]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
        · simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.zero_lt_one, ↓reduceIte]; rfl
        · simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
            parisiDeltaM_succ_succ_of_ne_zero m (Fin.succ_ne_zero j)]; rfl
      rw [hsum_lhs, hsum_rhs]; ring
    · rw [liftedZDerivTerm_succ, Fin.cases_succ, liftedReweight_def]
      have hInt_1 : Integrable (fun z ↦ E z *
          liftedExpect N l β s V r m' σ' (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_1)
          (gaussVecCascade N) :=
        integrable_exp_liftedCascade_mul_bdd β s V hm σ D
          (continuous_z_shift V (σ 0) D
            ((continuous_liftedExpect β s V hm' V_1).comp (continuous_const.prodMk continuous_id)))
          fun z ↦ abs_liftedExpect_le β s V hm' σ' _ V_1
      have hInt_row : Integrable (fun z ↦ E z *
          liftedExpectSameRow N l β s V r m' σ' (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_row)
          (gaussVecCascade N) :=
        integrable_exp_liftedCascade_mul_bdd β s V hm σ D
          (continuous_z_shift V (σ 0) D ((continuous_liftedExpectSameRow β s V hm' V_row).comp
            (continuous_const.prodMk continuous_id)))
          fun z ↦ abs_liftedExpectSameRow_le β s V hm' σ' _ V_row
      have hInt_2 (c : Fin (r + 1)) : Integrable (fun z ↦ E z *
          (if (q : ℕ) < (c : ℕ) then parisiDeltaM r m' c *
            liftedExpect2 N l β s V r c m' σ' (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_2
          else 0)) (gaussVecCascade N) := by
        split_ifs
        · exact integrable_exp_liftedCascade_mul_bdd β s V hm σ D
            (continuous_const.mul (continuous_z_shift V (σ 0) D
              ((continuous_liftedExpect2 β s V hm' V_2).comp
                (continuous_const.prodMk continuous_id))))
            (C := |parisiDeltaM r m' c| * ‖V_2‖) fun z ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_liftedExpect2_le β s V hm' σ' _ V_2) (abs_nonneg _)
        · simp
      have hfun : (fun z ↦ E z * liftedZDerivTerm N l β s V r m' σ'
          (fun q' ↦ D q' + cascadeShift V (σ 0) z q') q α) = fun z ↦
          (s * β ^ 2 * σ q.succ α) * ((E z * liftedExpect N l β s V r m' σ'
              (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_1 +
            (s - 1) * (E z * liftedExpectSameRow N l β s V r m' σ'
              (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_row)) -
            s * ∑ c : Fin (r + 1), E z * (if (q : ℕ) < (c : ℕ) then
              parisiDeltaM r m' c * liftedExpect2 N l β s V r c m' σ'
                (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_2 else 0)) := by
        ext z; rw [ih hm' σ' _ q]; dsimp only [σ', V_1, V_row, V_2]; rw [← Finset.mul_sum]; ring
      rw [hfun, integral_const_mul, mul_div_assoc,
        integral_add_sub hInt_1 (hInt_row.const_mul _)
          ((integrable_finsetSum Finset.univ fun c _ ↦ hInt_2 c).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun c _ ↦ hInt_2 c,
        sub_div, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
      congr 1; congr 1; congr 1
      conv_rhs =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hlt : ((q.succ : ℕ) < (c.succ : ℕ)) ↔ ((q : ℕ) < (c : ℕ)) := by simp [Fin.val_succ]
      by_cases hqc : (q : ℕ) < (c : ℕ)
      · have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hqc
        have hqc' : (q.succ : ℕ) < (c.succ : ℕ) := hlt.mpr hqc
        simp only [hqc, hqc', ↓reduceIte, parisiDeltaM_succ_succ_of_ne_zero m hc0]
        have hcm : (∫ z, E z * (parisiDeltaM r m' c * liftedExpect2 N l β s V r c m' σ'
            (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_2) ∂gaussVecCascade N) =
            parisiDeltaM r m' c * ∫ z, E z * liftedExpect2 N l β s V r c m' σ'
              (fun q' ↦ D q' + cascadeShift V (σ 0) z q') V_2 ∂gaussVecCascade N := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
        rw [hcm, mul_div_assoc]; rfl
      · have hqc' : ¬ ((q.succ : ℕ) < (c.succ : ℕ)) := fun h ↦ hqc (hlt.mp h)
        simp [hqc]

lemma abs_liftedZDerivTerm_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (p : Fin r) (α : Fin N) :
    |liftedZDerivTerm N l β s V r m σ D p α| ≤
      |s * β ^ 2| * |σ p α| * ‖V‖ ^ 2 *
        (1 + |s - 1| + |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c|) := by
  rw [liftedZDerivTerm_eq β s V hm σ D p α, abs_mul, abs_mul]
  have hV_pt (q₁ q₂ : Fin l × Fin l) : |V α q₁ * V α q₂| ≤ ‖V‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ((Real.norm_eq_abs _) ▸ (norm_le_pi_norm (V α) q₁).trans (norm_le_pi_norm V α))
      ((Real.norm_eq_abs _) ▸ (norm_le_pi_norm (V α) q₂).trans (norm_le_pi_norm V α))
      (abs_nonneg _) (norm_nonneg V)
  have h1 : |liftedExpect N l β s V r m σ D (fun q ↦ V α q * V α q)| ≤ ‖V‖ ^ 2 :=
    (abs_liftedExpect_le β s V hm σ D _).trans
      ((pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun q ↦ by
        rw [Real.norm_eq_abs]; exact hV_pt q q)
  have h2 : |liftedExpectSameRow N l β s V r m σ D
      (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂))| ≤ ‖V‖ ^ 2 :=
    (abs_liftedExpectSameRow_le β s V hm σ D _).trans
      ((pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun i₁ ↦
        (pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun i₂ ↦
          (pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun p₂ ↦ by
            rw [Real.norm_eq_abs]; exact hV_pt (i₁, i₂) (i₁, p₂))
  have h3 (c : Fin (r + 1)) : |liftedExpect2 N l β s V r c m σ D
      (fun q₁ q₂ ↦ V α q₁ * V α q₂)| ≤ ‖V‖ ^ 2 :=
    (abs_liftedExpect2_le β s V hm σ D _).trans
      ((pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun q₁ ↦
        (pi_norm_le_iff_of_nonneg (sq_nonneg ‖V‖)).mpr fun q₂ ↦ by
          rw [Real.norm_eq_abs]; exact hV_pt q₁ q₂)
  have h2' : |(s - 1) * liftedExpectSameRow N l β s V r m σ D
      (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂))| ≤ |s - 1| * ‖V‖ ^ 2 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h3' : |s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
      parisiDeltaM r m c * liftedExpect2 N l β s V r c m σ D
        (fun q₁ q₂ ↦ V α q₁ * V α q₂) else 0| ≤
      |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c| * ‖V‖ ^ 2 := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)) (abs_nonneg s)
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h3 c) (abs_nonneg _)
    · rw [abs_zero]; positivity
  have hcomb : |liftedExpect N l β s V r m σ D (fun q ↦ V α q * V α q) +
      (s - 1) * liftedExpectSameRow N l β s V r m σ D
        (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
      s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
        parisiDeltaM r m c * liftedExpect2 N l β s V r c m σ D
          (fun q₁ q₂ ↦ V α q₁ * V α q₂) else 0| ≤
      ‖V‖ ^ 2 * (1 + |s - 1| + |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c|) :=
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2')) h3')).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  exact (mul_le_mul_of_nonneg_left hcomb (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by ring)

@[fun_prop] lemma continuous_liftedZDerivTerm {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (p : Fin r) (α : Fin N) :
    Continuous (fun q : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedZDerivTerm N l β s V r m q.1 q.2 p α) := by
  have heq : (fun q : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedZDerivTerm N l β s V r m q.1 q.2 p α) =
      fun q ↦ s * β ^ 2 * q.1 p α *
        (liftedExpect N l β s V r m q.1 q.2 (fun p' ↦ V α p' * V α p') +
          (s - 1) * liftedExpectSameRow N l β s V r m q.1 q.2
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
            parisiDeltaM r m c *
              liftedExpect2 N l β s V r c m q.1 q.2 (fun q₁ q₂ ↦ V α q₁ * V α q₂)
          else 0) :=
    funext fun q ↦ liftedZDerivTerm_eq β s V hm q.1 q.2 p α
  rw [heq]
  have h_coord : Continuous (fun q : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦ q.1 p α) :=
    (continuous_apply α).comp ((continuous_apply p).comp continuous_fst)
  refine (continuous_const.mul h_coord).mul
    (((continuous_liftedExpect β s V hm _).add
      (continuous_const.mul (continuous_liftedExpectSameRow β s V hm _))).sub
      (continuous_const.mul (continuous_finsetSum _ fun c _ ↦ ?_)))
  by_cases hpc : (p : ℕ) < (c : ℕ)
  · simp only [hpc, ↓reduceIte]; exact continuous_const.mul (continuous_liftedExpect2 β s V hm _)
  · simp only [hpc, ↓reduceIte]; exact continuous_const

private lemma abs_le_of_hasDerivAt_ball {f f' : ℝ → ℝ} {t₀ η C : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Metric.ball t₀ η, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Metric.ball t₀ η, |f' t| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η, |f t| ≤ |f t₀| + η * C := by
  intro t ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hf' t₀ (Metric.mem_ball_self hη))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hf' s hs)
    (convex_ball t₀ η) (Metric.mem_ball_self hη) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |f t - f t₀| ≤ η * C :=
    hMV.trans ((mul_le_mul_of_nonneg_left ht.le hC0).trans_eq (mul_comm C η))
  linarith [abs_sub_abs_le_abs_sub (f t) (f t₀)]

/-- Chain rule for `liftedCascade N l β s V r m (σ u) (D u)` along differentiable curves
`(σ, D)` with bounded derivatives on `Metric.ball t₀ η`. -/
theorem hasDerivAt_liftedCascade_comp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {σ σ' : ℝ → Fin r → Fin N → ℝ} {D D' : ℝ → Fin l × Fin l → ℝ} {t₀ η : ℝ} (hη : 0 < η)
    (hσ : ∀ p α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ σ u p α) (σ' t p α) t)
    (hD : ∀ q, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ D u q) (D' t q) t)
    (hσ'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ C)
    (hD'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ q, |D' t q| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η,
      HasDerivAt (fun u ↦ liftedCascade N l β s V r m (σ u) (D u))
        (s * β * liftedExpect N l β s V r m (σ t) (D t) (D' t) +
          ∑ p : Fin r, ∑ α : Fin N,
            σ' t p α * liftedZDerivTerm N l β s V r m (σ t) (D t) p α) t := by
  induction r generalizing D D' with
  | zero =>
    intro t ht
    simp only [liftedCascade_zero, liftedExpect_zero, Fin.sum_univ_zero, add_zero]
    exact hasDerivAt_liftedLogZ_comp β s fun q ↦ hD q t ht
  | succ r ih =>
    intro t ht
    obtain ⟨Cσ', hCσ'⟩ := hσ'_bnd; obtain ⟨CD', hCD'⟩ := hD'_bnd
    set Cσ : ℝ := max Cσ' 0
    have hCσ0 : 0 ≤ Cσ := le_max_right _ _
    have hCσ_le : ∀ u ∈ Metric.ball t₀ η, ∀ p α, |σ' u p α| ≤ Cσ :=
      fun u hu p α ↦ (hCσ' u hu p α).trans (le_max_left _ _)
    have hCD'0 : 0 ≤ CD' := (abs_nonneg _).trans
      (hCD' t₀ (Metric.mem_ball_self hη) (⟨0, NeZero.pos l⟩, ⟨0, NeZero.pos l⟩))
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set Mσ : ℝ := ‖σ t₀‖ + η * Cσ
    set MD : ℝ := ‖D t₀‖ + η * CD'
    have hMσ : 0 ≤ Mσ := by positivity
    have hσ_bnd : ∀ u ∈ Metric.ball t₀ η, ‖σ u‖ ≤ Mσ := fun u hu ↦
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun p ↦
        (pi_norm_le_iff_of_nonneg hMσ).mpr fun α ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_le_of_hasDerivAt_ball hη (hσ p α) (fun v hv ↦ hCσ_le v hv p α) u hu).trans
            (add_le_add ((Real.norm_eq_abs (σ t₀ p α)) ▸
              (norm_le_pi_norm (σ t₀ p) α).trans (norm_le_pi_norm (σ t₀) p)) le_rfl)
    have hD_bnd : ∀ u ∈ Metric.ball t₀ η, ‖D u‖ ≤ MD := fun u hu ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball hη (hD q) (fun v hv ↦ hCD' v hv q) u hu).trans
          (add_le_add ((Real.norm_eq_abs (D t₀ q)) ▸ norm_le_pi_norm (D t₀) q) le_rfl)
    obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hm' hMσ
    set E : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ u i.succ)
        (fun q ↦ D u q + cascadeShift V (σ u 0) z q))
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
      s * β * liftedExpect N l β s V r m' (fun i ↦ σ u i.succ)
        (fun q ↦ D u q + cascadeShift V (σ u 0) z q)
        (fun q ↦ D' u q + cascadeShift V (σ' u 0) z q) +
      ∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r m'
        (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦ m 0 * (E u z * YΔ u z)
    set C_Z : ℝ := |s * β ^ 2| * Mσ * ‖V‖ ^ 2 *
      (1 + |s - 1| + |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m' c|)
    set C_Y : ℝ := |s * β| * (CD' + Cσ * ‖V‖) + (r : ℝ) * (N : ℝ) * (Cσ * C_Z)
    have hlin_split (z : Fin N → ℝ) (D₀ : Fin l × Fin l → ℝ) :
        liftedExpect N l β s V r m' (fun i ↦ σ t i.succ) D₀
          (fun q ↦ cascadeShift V (σ' t 0) z q) =
        ∑ α : Fin N, σ' t 0 α * (z α *
          liftedExpect N l β s V r m' (fun i ↦ σ t i.succ) D₀ (V α)) := by
      have harg : (fun q ↦ cascadeShift V (σ' t 0) z q) =
          fun q ↦ ∑ α : Fin N, (σ' t 0 α * z α) * V α q := by
        ext q; simp only [cascadeShift_def]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      rw [harg, liftedExpect_finsetSum β s V hm']
      exact Finset.sum_congr rfl fun α _ ↦ by rw [liftedExpect_smul]; ring
    have hE'_cont : Continuous (E' t) := by
      have hE_t : Continuous (E t) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id))))
      have hY1 : Continuous (fun z : Fin N → ℝ ↦
          s * β * liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q)
            (fun q ↦ D' t q + cascadeShift V (σ' t 0) z q)) := by
        have heq : (fun z : Fin N → ℝ ↦ liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q)
            (fun q ↦ D' t q + cascadeShift V (σ' t 0) z q)) =
            fun z ↦ liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
              (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t) +
              ∑ α : Fin N, σ' t 0 α * (z α * liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
                (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)) := by
          ext z; rw [liftedExpect_add β s V hm', hlin_split]
        refine continuous_const.mul ?_
        rw [heq]
        exact (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedExpect β s V hm' (D' t)).comp
            (continuous_const.prodMk continuous_id))).add
          (continuous_finsetSum _ fun α _ ↦ continuous_const.mul ((continuous_apply α).mul
            (continuous_z_shift V (σ t 0) (D t) ((continuous_liftedExpect β s V hm' (V α)).comp
              (continuous_const.prodMk continuous_id)))))
      have hY2 : Continuous (fun z : Fin N → ℝ ↦ ∑ q : Fin r, ∑ α : Fin N,
          σ' t q.succ α * liftedZDerivTerm N l β s V r m' (fun i ↦ σ t i.succ)
            (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α) :=
        continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun α _ ↦
          continuous_const.mul (continuous_z_shift V (σ t 0) (D t)
            ((continuous_liftedZDerivTerm β s V hm' q α).comp
              (continuous_const.prodMk continuous_id)))
      exact continuous_const.mul (hE_t.mul (hY1.add hY2))
    have hI_deriv : HasDerivAt (fun u ↦ ∫ z, E u z ∂gaussVecCascade N)
        (∫ z, E' t z ∂gaussVecCascade N) t := by
      refine hasDerivAt_integral_gaussVecCascade ht
        (fun u ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_z_shift V (σ u 0) (D u)
          ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id)))))
        (integrable_exp_liftedCascade β s V hm (σ t) (D t)) hE'_cont
        (fun z u hu ↦ ?_)
        (C := m 0 * Real.exp (m 0 * (K + |s * β| * MD)) * C_Y)
        (c := m 0 * (|s * β| * Mσ * ‖V‖)) (fun z u hu ↦ ?_)
      · have hih := ih hm' (σ := fun v i ↦ σ v i.succ) (σ' := fun v i ↦ σ' v i.succ)
          (D := fun v q ↦ D v q + cascadeShift V (σ v 0) z q)
          (D' := fun v q ↦ D' v q + cascadeShift V (σ' v 0) z q)
          (fun q α v hv ↦ hσ q.succ α v hv)
          (fun q v hv ↦ (hD q v hv).add (hasDerivAt_cascadeShift V z q fun α ↦ hσ 0 α v hv))
          ⟨Cσ, fun v hv q α ↦ hCσ_le v hv q.succ α⟩
          ⟨CD' + Cσ * ‖V‖ * vecAbsSum z, fun v hv q ↦ by
            refine (abs_add_le _ _).trans (add_le_add (hCD' v hv q) ?_)
            refine (abs_cascadeShift_le V (σ' v 0) z q).trans ?_
            have hnorm_σ' : ‖σ' v 0‖ ≤ Cσ :=
              (pi_norm_le_iff_of_nonneg hCσ0).mpr fun α ↦ by
                rw [Real.norm_eq_abs]; exact hCσ_le v hv 0 α
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_σ' (norm_nonneg V)) (vecAbsSum_nonneg z)⟩
          u hu
        exact ((hih.const_mul (m 0)).exp).congr_deriv (by dsimp only [E', E, YΔ]; ring)
      · dsimp only [E']
        rw [abs_mul, abs_of_pos (hm 0), abs_mul, abs_of_pos (Real.exp_pos _)]
        have hEu := exp_liftedCascade_shift_le β s V hm hMσ hK (hσ_bnd u hu) (hD_bnd u hu) z
        have hYu : |YΔ u z| ≤ C_Y * (1 + vecAbsSum z) := by
          dsimp only [YΔ]
          have hve := vecAbsSum_nonneg z
          have hnorm_σ'0 : ‖σ' u 0‖ ≤ Cσ :=
            (pi_norm_le_iff_of_nonneg hCσ0).mpr fun α ↦ by
              rw [Real.norm_eq_abs]; exact hCσ_le u hu 0 α
          have h1 : |s * β * liftedExpect N l β s V r m' (fun i ↦ σ u i.succ)
              (fun q ↦ D u q + cascadeShift V (σ u 0) z q)
              (fun q ↦ D' u q + cascadeShift V (σ' u 0) z q)| ≤
              |s * β| * (CD' + Cσ * ‖V‖) * (1 + vecAbsSum z) := by
            rw [abs_mul]
            have hD'z : ‖fun q ↦ D' u q + cascadeShift V (σ' u 0) z q‖ ≤
                (CD' + Cσ * ‖V‖) * (1 + vecAbsSum z) := by
              refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
              rw [Real.norm_eq_abs]
              have hcs := (abs_cascadeShift_le V (σ' u 0) z q).trans
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hnorm_σ'0 (norm_nonneg V)) hve)
              have hq := (abs_add_le _ _).trans (add_le_add (hCD' u hu q) hcs)
              exact hq.trans (by nlinarith [norm_nonneg V])
            exact (mul_le_mul_of_nonneg_left
              ((abs_liftedExpect_le β s V hm' _ _ _).trans hD'z) (abs_nonneg _)).trans_eq (by ring)
          have h2 : |∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r m'
              (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α| ≤
              (r : ℝ) * (N : ℝ) * (Cσ * C_Z) * (1 + vecAbsSum z) := by
            have hterm (q : Fin r) (α : Fin N) :
                |σ' u q.succ α * liftedZDerivTerm N l β s V r m' (fun i ↦ σ u i.succ)
                  (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α| ≤ Cσ * C_Z := by
              rw [abs_mul]
              have hσ_qa : |σ u q.succ α| ≤ Mσ :=
                (Real.norm_eq_abs (σ u q.succ α)) ▸
                  ((norm_le_pi_norm (σ u q.succ) α).trans
                    ((norm_le_pi_norm (σ u) q.succ).trans (hσ_bnd u hu)))
              refine mul_le_mul (hCσ_le u hu q.succ α)
                ((abs_liftedZDerivTerm_le β s V hm' _ _ q α).trans ?_) (abs_nonneg _) hCσ0
              dsimp only [C_Z]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hσ_qa (abs_nonneg _)) (sq_nonneg ‖V‖))
                (by positivity)
            have hsum : |∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r m'
                (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α| ≤
                (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
              calc |∑ q : Fin r, ∑ α : Fin N, σ' u q.succ α * liftedZDerivTerm N l β s V r m'
                    (fun i ↦ σ u i.succ) (fun p ↦ D u p + cascadeShift V (σ u 0) z p) q α|
                  ≤ ∑ _q : Fin r, ∑ _α : Fin N, (Cσ * C_Z) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
                      (Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun α _ ↦ hterm q α))
                _ = (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
                    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            exact hsum.trans (le_mul_of_one_le_right (by positivity)
              (by linarith [vecAbsSum_nonneg z]))
          exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_Y]; ring)
        calc m 0 * (E u z * |YΔ u z|)
            ≤ m 0 * ((Real.exp (m 0 * (K + |s * β| * MD)) *
                prodExpAbs (m 0 * (|s * β| * Mσ * ‖V‖)) z) * (C_Y * (1 + vecAbsSum z))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hEu hYu (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le) (hm 0).le
          _ = m 0 * Real.exp (m 0 * (K + |s * β| * MD)) * C_Y * (1 + vecAbsSum z) *
                prodExpAbs (m 0 * (|s * β| * Mσ * ‖V‖)) z := by ring
    have hD_pos := integral_exp_liftedCascade_pos β s V hm (σ t) (D t)
    have hlog := (hI_deriv.log hD_pos.ne').const_mul (m 0)⁻¹
    have heq_f : (fun u ↦ liftedCascade N l β s V (r + 1) m (σ u) (D u)) =
        fun u ↦ (m 0)⁻¹ * Real.log (∫ z, E u z ∂gaussVecCascade N) := by
      ext u; rw [liftedCascade_succ]
    rw [heq_f]; refine hlog.congr_deriv ?_
    have hInt1 : Integrable (fun z ↦ E t z * liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
        (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t)) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm (σ t) (D t)
        (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedExpect β s V hm' (D' t)).comp (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedExpect_le β s V hm' _ _ (D' t)
    have hInt2 (α : Fin N) : Integrable (fun z ↦ E t z * (z α * liftedExpect N l β s V r m'
        (fun i ↦ σ t i.succ) (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)))
        (gaussVecCascade N) := by
      obtain ⟨K₀, _, hK₀⟩ := exists_bound_liftedCascade_zero β s V hm' (norm_nonneg (σ t))
      refine ((integrable_vecAbsSum_mul_prodExpAbs (m 0 * (|s * β| * ‖σ t‖ * ‖V‖))).const_mul
        (Real.exp (m 0 * (K₀ + |s * β| * ‖D t‖)) * ‖V α‖)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedCascade β s V hm').comp (continuous_const.prodMk continuous_id))))).mul
          ((continuous_apply α).mul (continuous_z_shift V (σ t 0) (D t)
            ((continuous_liftedExpect β s V hm' (V α)).comp
              (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hEz := exp_liftedCascade_shift_le β s V hm (norm_nonneg (σ t)) hK₀
        (σ := σ t) (D := D t) le_rfl le_rfl z
      have hz : |z α| ≤ vecAbsSum z :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ α)
      have hne := abs_liftedExpect_le β s V hm' (fun i ↦ σ t i.succ)
        (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)
      calc E t z * (|z α| * |liftedExpect N l β s V r m' _ _ (V α)|)
          ≤ (Real.exp (m 0 * (K₀ + |s * β| * ‖D t‖)) *
              prodExpAbs (m 0 * (|s * β| * ‖σ t‖ * ‖V‖)) z) * (vecAbsSum z * ‖V α‖) :=
            mul_le_mul hEz (mul_le_mul hz hne (abs_nonneg _) (vecAbsSum_nonneg z))
              (by positivity) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
        _ = Real.exp (m 0 * (K₀ + |s * β| * ‖D t‖)) * ‖V α‖ *
              (vecAbsSum z * prodExpAbs (m 0 * (|s * β| * ‖σ t‖ * ‖V‖)) z) := by ring
    have hInt3 (q : Fin r) (α : Fin N) : Integrable (fun z ↦ E t z *
        liftedZDerivTerm N l β s V r m' (fun i ↦ σ t i.succ)
          (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α) (gaussVecCascade N) :=
      integrable_exp_liftedCascade_mul_bdd β s V hm (σ t) (D t)
        (continuous_z_shift V (σ t 0) (D t)
          ((continuous_liftedZDerivTerm β s V hm' q α).comp
            (continuous_const.prodMk continuous_id)))
        fun z ↦ abs_liftedZDerivTerm_le β s V hm' _ _ q α
    have hE'_eq : E' t = fun z ↦
        m 0 * ((s * β * (E t z * liftedExpect N l β s V r m' (fun i ↦ σ t i.succ)
            (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (D' t)) +
          ∑ α : Fin N, (σ' t 0 α * (s * β)) * (E t z * (z α * liftedExpect N l β s V r m'
            (fun i ↦ σ t i.succ) (fun q ↦ D t q + cascadeShift V (σ t 0) z q) (V α)))) +
          ∑ q : Fin r, ∑ α : Fin N, σ' t q.succ α * (E t z * liftedZDerivTerm N l β s V r m'
            (fun i ↦ σ t i.succ) (fun p ↦ D t p + cascadeShift V (σ t 0) z p) q α)) := by
      ext z; dsimp only [E', YΔ]
      congr 1
      rw [liftedExpect_add β s V hm', hlin_split]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun α _ ↦ by ring
      · exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hE'_eq, integral_const_mul, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (hm 0).ne', one_mul,
      integral_add₃ (hInt1.const_mul _)
        (integrable_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _)
        (integrable_finsetSum Finset.univ fun q _ ↦
          integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _,
      integral_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _,
      add_div, add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div, add_assoc]
    rw [Fin.sum_univ_succ]; congr 1; congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc, mul_assoc, liftedZDerivTerm_succ, Fin.cases_zero,
        ← mul_div_assoc]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun α _ ↦ (hInt3 q α).const_mul _, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, mul_div_assoc, liftedZDerivTerm_succ, Fin.cases_succ]; rfl

/-- Partial derivative of `liftedCascade` with respect to a single hierarchy Gaussian amplitude
coordinate `σ p α`. -/
lemma hasDerivAt_liftedCascade_z_coord {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (p : Fin r) (α : Fin N) :
    HasDerivAt
      (fun u ↦ liftedCascade N l β s V r m (Function.update σ p (Function.update (σ p) α u)) D)
      (liftedZDerivTerm N l β s V r m σ D p α) (σ p α) := by
  have hcomp := hasDerivAt_liftedCascade_comp β s V hm (t₀ := σ p α) zero_lt_one
    (σ := fun u ↦ Function.update σ p (Function.update (σ p) α u))
    (σ' := fun _ q γ ↦ if q = p ∧ γ = α then 1 else 0)
    (D := fun _ ↦ D) (D' := fun _ _ ↦ 0)
    (fun q γ t _ ↦ by
      by_cases hq : q = p
      · subst hq
        by_cases hγ : γ = α
        · subst hγ; simp only [and_self, ↓reduceIte, Function.update_self]; exact hasDerivAt_id t
        · simp only [true_and, hγ, ↓reduceIte, Function.update_self,
            Function.update_of_ne hγ]; exact hasDerivAt_const t _
      · simp only [hq, false_and, ↓reduceIte, Function.update_of_ne hq]; exact hasDerivAt_const t _)
    (fun q t _ ↦ hasDerivAt_const t (D q))
    ⟨1, fun _ _ q γ ↦ by split_ifs <;> norm_num⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    (σ p α) (Metric.mem_ball_self zero_lt_one)
  refine hcomp.congr_deriv ?_
  have hupd : Function.update σ p (Function.update (σ p) α (σ p α)) = σ := by
    rw [Function.update_eq_self, Function.update_eq_self]
  rw [hupd, liftedExpect_const β s V hm σ D 0, mul_zero, zero_add]
  simp [ite_and]

/-- Directional derivative of `liftedCascade` along a linear perturbation of the `p`-th hierarchy
Gaussian amplitude vector `σ p`. -/
lemma hasDerivAt_liftedCascade_z_vec {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (p : Fin r) (Δ : Fin N → ℝ) :
    HasDerivAt
      (fun u ↦ liftedCascade N l β s V r m (Function.update σ p (fun α ↦ σ p α + u * Δ α)) D)
      (∑ α : Fin N, Δ α * liftedZDerivTerm N l β s V r m σ D p α) 0 := by
  have hcomp := hasDerivAt_liftedCascade_comp β s V hm (t₀ := 0) zero_lt_one
    (σ := fun u ↦ Function.update σ p (fun α ↦ σ p α + u * Δ α))
    (σ' := fun _ q α ↦ if q = p then Δ α else 0)
    (D := fun _ ↦ D) (D' := fun _ _ ↦ 0)
    (fun q α t _ ↦ by
      by_cases hq : q = p
      · subst hq; simp only [↓reduceIte, Function.update_self]
        exact (((hasDerivAt_id t).mul_const (Δ α)).const_add (σ q α)).congr_deriv (by simp)
      · simp only [hq, ↓reduceIte, Function.update_of_ne hq]; exact hasDerivAt_const t _)
    (fun q t _ ↦ hasDerivAt_const t (D q))
    ⟨‖Δ‖, fun _ _ q α ↦ by
      split_ifs
      · exact (Real.norm_eq_abs (Δ α)) ▸ norm_le_pi_norm Δ α
      · rw [abs_zero]; exact norm_nonneg Δ⟩
    ⟨0, fun _ _ _ ↦ by simp⟩
    0 (Metric.mem_ball_self zero_lt_one)
  refine hcomp.congr_deriv ?_
  have hupd : Function.update σ p (fun α ↦ σ p α + (0 : ℝ) * Δ α) = σ := by
    have h0 : (fun α ↦ σ p α + (0 : ℝ) * Δ α) = σ p := by ext α; simp
    rw [h0, Function.update_eq_self]
  rw [hupd, liftedExpect_const β s V hm σ D 0, mul_zero, zero_add]
  simp

/-- Outer Gaussian integration by parts for the quenched expectation
$\mathbb{E}_{z}[z_\alpha \cdot \gamma_{01}^{(r)}(D + \mathrm{cascadeShift}\,V\,a\,z, \Phi)]$. -/
theorem integral_outer_gaussian_ibp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (a : Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) (α : Fin N) :
    (∫ z : Fin N → ℝ, z α * liftedExpect N l β s V r m σ
      (fun p ↦ D p + cascadeShift V a z p) Φ ∂gaussVecCascade N) =
      a α * β * ∫ z : Fin N → ℝ,
        (liftedExpect N l β s V r m σ (fun p ↦ D p + cascadeShift V a z p)
          (fun q ↦ Φ q * V α q) +
        (s - 1) * liftedExpectSameRow N l β s V r m σ (fun p ↦ D p + cascadeShift V a z p)
          (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)) -
        s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
          liftedExpect2 N l β s V r c m σ (fun p ↦ D p + cascadeShift V a z p)
            (fun q₁ q₂ ↦ Φ q₁ * V α q₂)) ∂gaussVecCascade N := by
  set Ψ : (Fin l × Fin l → ℝ) → ℝ := fun D' ↦ liftedExpect N l β s V r m σ D' Φ
  set Ψ' : (Fin l × Fin l → ℝ) → ℝ := fun D' ↦
    β * (liftedExpect N l β s V r m σ D' (fun q ↦ Φ q * V α q) +
      (s - 1) * liftedExpectSameRow N l β s V r m σ D'
        (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)) -
      s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
        liftedExpect2 N l β s V r c m σ D' (fun q₁ q₂ ↦ Φ q₁ * V α q₂))
  have hΨ_cont : Continuous Ψ :=
    (continuous_liftedExpect β s V hm Φ).comp (continuous_const.prodMk continuous_id)
  have hΨ'_cont : Continuous Ψ' :=
    continuous_const.mul ((((continuous_liftedExpect β s V hm _).comp
      (continuous_const.prodMk continuous_id)).add
      (continuous_const.mul ((continuous_liftedExpectSameRow β s V hm _).comp
        (continuous_const.prodMk continuous_id)))).sub
      (continuous_const.mul (continuous_finsetSum _ fun c _ ↦ continuous_const.mul
        ((continuous_liftedExpect2 β s V hm _).comp (continuous_const.prodMk continuous_id)))))
  set C_Ψ : ℝ := ‖Φ‖ + |β| * (‖fun q ↦ Φ q * V α q‖ +
    |s - 1| * ‖fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)‖ +
    |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c| * ‖fun q₁ q₂ ↦ Φ q₁ * V α q₂‖)
  have hibp := integral_mul_cascadeShift_eq_deriv V a D α Ψ Ψ' hΨ_cont hΨ'_cont
    (fun D' ↦ hasDerivAt_liftedExpect_add_smul β s V hm σ D' (V α) Φ)
    (c := 0) (C := C_Ψ) le_rfl
    (fun D' ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      refine (abs_liftedExpect_le β s V hm σ D' Φ).trans ?_
      dsimp only [C_Ψ]
      have : 0 ≤ |β| * (‖fun q ↦ Φ q * V α q‖ +
          |s - 1| * ‖fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)‖ +
          |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c| * ‖fun q₁ q₂ ↦ Φ q₁ * V α q₂‖) :=
        mul_nonneg (abs_nonneg β) (add_nonneg (add_nonneg (norm_nonneg _) (by positivity))
          (mul_nonneg (abs_nonneg s) (Finset.sum_nonneg fun c _ ↦ by positivity)))
      linarith)
    (fun D' ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]; dsimp only [Ψ']; rw [abs_mul]
      have h1 : |liftedExpect N l β s V r m σ D' (fun q ↦ Φ q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r m σ D'
            (fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
            liftedExpect2 N l β s V r c m σ D' (fun q₁ q₂ ↦ Φ q₁ * V α q₂)| ≤
          ‖fun q ↦ Φ q * V α q‖ + |s - 1| * ‖fun i₁ i₂ p₂ ↦ Φ (i₁, i₂) * V α (i₁, p₂)‖ +
            |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c| * ‖fun q₁ q₂ ↦ Φ q₁ * V α q₂‖ := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_liftedExpect_le β s V hm σ D' _) ?_)) ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_liftedExpectSameRow_le β s V hm σ D' _) (abs_nonneg _)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)) (abs_nonneg s)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_liftedExpect2_le β s V hm σ D' _) (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
      dsimp only [C_Ψ]; linarith [norm_nonneg Φ])
  rw [hibp]; dsimp only [Ψ']; rw [integral_const_mul, ← mul_assoc]

/-- Parametric derivative of the outer Gaussian quenched expectation of `liftedCascade` along
differentiable curves `(a, σ, D)` evaluated by coordinate-wise Gaussian integration by parts at
every inner and outer hierarchy level. -/
theorem hasDerivAt_integral_liftedCascade_ibp {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {a a' : ℝ → Fin N → ℝ} {σ σ' : ℝ → Fin r → Fin N → ℝ}
    {D D' : ℝ → Fin l × Fin l → ℝ} {t₀ η : ℝ} (hη : 0 < η)
    (ha : ∀ α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ a u α) (a' t α) t)
    (hσ : ∀ p α, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ σ u p α) (σ' t p α) t)
    (hD : ∀ q, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun u ↦ D u q) (D' t q) t)
    (ha'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ α, |a' t α| ≤ C)
    (hσ'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ C)
    (hD'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ q, |D' t q| ≤ C) :
    HasDerivAt (fun u ↦ ∫ z : Fin N → ℝ,
      liftedCascade N l β s V r m (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
        ∂gaussVecCascade N)
      ((s * β * ∫ z : Fin N → ℝ,
          liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀)
            ∂gaussVecCascade N) +
        (∑ α : Fin N, s * β ^ 2 * a' t₀ α * a t₀ α * ∫ z : Fin N → ℝ,
          (liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r m (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), parisiDeltaM r m c *
            liftedExpect2 N l β s V r c m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
              (fun q₁ q₂ ↦ V α q₁ * V α q₂)) ∂gaussVecCascade N) +
        (∑ p : Fin r, ∑ α : Fin N, s * β ^ 2 * σ' t₀ p α * σ t₀ p α * ∫ z : Fin N → ℝ,
          (liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r m (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
            parisiDeltaM r m c *
              liftedExpect2 N l β s V r c m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
                (fun q₁ q₂ ↦ V α q₁ * V α q₂)
          else 0) ∂gaussVecCascade N)) t₀ := by
  obtain ⟨Ca', hCa'⟩ := ha'_bnd; obtain ⟨Cσ', hCσ'⟩ := hσ'_bnd; obtain ⟨CD', hCD'⟩ := hD'_bnd
  set Ca : ℝ := max Ca' 0; set Cσ : ℝ := max Cσ' 0
  have hCa0 : 0 ≤ Ca := le_max_right _ _; have hCσ0 : 0 ≤ Cσ := le_max_right _ _
  have hCa_le : ∀ t ∈ Metric.ball t₀ η, ∀ α, |a' t α| ≤ Ca :=
    fun t ht α ↦ (hCa' t ht α).trans (le_max_left _ _)
  have hCσ_le : ∀ t ∈ Metric.ball t₀ η, ∀ p α, |σ' t p α| ≤ Cσ :=
    fun t ht p α ↦ (hCσ' t ht p α).trans (le_max_left _ _)
  set Mσ : ℝ := ‖σ t₀‖ + η * Cσ
  have hMσ : 0 ≤ Mσ := by positivity
  have hσ_bnd : ∀ u ∈ Metric.ball t₀ η, ‖σ u‖ ≤ Mσ := fun u hu ↦
    (pi_norm_le_iff_of_nonneg hMσ).mpr fun p ↦
      (pi_norm_le_iff_of_nonneg hMσ).mpr fun α ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball hη (hσ p α) (fun v hv ↦ hCσ_le v hv p α) u hu).trans
          (add_le_add ((Real.norm_eq_abs (σ t₀ p α)) ▸
            (norm_le_pi_norm (σ t₀ p) α).trans (norm_le_pi_norm (σ t₀) p)) le_rfl)
  set F : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
    liftedCascade N l β s V r m (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
  set F' : ℝ → (Fin N → ℝ) → ℝ := fun u z ↦
    s * β * liftedExpect N l β s V r m (σ u) (fun q ↦ D u q + cascadeShift V (a u) z q)
      (fun q ↦ D' u q + cascadeShift V (a' u) z q) +
    ∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r m (σ u)
      (fun q ↦ D u q + cascadeShift V (a u) z q) p α
  set C_Z : ℝ := |s * β ^ 2| * Mσ * ‖V‖ ^ 2 *
    (1 + |s - 1| + |s| * ∑ c : Fin (r + 1), |parisiDeltaM r m c|)
  set C_F : ℝ := |s * β| * (CD' + Ca * ‖V‖) + (r : ℝ) * (N : ℝ) * (Cσ * C_Z)
  have hlin_split (z : Fin N → ℝ) :
      liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
        (fun q ↦ cascadeShift V (a' t₀) z q) =
      ∑ α : Fin N, a' t₀ α * (z α * liftedExpect N l β s V r m (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α)) := by
    have harg : (fun q ↦ cascadeShift V (a' t₀) z q) =
        fun q ↦ ∑ α : Fin N, (a' t₀ α * z α) * V α q := by
      ext q; simp only [cascadeShift_def]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [harg, liftedExpect_finsetSum β s V hm]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [liftedExpect_smul]; ring
  have hF0_int : Integrable (F t₀) (gaussVecCascade N) := by
    obtain ⟨K₀, _, hK₀⟩ := exists_bound_liftedCascade_zero β s V hm (norm_nonneg (σ t₀))
    refine (((integrable_prodExpAbs 0).const_mul
      (K₀ + |s * β| * ‖D t₀‖)).add
      ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul (|s * β| * ‖a t₀‖ * ‖V‖))).mono'
      (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedCascade β s V hm).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, prodExpAbs_zero, mul_one, mul_one]
    exact abs_shift_of_lip β s V (abs_liftedCascade_sub_le β s V hm (σ t₀))
      (hK₀ (σ t₀) le_rfl) le_rfl le_rfl z
  have hF'_cont : Continuous (F' t₀) := by
    have h1 : Continuous (fun z : Fin N → ℝ ↦
        s * β * liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
          (fun q ↦ D' t₀ q + cascadeShift V (a' t₀) z q)) := by
      have heq : (fun z : Fin N → ℝ ↦ liftedExpect N l β s V r m (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
          (fun q ↦ D' t₀ q + cascadeShift V (a' t₀) z q)) =
          fun z ↦ liftedExpect N l β s V r m (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀) +
            ∑ α : Fin N, a' t₀ α * (z α * liftedExpect N l β s V r m (σ t₀)
              (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α)) := by
        ext z; rw [liftedExpect_add β s V hm, hlin_split]
      refine continuous_const.mul ?_
      rw [heq]
      exact (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedExpect β s V hm (D' t₀)).comp
          (continuous_const.prodMk continuous_id))).add
        (continuous_finsetSum _ fun α _ ↦ continuous_const.mul ((continuous_apply α).mul
          (continuous_z_shift V (a t₀) (D t₀) ((continuous_liftedExpect β s V hm (V α)).comp
            (continuous_const.prodMk continuous_id)))))
    have h2 : Continuous (fun z : Fin N → ℝ ↦ ∑ p : Fin r, ∑ α : Fin N,
        σ' t₀ p α * liftedZDerivTerm N l β s V r m (σ t₀)
          (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α) :=
      continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun α _ ↦
        continuous_const.mul (continuous_z_shift V (a t₀) (D t₀)
          ((continuous_liftedZDerivTerm β s V hm p α).comp
            (continuous_const.prodMk continuous_id)))
    exact h1.add h2
  have hI_deriv : HasDerivAt (fun u ↦ ∫ z, F u z ∂gaussVecCascade N)
      (∫ z, F' t₀ z ∂gaussVecCascade N) t₀ := by
    refine hasDerivAt_integral_gaussVecCascade (Metric.mem_ball_self hη)
      (fun u ↦ continuous_z_shift V (a u) (D u)
        ((continuous_liftedCascade β s V hm).comp (continuous_const.prodMk continuous_id)))
      hF0_int hF'_cont (fun z u hu ↦ ?_) (C := C_F) (c := 0) (fun z u hu ↦ ?_)
    · exact hasDerivAt_liftedCascade_comp β s V hm hη hσ
        (fun q v hv ↦ (hD q v hv).add (hasDerivAt_cascadeShift V z q fun α ↦ ha α v hv))
        ⟨Cσ, hCσ_le⟩
        ⟨CD' + Ca * ‖V‖ * vecAbsSum z, fun v hv q ↦ by
          refine (abs_add_le _ _).trans (add_le_add (hCD' v hv q) ?_)
          refine (abs_cascadeShift_le V (a' v) z q).trans ?_
          have hnorm_a' : ‖a' v‖ ≤ Ca :=
            (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
              rw [Real.norm_eq_abs]; exact hCa_le v hv α
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) (vecAbsSum_nonneg z)⟩
        u hu
    · rw [prodExpAbs_zero, mul_one]; dsimp only [F']
      have hve := vecAbsSum_nonneg z
      have hnorm_a' : ‖a' u‖ ≤ Ca :=
        (pi_norm_le_iff_of_nonneg hCa0).mpr fun α ↦ by
          rw [Real.norm_eq_abs]; exact hCa_le u hu α
      have h1 : |s * β * liftedExpect N l β s V r m (σ u)
          (fun q ↦ D u q + cascadeShift V (a u) z q)
          (fun q ↦ D' u q + cascadeShift V (a' u) z q)| ≤
          |s * β| * (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
        rw [abs_mul]
        have hD'z : ‖fun q ↦ D' u q + cascadeShift V (a' u) z q‖ ≤
            (CD' + Ca * ‖V‖) * (1 + vecAbsSum z) := by
          have hCD'0 : 0 ≤ CD' := (abs_nonneg _).trans
            (hCD' t₀ (Metric.mem_ball_self hη) (⟨0, NeZero.pos l⟩, ⟨0, NeZero.pos l⟩))
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
          rw [Real.norm_eq_abs]
          have hcs := (abs_cascadeShift_le V (a' u) z q).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_a' (norm_nonneg V)) hve)
          have hq := (abs_add_le _ _).trans (add_le_add (hCD' u hu q) hcs)
          exact hq.trans (by nlinarith [norm_nonneg V])
        exact (mul_le_mul_of_nonneg_left
          ((abs_liftedExpect_le β s V hm _ _ _).trans hD'z) (abs_nonneg _)).trans_eq (by ring)
      have h2 : |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r m (σ u)
          (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤
          (r : ℝ) * (N : ℝ) * (Cσ * C_Z) * (1 + vecAbsSum z) := by
        have hterm (p : Fin r) (α : Fin N) :
            |σ' u p α * liftedZDerivTerm N l β s V r m (σ u)
              (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤ Cσ * C_Z := by
          rw [abs_mul]
          have hσ_pa : |σ u p α| ≤ Mσ :=
            (Real.norm_eq_abs (σ u p α)) ▸
              ((norm_le_pi_norm (σ u p) α).trans ((norm_le_pi_norm (σ u) p).trans (hσ_bnd u hu)))
          refine mul_le_mul (hCσ_le u hu p α)
            ((abs_liftedZDerivTerm_le β s V hm _ _ p α).trans ?_) (abs_nonneg _) hCσ0
          dsimp only [C_Z]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hσ_pa (abs_nonneg _)) (sq_nonneg ‖V‖))
            (by positivity)
        have hsum : |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r m (σ u)
            (fun q ↦ D u q + cascadeShift V (a u) z q) p α| ≤
            (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
          calc |∑ p : Fin r, ∑ α : Fin N, σ' u p α * liftedZDerivTerm N l β s V r m (σ u)
                (fun q ↦ D u q + cascadeShift V (a u) z q) p α|
              ≤ ∑ _p : Fin r, ∑ _α : Fin N, (Cσ * C_Z) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ hterm p α))
            _ = (r : ℝ) * (N : ℝ) * (Cσ * C_Z) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact hsum.trans (le_mul_of_one_le_right (by positivity)
          (by linarith [vecAbsSum_nonneg z]))
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_F]; ring)
  refine hI_deriv.congr_deriv ?_
  have hInt_bdd {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) :
      Integrable g (gaussVecCascade N) := by
    refine ((integrable_prodExpAbs 0).const_mul B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, prodExpAbs_zero, mul_one]; exact hB z
  have hInt1 : Integrable (fun z ↦ liftedExpect N l β s V r m (σ t₀)
      (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀)) (gaussVecCascade N) :=
    hInt_bdd (continuous_z_shift V (a t₀) (D t₀)
      ((continuous_liftedExpect β s V hm (D' t₀)).comp (continuous_const.prodMk continuous_id)))
      fun z ↦ abs_liftedExpect_le β s V hm _ _ (D' t₀)
  have hInt2 (α : Fin N) : Integrable (fun z ↦ z α * liftedExpect N l β s V r m (σ t₀)
      (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α)) (gaussVecCascade N) := by
    refine ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul ‖V α‖).mono'
      ((continuous_apply α).mul (continuous_z_shift V (a t₀) (D t₀)
        ((continuous_liftedExpect β s V hm (V α)).comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, prodExpAbs_zero, mul_one, mul_comm ‖V α‖]
    exact mul_le_mul (Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ α))
      (abs_liftedExpect_le β s V hm _ _ (V α)) (abs_nonneg _) (vecAbsSum_nonneg z)
  have hInt3 (p : Fin r) (α : Fin N) : Integrable (fun z ↦ liftedZDerivTerm N l β s V r m (σ t₀)
      (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α) (gaussVecCascade N) :=
    hInt_bdd (continuous_z_shift V (a t₀) (D t₀)
      ((continuous_liftedZDerivTerm β s V hm p α).comp (continuous_const.prodMk continuous_id)))
      fun z ↦ abs_liftedZDerivTerm_le β s V hm _ _ p α
  have hF'_eq : F' t₀ = fun z ↦
      (s * β * liftedExpect N l β s V r m (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (D' t₀) +
      ∑ α : Fin N, (s * β * a' t₀ α) * (z α * liftedExpect N l β s V r m (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) (V α))) +
      ∑ p : Fin r, ∑ α : Fin N, σ' t₀ p α * liftedZDerivTerm N l β s V r m (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α := by
    ext z; dsimp only [F']
    rw [liftedExpect_add β s V hm, hlin_split, mul_add, Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hF'_eq,
    integral_add₃ (hInt1.const_mul _)
      (integrable_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _)
      (integrable_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 p α).const_mul _),
    integral_const_mul,
    integral_finsetSum Finset.univ fun α _ ↦ (hInt2 α).const_mul _,
    integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ (hInt3 p α).const_mul _]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul]
    have hibp_α := integral_outer_gaussian_ibp β s V hm (σ t₀) (a t₀) (D t₀) (V α) α
    rw [hibp_α]; ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun α _ ↦ (hInt3 p α).const_mul _]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hZ_eq : (fun z ↦ σ' t₀ p α * liftedZDerivTerm N l β s V r m (σ t₀)
        (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q) p α) =
        fun z ↦ (s * β ^ 2 * σ' t₀ p α * σ t₀ p α) *
          (liftedExpect N l β s V r m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun q ↦ V α q * V α q) +
          (s - 1) * liftedExpectSameRow N l β s V r m (σ t₀)
            (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
            (fun i₁ i₂ p₂ ↦ V α (i₁, i₂) * V α (i₁, p₂)) -
          s * ∑ c : Fin (r + 1), if (p : ℕ) < (c : ℕ) then
            parisiDeltaM r m c *
              liftedExpect2 N l β s V r c m (σ t₀) (fun q ↦ D t₀ q + cascadeShift V (a t₀) z q)
                (fun q₁ q₂ ↦ V α q₁ * V α q₂)
          else 0) := by
      ext z; rw [liftedZDerivTerm_eq β s V hm (σ t₀) _ p α]; ring
    rw [hZ_eq, integral_const_mul]

end GaussianIBPAndChainRules

end Papers.arxiv_2311_18106
