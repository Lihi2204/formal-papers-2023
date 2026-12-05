module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.WeightedAverage
public import Papers.arxiv_2306_16597.MultipleShootingUnfolding

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Area-Preserving Hénon Map, Wiener-Algebra Fourier Operator, and Period-$d$ Cycle

Formalization under standard Lean axioms of Remark 2.2 and Sections 4.1–4.2.1 of *Weighted Birkhoff
Averages and the Parameterization Method*
(`invCirclesSubmission.tex`, `arXiv:2306.16597v1`).

## Main declarations
- `Papers.«arxiv-2306.16597».henonMap`, `Papers.«arxiv-2306.16597».henonEquiv`,
  `Papers.«arxiv-2306.16597».isAreaPreserving_henonMap`,
  `Papers.«arxiv-2306.16597».henonMap_origin_elliptic`,
  `Papers.«arxiv-2306.16597».isFixedPt_henonMap_iff`.
- `Papers.«arxiv-2306.16597».henonFourierOp`,
  `Papers.«arxiv-2306.16597».henonFourierOp_eq_zero_iff_conjugacy`,
  `Papers.«arxiv-2306.16597».truncatedConv`, `Papers.«arxiv-2306.16597».tendsto_truncatedConv`,
  `Papers.«arxiv-2306.16597».ofConv_mul_single_one`,
  `Papers.«arxiv-2306.16597».henonFourierDerivCLM`,
  `Papers.«arxiv-2306.16597».hasFDerivAt_henonFourierOp`.
- `Papers.«arxiv-2306.16597».henonMultiShootFourierOp`,
  `Papers.«arxiv-2306.16597».henonMultiShootFourierOp_unfolding`,
  `Papers.«arxiv-2306.16597».multiShoot_nonvacuity_period_two_disjoint`.

## Source correspondence
`invCirclesSubmission.tex` (`arXiv:2306.16597v1`): Remark 2.2 (`\label{rem:KAM}`, lines 734–766),
Section 4.1 (lines 1787–1843), Section 4.1.1 (`\eqref{eq:fourierProject}`, lines 2037–2172), and
Sections 4.2–4.2.1 (lines 2190–2295).

## Formalization notes
Counterexamples `erratum_henon_second_fixed_point`, `erratum_henonFourierDeriv_missing_delta`, and
`erratum_henonFourierDeriv_matrix_cos_typo` (documented in `README.md#formalization-notes` Items
5–6).
-/

@[expose] public section
namespace Papers.arxiv_2306_16597
open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### Area-preserving Hénon map, Jacobian, elliptic origin, and fixed points -/
section HenonMap

private noncomputable def stdBasis2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ ![u.1, u.2], invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

private lemma trace_planar_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.trace ℝ (ℝ × ℝ) L = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ stdBasis2 L, Matrix.trace_fin_two]
  have hb0 : stdBasis2 0 = ((1 : ℝ), (0 : ℝ)) := stdBasis2.repr.injective <| by
    rw [Module.Basis.repr_self]; ext i
    change (Finsupp.single (0 : Fin 2) (1 : ℝ)) i = ![(1 : ℝ), 0] i
    fin_cases i <;> simp
  have hb1 : stdBasis2 1 = ((0 : ℝ), (1 : ℝ)) := stdBasis2.repr.injective <| by
    rw [Module.Basis.repr_self]; ext i
    change (Finsupp.single (1 : Fin 2) (1 : ℝ)) i = ![(0 : ℝ), 1] i
    fin_cases i <;> simp
  simp only [LinearMap.toMatrix_apply, hb0, hb1]; rfl

/-- Area-preserving Hénon map $F_\alpha(x, y) = (x\cos\alpha - (y - x^2)\sin\alpha,
x\sin\alpha + (y - x^2)\cos\alpha)$. -/
noncomputable def henonMap (α : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos α - (z.2 - z.1 ^ 2) * Real.sin α,
    z.1 * Real.sin α + (z.2 - z.1 ^ 2) * Real.cos α)
@[simp, grind =] lemma henonMap_apply (α : ℝ) (z : ℝ × ℝ) : henonMap α z =
    (z.1 * Real.cos α - (z.2 - z.1 ^ 2) * Real.sin α,
      z.1 * Real.sin α + (z.2 - z.1 ^ 2) * Real.cos α) := rfl
lemma henonMap_eq_planarRotation (α : ℝ) (z : ℝ × ℝ) :
    henonMap α z = planarRotation α (z.1, z.2 - z.1 ^ 2) := rfl
lemma henonMap_zero (α : ℝ) : henonMap α 0 = 0 := by simp [henonMap_apply]

/-- Explicit polynomial inverse of `henonMap α`. -/
noncomputable def henonMapInv (α : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 * Real.cos α + w.2 * Real.sin α,
    -w.1 * Real.sin α + w.2 * Real.cos α + (w.1 * Real.cos α + w.2 * Real.sin α) ^ 2)
@[simp, grind =] lemma henonMapInv_apply (α : ℝ) (w : ℝ × ℝ) : henonMapInv α w =
    (w.1 * Real.cos α + w.2 * Real.sin α,
      -w.1 * Real.sin α + w.2 * Real.cos α + (w.1 * Real.cos α + w.2 * Real.sin α) ^ 2) := rfl

/-- Bundled equivalence `henonEquiv α : (ℝ × ℝ) ≃ (ℝ × ℝ)` for the Hénon diffeomorphism. -/
noncomputable def henonEquiv (α : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonMap α; invFun := henonMapInv α
  left_inv z := by
    have h1 : (henonMap α z).1 * Real.cos α + (henonMap α z).2 * Real.sin α = z.1 := by
      simp only [henonMap_apply]; linear_combination z.1 * Real.cos_sq_add_sin_sq α
    refine Prod.ext h1 ?_; simp only [henonMapInv_apply]; rw [h1]; simp only [henonMap_apply]
    linear_combination (z.2 - z.1 ^ 2) * Real.cos_sq_add_sin_sq α
  right_inv w := by
    ext <;> simp only [henonMap_apply, henonMapInv_apply, add_sub_cancel_right] <;>
      [linear_combination w.1 * Real.cos_sq_add_sin_sq α;
       linear_combination w.2 * Real.cos_sq_add_sin_sq α]
@[simp, grind =] lemma henonEquiv_apply (α : ℝ) (z : ℝ × ℝ) : henonEquiv α z = henonMap α z := rfl
@[simp, grind =] lemma henonEquiv_symm_apply (α : ℝ) (w : ℝ × ℝ) :
    (henonEquiv α).symm w = henonMapInv α w := rfl

/-- Rigid planar rotation as a continuous linear map `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
noncomputable def planarRotationCLM (α : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := planarRotation α
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
@[simp, grind =] lemma planarRotationCLM_apply (α : ℝ) (z : ℝ × ℝ) :
    planarRotationCLM α z = planarRotation α z := rfl

theorem contDiff_henonMap {n : ℕ∞ω} (α : ℝ) : ContDiff ℝ n (henonMap α) :=
  (planarRotationCLM α).contDiff.comp
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.pow 2)))

theorem bijective_henonMap (α : ℝ) : Bijective (henonMap α) := (henonEquiv α).bijective

/-- Explicit Jacobian `DF_α(z)` of `henonMap α` as a continuous linear map. -/
noncomputable def henonDerivCLM (α : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (planarRotationCLM α).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))
@[simp, grind =] lemma henonDerivCLM_apply (α : ℝ) (z h : ℝ × ℝ) :
    henonDerivCLM α z h = planarRotation α (h.1, h.2 - 2 * z.1 * h.1) := by
  simp [henonDerivCLM, smul_eq_mul, mul_assoc]
@[simp] lemma henonDerivCLM_zero (α : ℝ) : henonDerivCLM α 0 = planarRotationCLM α :=
  ContinuousLinearMap.ext fun _ ↦ by simp

theorem hasFDerivAt_henonMap (α : ℝ) (z : ℝ × ℝ) : HasFDerivAt (henonMap α) (henonDerivCLM α z) z :=
  (planarRotationCLM α).hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub (((hasDerivAt_pow 2 z.1).comp_hasFDerivAt z
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul]))))
theorem fderiv_henonMap (α : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (henonMap α) z = henonDerivCLM α z := (hasFDerivAt_henonMap α z).fderiv
theorem fderiv_henonMap_zero (α : ℝ) : fderiv ℝ (henonMap α) 0 = planarRotationCLM α :=
  (fderiv_henonMap α 0).trans (henonDerivCLM_zero α)

/-- `henonMap α` is globally area-preserving on $\mathbb{R}^2$. -/
theorem isAreaPreserving_henonMap (α : ℝ) : IsAreaPreserving (henonMap α) :=
  ⟨contDiff_henonMap α, fun z ↦ by
    rw [det_fderiv_planar_eq, fderiv_henonMap]; simp [planarDet_apply]
    linear_combination Real.cos_sq_add_sin_sq α⟩

/-- Elliptic equilibrium at $(0, 0)$: determinant $1$, trace $2\cos\alpha$,
eigenvalues $e^{\pm i\alpha}$ with eigenvectors $(1, \mp i)$, distinct if $\sin\alpha \ne 0$. -/
theorem henonMap_origin_elliptic (α : ℝ) :
    let J₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      ![![Real.cos α, -Real.sin α], ![Real.sin α, Real.cos α]]
    henonMap α 0 = 0 ∧ LinearMap.det (fderiv ℝ (henonMap α) 0).toLinearMap = 1 ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) 0).toLinearMap = 2 * Real.cos α ∧
      Matrix.mulVec J₀ ![1, -Complex.I] = Complex.exp (α * Complex.I) • ![1, -Complex.I] ∧
      Matrix.mulVec J₀ ![1, Complex.I] = Complex.exp (-α * Complex.I) • ![1, Complex.I] ∧
      ‖Complex.exp (α * Complex.I)‖ = 1 ∧ ‖Complex.exp (-α * Complex.I)‖ = 1 ∧
      (Real.sin α ≠ 0 → Complex.exp (α * Complex.I) ≠ Complex.exp (-α * Complex.I) ∧
        |LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) 0).toLinearMap| < 2) := by
  intro J₀
  have htr : LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) 0).toLinearMap = 2 * Real.cos α := by
    rw [trace_planar_eq, fderiv_henonMap_zero]; simp [planarRotation_apply]; ring
  have hev1 :
      Matrix.mulVec J₀ ![1, -Complex.I] = Complex.exp (α * Complex.I) • ![1, -Complex.I] := by
    rw [Complex.exp_mul_I]; ext i; fin_cases i <;>
      simp [J₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_cos,
        Complex.ofReal_sin]
    ring_nf; rw [Complex.I_sq]; ring
  have hev2 :
      Matrix.mulVec J₀ ![1, Complex.I] = Complex.exp (-α * Complex.I) • ![1, Complex.I] := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ext i; fin_cases i <;>
      simp [J₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_cos,
        Complex.ofReal_sin]
    ring_nf; rw [Complex.I_sq]; ring
  refine ⟨henonMap_zero α, (isAreaPreserving_henonMap α).2 0, htr, hev1, hev2,
    Complex.norm_exp_ofReal_mul_I α, by simpa using Complex.norm_exp_ofReal_mul_I (-α),
    fun hsin ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have him := congrArg Complex.im heq
    rw [show -α * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by simp,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    exact hsin (by linarith)
  · have : |Real.cos α| < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq α, sq_abs (Real.cos α), sq_pos_of_ne_zero hsin]
    rw [htr, abs_mul, abs_two]; linarith

/-- The nontrivial second fixed point $p_{\mathrm{hyp}}(\alpha)$ of `henonMap α`. -/
noncomputable def henonHypFixedPt (α : ℝ) : ℝ × ℝ :=
  (2 * (1 - Real.cos α) / Real.sin α, 2 * (1 - Real.cos α) ^ 2 / Real.sin α ^ 2)

/-- Complete fixed-point classification for `henonMap α` whenever $\sin\alpha \ne 0$. -/
theorem isFixedPt_henonMap_iff {α : ℝ} (hsin : Real.sin α ≠ 0) (z : ℝ × ℝ) :
    IsFixedPt (henonMap α) z ↔ z = (0, 0) ∨ z = henonHypFixedPt α := by
  constructor
  · intro hz
    have hinv : henonMapInv α z = z := by
      simpa only [← henonEquiv_apply, ← henonEquiv_symm_apply,
        (henonEquiv α).symm_apply_apply] using (congrArg (henonMapInv α) hz).symm
    have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.fst hinv
    simp only [henonMap_apply, henonMapInv_apply] at h1 h2
    have hys : z.2 * Real.sin α = z.1 * (1 - Real.cos α) := by linarith
    rcases mul_eq_zero.mp (by linarith : z.1 * (z.1 * Real.sin α - 2 * (1 - Real.cos α)) = 0)
      with hx0 | hx1
    · exact Or.inl (Prod.ext hx0 ((mul_eq_zero.mp (by rw [hys, hx0, zero_mul])).resolve_right hsin))
    · refine Or.inr (Prod.ext (eq_div_of_mul_eq hsin (by linarith))
        (eq_div_of_mul_eq (pow_ne_zero 2 hsin) ?_))
      rw [show z.2 * Real.sin α ^ 2 = (z.2 * Real.sin α) * Real.sin α by ring, hys]
      linear_combination (1 - Real.cos α) * (sub_eq_zero.mp hx1)
  · rintro (rfl | rfl)
    · exact henonMap_zero α
    · ext <;> simp only [henonMap_apply, henonHypFixedPt] <;> field_simp [hsin]
      · ring
      · linear_combination (1 - Real.cos α) * Real.cos_sq_add_sin_sq α

/-- **Second hyperbolic fixed point of the Hénon map**: whenever $\sin\alpha \ne 0$,
`henonHypFixedPt α` is a second hyperbolic fixed point with trace $4 - 2\cos\alpha > 2$. -/
theorem erratum_henon_second_fixed_point {α : ℝ} (hsin : Real.sin α ≠ 0) :
    henonHypFixedPt α ≠ (0, 0) ∧ IsFixedPt (henonMap α) (henonHypFixedPt α) ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) (henonHypFixedPt α)).toLinearMap =
        4 - 2 * Real.cos α ∧
      2 < LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) (henonHypFixedPt α)).toLinearMap := by
  have hcos : Real.cos α < 1 := lt_of_le_of_ne (Real.cos_le_one α) fun h ↦
    hsin (by nlinarith [Real.cos_sq_add_sin_sq α])
  have hne : henonHypFixedPt α ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h; simp [henonHypFixedPt, hsin] at h1; linarith
  have htr : LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) (henonHypFixedPt α)).toLinearMap =
      4 - 2 * Real.cos α := by
    rw [trace_planar_eq, fderiv_henonMap]; simp [henonHypFixedPt]; field_simp [hsin]; ring
  exact ⟨hne, (isFixedPt_henonMap_iff hsin _).mpr (Or.inr rfl), htr, by linarith⟩

/-- Specialization of `erratum_henon_second_fixed_point` at $\alpha = \cos^{-1}(0.24)$. -/
theorem erratum_henon_second_fixed_point_paper_param :
    let α : ℝ := Real.arccos (0.24 : ℝ)
    Real.sin α ≠ 0 ∧ Real.cos α = 0.24 ∧ henonHypFixedPt α ≠ (0, 0) ∧
      IsFixedPt (henonMap α) (henonHypFixedPt α) ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (henonMap α) (henonHypFixedPt α)).toLinearMap = 3.52 := by
  intro α; have hcos : Real.cos α = 0.24 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin α ≠ 0 := by rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hne, hfix, htr, _⟩ := erratum_henon_second_fixed_point hsin
  exact ⟨hsin, hcos, hne, hfix, by rw [htr, hcos]; norm_num⟩
end HenonMap

/-! ### Wiener-algebra Fourier projection, truncated convolution, and $D\mathcal{F}$ -/
section HenonFourierOp

open DiscreteConvolution

/-- Planar Fourier synthesis $K(\theta) = (\mathrm{Re}\,(\mathcal{S}_1 a)(\theta),
\mathrm{Re}\,(\mathcal{S}_1 b)(\theta))$. -/
noncomputable def planarFourierCurve (a b : AddLpOneAlgebra ℤ) (θ : ℝ) : ℝ × ℝ :=
  ((AddCircle.fourierSynthesis 1 a (θ : UnitAddCircle)).re,
    (AddCircle.fourierSynthesis 1 b (θ : UnitAddCircle)).re)
@[simp, grind =] lemma planarFourierCurve_apply (a b : AddLpOneAlgebra ℤ) (θ : ℝ) :
    planarFourierCurve a b θ = ((AddCircle.fourierSynthesis 1 a (θ : UnitAddCircle)).re,
      (AddCircle.fourierSynthesis 1 b (θ : UnitAddCircle)).re) := rfl
theorem periodic_planarFourierCurve (a b : AddLpOneAlgebra ℤ) :
    Periodic (planarFourierCurve a b) 1 := fun _ ↦ by
  simp only [planarFourierCurve_apply, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
theorem continuous_planarFourierCurve (a b : AddLpOneAlgebra ℤ) :
    Continuous (planarFourierCurve a b) :=
  (Complex.continuous_re.comp ((AddCircle.fourierSynthesis 1 a).continuous.comp
    continuous_quotient_mk')).prodMk (Complex.continuous_re.comp
      ((AddCircle.fourierSynthesis 1 b).continuous.comp continuous_quotient_mk'))

/-- `a` is Hermitian (`star a = a`) iff its unit-period Fourier synthesis is real everywhere. -/
theorem star_eq_self_iff_im_fourierSynthesis_eq_zero (a : AddLpOneAlgebra ℤ) :
    star a = a ↔ ∀ θ : ℝ, (AddCircle.fourierSynthesis 1 a (θ : UnitAddCircle)).im = 0 := by
  refine ⟨fun ha θ ↦ ?_, fun him ↦ ?_⟩
  · have h1 := congrFun (congrArg DFunLike.coe (AddCircle.fourierSynthesis_star (T := 1) a))
      (θ : UnitAddCircle)
    rw [ha] at h1; exact Complex.conj_eq_iff_im.mp h1.symm
  · ext n; rw [← AddCircle.fourierCoeff_fourierSynthesis (T := 1) (star a) n,
      ← AddCircle.fourierCoeff_fourierSynthesis (T := 1) a n, AddCircle.fourierSynthesis_star]
    congr 1; ext z; induction z using QuotientAddGroup.induction_on with | H θ =>
    exact Complex.conj_eq_iff_im.mpr (him θ)

private lemma ofReal_re_fourierSynthesis_of_star_eq {a : AddLpOneAlgebra ℤ}
    (ha : star a = a) (θ : ℝ) :
    ((AddCircle.fourierSynthesis 1 a (θ : UnitAddCircle)).re : ℂ) =
      AddCircle.fourierSynthesis 1 a (θ : UnitAddCircle) :=
  Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans ((star_eq_self_iff_im_fourierSynthesis_eq_zero a).mp ha θ).symm)

private lemma henon_fourier_iff {α ρ c : ℝ} {a₁ b₁ a₂ b₂ : AddLpOneAlgebra ℤ}
    (ha₁ : star a₁ = a₁) (hb₁ : star b₁ = b₁) (ha₂ : star a₂ = a₂) (hb₂ : star b₂ = b₂) :
    ((Real.cos α : ℂ) • a₁ - (Real.sin α : ℂ) • b₁ +
      (Real.sin α : ℂ) • (a₁ * a₁) - (c : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ a₂ = 0 ∧
      (Real.sin α : ℂ) • a₁ + (Real.cos α : ℂ) • b₁ -
      (Real.cos α : ℂ) • (a₁ * a₁) - (c : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ b₂ = 0) ↔
    ∀ θ : ℝ, henonMap α (planarFourierCurve a₁ b₁ θ) = c • planarFourierCurve a₂ b₂ (θ + ρ) := by
  have hvan (u : AddLpOneAlgebra ℤ) :
      u = 0 ↔ ∀ θ : ℝ, AddCircle.fourierSynthesis 1 u (θ : UnitAddCircle) = 0 :=
    ⟨by rintro rfl _; simp, fun hθ ↦ by
      have h0 : AddCircle.fourierSynthesis (1 : ℝ) u = 0 := by
        ext z; induction z using QuotientAddGroup.induction_on with | H θ => exact hθ θ
      ext n; rw [← AddCircle.fourierCoeff_fourierSynthesis (T := 1) u n, h0]; simp [fourierCoeff]⟩
  rw [hvan _, hvan _]
  have hsub (x y : AddLpOneAlgebra ℤ) : AddCircle.fourierSynthesis 1 (x - y) =
      AddCircle.fourierSynthesis 1 x - AddCircle.fourierSynthesis 1 y := by
    simpa only [AddCircle.fourierSynthesisStarAlgHom_apply] using
      map_sub (AddCircle.fourierSynthesisStarAlgHom 1) x y
  have him₁ := (star_eq_self_iff_im_fourierSynthesis_eq_zero a₁).mp ha₁
  have him₂ := (star_eq_self_iff_im_fourierSynthesis_eq_zero b₁).mp hb₁
  have him₃ := (star_eq_self_iff_im_fourierSynthesis_eq_zero a₂).mp ha₂
  have him₄ := (star_eq_self_iff_im_fourierSynthesis_eq_zero b₂).mp hb₂
  simp only [hsub, AddCircle.fourierSynthesis_add, AddCircle.fourierSynthesis_smul,
    AddCircle.fourierSynthesis_mul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul,
    AddCircle.fourierSynthesis_shiftMultiplier_coe, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    him₁, him₂, him₃, him₄, mul_zero, zero_mul, sub_zero, add_zero, and_true,
    henonMap_apply, planarFourierCurve_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
    pow_two, forall_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun θ ↦ by linarith [h1 θ], fun θ ↦ by linarith [h2 θ]⟩

/-- Hénon Fourier unfolding operator $\mathcal{F}(\beta, a, b)$ on $\ell^1(\mathbb{Z})$. -/
noncomputable def henonFourierOp (α ρ : ℝ) (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ :=
  let R := AddLpOneAlgebra.shiftMultiplier 1 ρ
  (∑' n : ℤ, p.2.2.ofConv n,
   (Real.cos α : ℂ) • p.2.1 - (Real.sin α : ℂ) • p.2.2 +
     (Real.sin α : ℂ) • (p.2.1 * p.2.1) - ((1 + p.1 : ℝ) : ℂ) • R p.2.1,
   (Real.sin α : ℂ) • p.2.1 + (Real.cos α : ℂ) • p.2.2 -
     (Real.cos α : ℂ) • (p.2.1 * p.2.1) - ((1 + p.1 : ℝ) : ℂ) • R p.2.2)
@[simp, grind =] lemma henonFourierOp_fst (α ρ : ℝ)
    (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    (henonFourierOp α ρ p).1 = ∑' n : ℤ, p.2.2.ofConv n := rfl

/-- **Equivalence of Hénon Fourier operator zeros and planar unfolded conjugacy**. -/
theorem henonFourierOp_eq_zero_iff_conjugacy {α ρ β : ℝ} {a b : AddLpOneAlgebra ℤ}
    (ha : star a = a) (hb : star b = b) :
    henonFourierOp α ρ (β, a, b) = (0, 0, 0) ↔ (planarFourierCurve a b 0).2 = 0 ∧
      ∀ θ : ℝ, henonMap α (planarFourierCurve a b θ) =
        (1 + β) • planarFourierCurve a b (θ + ρ) := by
  have hphase : (∑' n : ℤ, b.ofConv n) = 0 ↔ (planarFourierCurve a b 0).2 = 0 := by
    rw [← fourierSynthesis_unit_eval_zero b, show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
      from rfl, ← ofReal_re_fourierSynthesis_of_star_eq hb 0, Complex.ofReal_eq_zero]
    rfl
  rw [henonFourierOp, Prod.mk.injEq, Prod.mk.injEq, hphase, henon_fourier_iff ha hb ha hb]

/-- Mode-$N$ truncated discrete convolution $(a * b)_n^N$. -/
def truncatedConv (N : ℕ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, if -(N : ℤ) ≤ n - k ∧ n - k ≤ N then a k * b (n - k) else 0

/-- Mode-$N$ truncated convolution converges to `(a * b).ofConv n`. -/
theorem tendsto_truncatedConv (a b : AddLpOneAlgebra ℤ) (n : ℤ) :
    Tendsto (fun N : ℕ ↦ truncatedConv N a.ofConv b.ofConv n) atTop (𝓝 ((a * b).ofConv n)) := by
  simp_rw [truncatedConv, ← Finset.sum_filter]
  refine (a.summable_ofConv_mul_sub b n).hasSum.comp (tendsto_atTop_atTop.mpr fun F ↦
    ⟨F.sup (fun k ↦ max k.natAbs (n - k).natAbs), fun N hN k hkF ↦ ?_⟩)
  have hle := le_trans (Finset.le_sup (f := fun k ↦ max k.natAbs (n - k).natAbs) hkF) hN
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    (by have := le_trans (le_max_left _ _) hle; omega),
    by have := le_trans (le_max_right _ _) hle; omega⟩

/-- **Toeplitz / Laurent matrix identity**: `(a * single k 1)_n = a_{n - k}`. -/
theorem ofConv_mul_single_one (a : AddLpOneAlgebra ℤ) (n k : ℤ) :
    (a * AddLpOneAlgebra.single k 1).ofConv n = a.ofConv (n - k) := by
  rw [mul_comm, AddLpOneAlgebra.ofConv_single_one_mul]
private lemma ofConv_mul_single_one_shift (a : AddLpOneAlgebra ℤ) (n k m : ℤ) :
    (a * AddLpOneAlgebra.single (k + m) 1).ofConv (n + m) =
      (a * AddLpOneAlgebra.single k 1).ofConv n := by
  rw [ofConv_mul_single_one, ofConv_mul_single_one, add_sub_add_right_eq_sub]

/-- Coefficient summation `a ↦ ∑' n : ℤ, a.ofConv n` as a bounded linear functional. -/
noncomputable def sumCoeffCLM : AddLpOneAlgebra ℤ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' n : ℤ, a.ofConv n
      map_add' := fun a b ↦ by
        simpa using a.summable_norm_ofConv.of_norm.tsum_add b.summable_norm_ofConv.of_norm
      map_smul' := fun _ _ ↦ by simpa using tsum_mul_left }
    1 (fun a ↦ (one_mul ‖a‖).symm ▸
      (norm_tsum_le_tsum_norm a.summable_norm_ofConv).trans_eq a.tsum_norm_ofConv)
@[simp, grind =] lemma sumCoeffCLM_apply (a : AddLpOneAlgebra ℤ) :
    sumCoeffCLM a = ∑' n : ℤ, a.ofConv n := rfl

/-- Bounded linear operator $D\mathcal{F}(\beta, a, b)$. -/
noncomputable def henonFourierDerivCLM (α ρ : ℝ) (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →L[ℝ]
      (ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :=
  let fst := ContinuousLinearMap.fst ℝ ℝ (AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ)
  let snd := ContinuousLinearMap.snd ℝ ℝ (AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ)
  let projU := (ContinuousLinearMap.fst ℝ (AddLpOneAlgebra ℤ) (AddLpOneAlgebra ℤ)).comp snd
  let projV := (ContinuousLinearMap.snd ℝ (AddLpOneAlgebra ℤ) (AddLpOneAlgebra ℤ)).comp snd
  let R := (AddLpOneAlgebra.shiftMultiplier 1 ρ).restrictScalars ℝ
  let multA := (ContinuousLinearMap.mul ℂ (AddLpOneAlgebra ℤ) p.2.1).restrictScalars ℝ
  let smulR (r : ℝ) := r • ContinuousLinearMap.id ℝ (AddLpOneAlgebra ℤ)
  let sr (a : AddLpOneAlgebra ℤ) := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (AddLpOneAlgebra.shiftMultiplier 1 ρ a)).comp fst
  ((sumCoeffCLM.restrictScalars ℝ).comp projV).prod
    (((smulR (Real.cos α)).comp projU - (smulR (Real.sin α)).comp projV +
      (smulR (2 * Real.sin α)).comp (multA.comp projU) -
      (smulR (1 + p.1)).comp (R.comp projU) - sr p.2.1).prod
     ((smulR (Real.sin α)).comp projU + (smulR (Real.cos α)).comp projV -
      (smulR (2 * Real.cos α)).comp (multA.comp projU) -
      (smulR (1 + p.1)).comp (R.comp projV) - sr p.2.2))
@[simp, grind =] lemma henonFourierDerivCLM_apply (α ρ : ℝ)
    (p w : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    henonFourierDerivCLM α ρ p w = (∑' n : ℤ, w.2.2.ofConv n,
      (Real.cos α : ℂ) • w.2.1 - (Real.sin α : ℂ) • w.2.2 +
        (2 * Real.sin α : ℂ) • (p.2.1 * w.2.1) -
        ((1 + p.1 : ℝ) : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ w.2.1 -
        (w.1 : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ p.2.1,
      (Real.sin α : ℂ) • w.2.1 + (Real.cos α : ℂ) • w.2.2 -
        (2 * Real.cos α : ℂ) • (p.2.1 * w.2.1) -
        ((1 + p.1 : ℝ) : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ w.2.2 -
        (w.1 : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ p.2.2) := by
  simp [henonFourierDerivCLM, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_add,
    -Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, sub_eq_add_neg]

private lemma hasFDerivAt_addLpOne_sq (a : AddLpOneAlgebra ℤ) :
    HasFDerivAt (fun u : AddLpOneAlgebra ℤ ↦ u * u)
      ((2 : ℝ) • (ContinuousLinearMap.mul ℂ (AddLpOneAlgebra ℤ) a).restrictScalars ℝ) a :=
  (((ContinuousLinearMap.mul ℂ (AddLpOneAlgebra ℤ)).hasFDerivAt_of_bilinear
    (hasFDerivAt_id a) (hasFDerivAt_id a)).restrictScalars ℝ).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [two_smul, mul_comm u a])

private lemma hasFDerivAt_shift_smul (ρ : ℝ) (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ)
    (sel : (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →L[ℝ] AddLpOneAlgebra ℤ) :
    HasFDerivAt (fun q : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ ↦
      ((1 + q.1 : ℝ) : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ (sel q))
      (((1 + p.1) • ContinuousLinearMap.id ℝ (AddLpOneAlgebra ℤ)).comp
          (((AddLpOneAlgebra.shiftMultiplier 1 ρ).restrictScalars ℝ).comp sel) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (AddLpOneAlgebra.shiftMultiplier 1 ρ (sel p))).comp
          (ContinuousLinearMap.fst ℝ ℝ _)) p := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := AddLpOneAlgebra ℤ)
  have hf1 : HasFDerivAt (fun q : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ ↦ 1 + q.1)
      (ContinuousLinearMap.fst ℝ ℝ _) p :=
    ((hasFDerivAt_const (1 : ℝ) p).add (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt).congr_fderiv
      (by simp)
  let R := (AddLpOneAlgebra.shiftMultiplier 1 ρ).restrictScalars ℝ
  refine ((B.hasFDerivAt_of_bilinear hf1 (R.comp sel).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (algebraMap_smul ℂ (1 + q.1) _).symm)
  simp [B, R, add_smul]

/-- **Banach-space Fréchet differentiability of $\mathcal{F}$**. -/
theorem hasFDerivAt_henonFourierOp (α ρ : ℝ) (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    HasFDerivAt (henonFourierOp α ρ) (henonFourierDerivCLM α ρ p) p := by
  let snd := ContinuousLinearMap.snd ℝ ℝ (AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ)
  let projU := (ContinuousLinearMap.fst ℝ (AddLpOneAlgebra ℤ) (AddLpOneAlgebra ℤ)).comp snd
  let projV := (ContinuousLinearMap.snd ℝ (AddLpOneAlgebra ℤ) (AddLpOneAlgebra ℤ)).comp snd
  let smulR (r : ℝ) := r • ContinuousLinearMap.id ℝ (AddLpOneAlgebra ℤ)
  have hsq : HasFDerivAt (fun q : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ ↦ q.2.1 * q.2.1)
      (((2 : ℝ) • (ContinuousLinearMap.mul ℂ _ p.2.1).restrictScalars ℝ).comp projU) p :=
    (hasFDerivAt_addLpOne_sq p.2.1).comp p projU.hasFDerivAt
  have hc2 := (((smulR (Real.cos α)).comp projU).hasFDerivAt.sub
    ((smulR (Real.sin α)).comp projV).hasFDerivAt).add
      ((smulR (Real.sin α)).hasFDerivAt.comp p hsq) |>.sub (hasFDerivAt_shift_smul ρ p projU)
  have hc3 := (((smulR (Real.sin α)).comp projU).hasFDerivAt.add
    ((smulR (Real.cos α)).comp projV).hasFDerivAt).sub
      ((smulR (Real.cos α)).hasFDerivAt.comp p hsq) |>.sub (hasFDerivAt_shift_smul ρ p projV)
  refine ((((sumCoeffCLM.restrictScalars ℝ).comp projV).hasFDerivAt.prodMk
    (hc2.prodMk hc3)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ Prod.ext rfl
      (Prod.ext (by simp [smulR, projU, projV, snd])
        (by simp [smulR, projU, projV, snd])))).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ Prod.ext rfl (Prod.ext ?_ ?_)) <;>
  · dsimp only [henonFourierDerivCLM]
    simp [smulR, projU, projV, snd, smul_smul, mul_comm (2 : ℝ), sub_eq_add_neg]; abel

/-- **Non-linearity when omitting $\delta$ on $-R_\rho a$ and $-R_\rho b$**: omitting $\delta$ on
$-R_\rho a$ and $-R_\rho b$ produces a map nonzero at $(0, 0, 0)$ whenever $a \ne 0$. -/
theorem erratum_henonFourierDeriv_missing_delta {α ρ β : ℝ} {a b : AddLpOneAlgebra ℤ}
    (ha : a ≠ 0) :
    let G : (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →
        (ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :=
      fun (_, u, v) ↦ (∑' n : ℤ, v.ofConv n,
        (Real.cos α : ℂ) • u - (Real.sin α : ℂ) • v + (2 * Real.sin α : ℂ) • (a * u) -
          ((1 + β : ℝ) : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ u -
          AddLpOneAlgebra.shiftMultiplier 1 ρ a,
        (Real.sin α : ℂ) • u + (Real.cos α : ℂ) • v - (2 * Real.cos α : ℂ) • (a * u) -
          ((1 + β : ℝ) : ℂ) • AddLpOneAlgebra.shiftMultiplier 1 ρ v -
          AddLpOneAlgebra.shiftMultiplier 1 ρ b)
    ∀ L : (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →L[ℝ]
        (ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ),
      HasFDerivAt (henonFourierOp α ρ) L (β, a, b) → L (0, 0, 0) ≠ G (0, 0, 0) := by
  intro G L hL heq
  rw [hL.unique (hasFDerivAt_henonFourierOp α ρ (β, a, b))] at heq
  have h2 := congrArg (fun x ↦ x.2.1) heq
  simp only [henonFourierDerivCLM_apply, G, smul_zero, mul_zero, map_zero, sub_zero, zero_sub,
    add_zero] at h2
  exact ha (norm_eq_zero.mp <| by
    simpa [AddLpOneAlgebra.norm_shiftMultiplier] using congrArg norm h2.symm)

/-- Candidate linear operator with $2\mathbf{C}_\alpha \mathbf{A}$ in place of
$2\mathbf{S}_\alpha \mathbf{A}$ in the $(2, 2)$ block. -/
noncomputable def henonFourierDerivTypoCLM (α ρ : ℝ)
    (p : ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :
    (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →L[ℝ]
      (ℂ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :=
  let adj := (((2 * (Real.cos α - Real.sin α) : ℂ) •
    ContinuousLinearMap.mul ℂ (AddLpOneAlgebra ℤ) p.2.1).restrictScalars ℝ).comp
      ((ContinuousLinearMap.fst ℝ (AddLpOneAlgebra ℤ) (AddLpOneAlgebra ℤ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ)))
  henonFourierDerivCLM α ρ p +
    ((0 : (ℝ × AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) →L[ℝ] ℂ).prod (adj.prod 0))

/-- **Failure of Fréchet differentiability for $2\mathbf{C}_\alpha \mathbf{A}$ in block $(2, 2)$**:
$2\mathbf{C}_\alpha \mathbf{A}$ in the
$(2, 2)$ block is not the Fréchet derivative when $\sin\alpha \ne \cos\alpha$ and $a \ne 0$. -/
theorem erratum_henonFourierDeriv_matrix_cos_typo {α ρ β : ℝ} {a b : AddLpOneAlgebra ℤ}
    (hα : Real.sin α ≠ Real.cos α) (ha : a ≠ 0) :
    ¬ HasFDerivAt (henonFourierOp α ρ) (henonFourierDerivTypoCLM α ρ (β, a, b)) (β, a, b) := by
  intro htypo
  have hval := congrArg (fun L ↦ (L (0, 1, 0)).2.1)
    (htypo.unique (hasFDerivAt_henonFourierOp α ρ (β, a, b)))
  simp only [henonFourierDerivTypoCLM, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.mul_apply', mul_one,
    Prod.fst_add, Prod.snd_add, add_eq_left] at hval
  have hc : (2 * ((Real.cos α : ℂ) - (Real.sin α : ℂ))) ≠ 0 := by
    exact_mod_cast mul_ne_zero (by norm_num) (sub_ne_zero.mpr hα.symm)
  exact ha ((smul_eq_zero.mp hval).resolve_left hc)

end HenonFourierOp

/-! ### Period-$d$ multiple shooting $\mathcal{F}_d$ and $d = 2$ disjoint-circle witness -/
section HenonMultiShoot
open DiscreteConvolution

/-- Period-$d$ Hénon Fourier multiple-shooting operator $\mathcal{F}_d$. -/
noncomputable def henonMultiShootFourierOp (d : ℕ) [NeZero d] (α ρ β : ℝ)
    (a b : Fin d → AddLpOneAlgebra ℤ) : ℂ × (Fin d → AddLpOneAlgebra ℤ × AddLpOneAlgebra ℤ) :=
  let R := AddLpOneAlgebra.shiftMultiplier 1 ρ
  (∑' n : ℤ, (b 0).ofConv n, fun j ↦
    let nextA := if h : j.val + 1 < d then R (a ⟨j.val + 1, h⟩) else ((1 + β : ℝ) : ℂ) • R (a 0)
    let nextB := if h : j.val + 1 < d then R (b ⟨j.val + 1, h⟩) else ((1 + β : ℝ) : ℂ) • R (b 0)
    ((Real.cos α : ℂ) • a j - (Real.sin α : ℂ) • b j + (Real.sin α : ℂ) • (a j * a j) - nextA,
     (Real.sin α : ℂ) • a j + (Real.cos α : ℂ) • b j - (Real.cos α : ℂ) • (a j * a j) - nextB))

/-- **Unfolding of period-$d$ Hénon Fourier multiple shooting**. -/
theorem henonMultiShootFourierOp_unfolding (d : ℕ) [NeZero d] {α ρ β : ℝ}
    {a b : Fin d → AddLpOneAlgebra ℤ}
    (ha : ∀ j : Fin d, star (a j) = a j) (hb : ∀ j : Fin d, star (b j) = b j)
    (hK : ∀ j : Fin d, ContDiff ℝ 2 (planarFourierCurve (a j) (b j)))
    (harea : signedLoopArea (planarFourierCurve (a 0) (b 0)) ≠ 0) (hβ : β ≠ -2)
    (hzero : henonMultiShootFourierOp d α ρ β a b = (0, fun _ ↦ (0, 0))) :
    β = 0 ∧ (planarFourierCurve (a 0) (b 0) 0).2 = 0 ∧
      (∀ (j : Fin d) (θ : ℝ), planarFourierCurve (a j) (b j) (θ + (j.val : ℝ) * ρ) =
        (henonMap α)^[j.val] (planarFourierCurve (a 0) (b 0) θ)) ∧
      (∀ θ : ℝ, (henonMap α)^[d] (planarFourierCurve (a 0) (b 0) θ) =
        planarFourierCurve (a 0) (b 0) (θ + (d : ℝ) * ρ)) := by
  let K : Fin d → ℝ → ℝ × ℝ := fun j ↦ planarFourierCurve (a j) (b j)
  rw [henonMultiShootFourierOp, Prod.mk.injEq] at hzero; rcases hzero with ⟨hphase0, hseq0⟩
  have h0 : (K 0 0).2 = 0 := by
    simp [K, planarFourierCurve_apply, show ((0 : ℝ) : UnitAddCircle) = 0 from rfl, hphase0]
  have hstep (j : Fin d) (hj : j.val + 1 < d) (θ : ℝ) :
      henonMap α (K j θ) = K ⟨j.val + 1, hj⟩ (θ + ρ) := by
    have hc := congrFun hseq0 j; simp only [hj, ↓reduceDIte, Prod.mk.injEq] at hc
    simpa [K] using (henon_fourier_iff (α := α) (ρ := ρ) (c := 1) (ha j) (hb j)
      (ha ⟨j.val + 1, hj⟩) (hb ⟨j.val + 1, hj⟩)).mp ⟨by simpa using hc.1, by simpa using hc.2⟩ θ
  have hlast (θ : ℝ) : henonMap α (K ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ θ) =
      (1 + β) • K 0 (θ + ρ) := by
    have hnot : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
    have hc := congrFun hseq0 ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
    simp only [hnot, ↓reduceDIte, Prod.mk.injEq] at hc
    exact (henon_fourier_iff (α := α) (ρ := ρ) (c := 1 + β) (ha _) (hb _) (ha 0) (hb 0)).mp hc θ
  have hmulti := (isAreaPreserving_henonMap α).multiShootShifted_unfolding d
    (fun j ↦ periodic_planarFourierCurve (a j) (b j)) hK harea hβ
    ((multiShootShiftedUnfoldedOp_eq_zero_iff d (pBar := (0, 0)) (η := (0, 1))).mpr
      ⟨by simp only [planarDot_apply, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero,
        zero_add, mul_one]; exact h0, hstep, hlast⟩)
  exact ⟨hmulti.1, h0, hmulti.2.2.1, hmulti.2.2.2⟩

/-- Smooth compactly supported radial twist angle $\omega(r^2)$ via `birkhoffBumpWeight`. -/
noncomputable def twistBumpAngle (ρ rSq : ℝ) : ℝ :=
  (2 * Real.pi * ρ / birkhoffBumpWeight (1 / 2)) * birkhoffBumpWeight (rSq / 2)

/-- Smooth nonlinear radial twist $T_g(w) = \mathrm{planarRotation}(g(\|w\|^2))(w)$. -/
noncomputable def radialTwist (g : ℝ → ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  planarRotation (g (planarNormSq w)) w
theorem contDiff_radialTwist {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (radialTwist g) :=
  have hθ := hg.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  ((contDiff_fst.mul (Real.contDiff_cos.comp hθ)).sub
    (contDiff_snd.mul (Real.contDiff_sin.comp hθ))).prodMk
    ((contDiff_fst.mul (Real.contDiff_sin.comp hθ)).add
      (contDiff_snd.mul (Real.contDiff_cos.comp hθ)))
theorem bijective_radialTwist (g : ℝ → ℝ) : Bijective (radialTwist g) :=
  have hinv (h : ℝ → ℝ) (w : ℝ × ℝ) : radialTwist (-h) (radialTwist h w) = w := by
    have hw : planarNormSq (radialTwist h w) = planarNormSq w := by
      simp only [radialTwist, planarRotation_apply, planarNormSq_apply]
      linear_combination (w.1 ^ 2 + w.2 ^ 2) * Real.cos_sq_add_sin_sq (h (w.1 ^ 2 + w.2 ^ 2))
    rw [radialTwist, hw]; simp only [radialTwist, Pi.neg_apply]
    ext <;> simp only [planarRotation_apply, Real.cos_neg, Real.sin_neg] <;>
      [linear_combination w.1 * Real.cos_sq_add_sin_sq (h (planarNormSq w));
       linear_combination w.2 * Real.cos_sq_add_sin_sq (h (planarNormSq w))]
  Function.bijective_iff_has_inverse.mpr
    ⟨radialTwist (-g), hinv g, fun w ↦ by simpa only [neg_neg] using hinv (-g) w⟩

/-- Every $C^\infty$ radial twist `radialTwist g` is globally area-preserving on $\mathbb{R}^2$. -/
theorem isAreaPreserving_radialTwist {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsAreaPreserving (radialTwist g) := by
  refine ⟨(contDiff_radialTwist hg).of_le (by simp), fun w ↦ ?_⟩
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := w)
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := w)
  have hns : HasFDerivAt planarNormSq
      ((2 * w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    (((hasDerivAt_pow 2 w.1).comp_hasFDerivAt w hfst).add
      ((hasDerivAt_pow 2 w.2).comp_hasFDerivAt w hsnd)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
  have hθ :=
    ((contDiff_infty_iff_deriv.mp hg).1 (planarNormSq w)).hasDerivAt.comp_hasFDerivAt w hns
  have hc := (Real.hasDerivAt_cos (g (planarNormSq w))).comp_hasFDerivAt w hθ
  have hs := (Real.hasDerivAt_sin (g (planarNormSq w))).comp_hasFDerivAt w hθ
  have hF : HasFDerivAt (radialTwist g) _ w :=
    ((hfst.mul hc).sub (hsnd.mul hs)).prodMk ((hfst.mul hs).add (hsnd.mul hc))
  rw [det_fderiv_planar_eq, hF.fderiv]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, planarDet_apply,
    Function.comp_apply]
  linear_combination Real.cos_sq_add_sin_sq (g (planarNormSq w))

/-- **Global $C^\infty$ period-$2$ disjoint-circle Diophantine cycle witness**. -/
theorem multiShoot_nonvacuity_period_two_disjoint :
    let ρ : ℝ := Real.sqrt 2 - 1
    let A : ℝ × ℝ → ℝ × ℝ := fun z ↦ (3, 0) + radialTwist (twistBumpAngle ρ) (z - (3, 0))
    let F : ℝ × ℝ → ℝ × ℝ := A ∘ planarRotation Real.pi
    let K : Fin 2 → ℝ → ℝ × ℝ :=
      fun j θ ↦ if j = 0 then (3, 0) + unitCircleParam θ else (-3, 0) - unitCircleParam θ
    Real.IsDiophantineWith (2 / 7) 2 ρ ∧ Irrational ρ ∧
      ContDiff ℝ ∞ F ∧ Bijective F ∧ IsAreaPreserving F ∧
      (∀ j : Fin 2, Periodic (K j) 1 ∧ ContDiff ℝ 2 (K j) ∧ Injective (circleParam (K j))) ∧
      Disjoint (range (K 0)) (range (K 1)) ∧
      signedLoopArea (K 0) = Real.pi ∧ signedLoopArea (K 0) ≠ 0 ∧ (0 : ℝ) ≠ -2 ∧
      multiShootUnfoldedOp 2 F (0, 0) (0, 1) ρ 0 K = (0, 0) ∧
      (∀ (j : Fin 2) (θ : ℝ), F^[2] (K j θ) = K j (θ + ρ)) ∧
      F '' (⋃ j : Fin 2, range (K j)) = ⋃ j : Fin 2, range (K j) ∧
      (∀ θ₀ : ℝ, closure (range fun m : ℕ ↦ F^[m] (K 0 θ₀)) = ⋃ j : Fin 2, range (K j)) := by
  intro ρ A F K
  have hdio := Real.isDiophantineWith_sqrt_two_sub_one (τ := 2) (by norm_num)
  have hω_cd : ContDiff ℝ ∞ (twistBumpAngle ρ) :=
    contDiff_const.mul (contDiff_birkhoffBumpWeight.comp (contDiff_id.div_const 2))
  have hA_cd : ContDiff ℝ ∞ A :=
    contDiff_const.add ((contDiff_radialTwist hω_cd).comp (contDiff_id.sub contDiff_const))
  have hA_bij : Bijective A := (Equiv.addLeft ((3 : ℝ), (0 : ℝ))).bijective.comp
    ((bijective_radialTwist (twistBumpAngle ρ)).comp (Equiv.subRight ((3 : ℝ), (0 : ℝ))).bijective)
  have htr_area (c : ℝ × ℝ) : IsAreaPreserving (fun z : ℝ × ℝ ↦ c + z) :=
    ⟨contDiff_const.add contDiff_id, fun z ↦ by
      have hfd : fderiv ℝ (fun z : ℝ × ℝ ↦ c + z) z = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
        ((hasFDerivAt_id z).const_add c).fderiv
      rw [det_fderiv_planar_eq, hfd]; simp [planarDet_apply]⟩
  have hsub_area : IsAreaPreserving (fun z : ℝ × ℝ ↦ z - (3, 0)) := by
    rw [show (fun z : ℝ × ℝ ↦ z - (3, 0)) = fun z ↦ (-3, 0) + z from
      funext fun _ ↦ Prod.ext (by dsimp; ring) (by simp)]
    exact htr_area (-3, 0)
  obtain ⟨hRot_cd, hRot_bij, hRot_area⟩ := isAreaPreserving_planarRotation Real.pi
  have hF_area : IsAreaPreserving F :=
    (((htr_area (3, 0)).comp (isAreaPreserving_radialTwist hω_cd)).comp hsub_area).comp hRot_area
  have hK0 : K 0 = fun θ ↦ (3, 0) + unitCircleParam θ := rfl
  have hK1 : K 1 = fun θ ↦ (-3, 0) - unitCircleParam θ := by funext θ; simp [K]
  have hper : ∀ j : Fin 2, Periodic (K j) 1 := fun j θ ↦ by
    fin_cases j
    · change (3, 0) + unitCircleParam (θ + 1) = (3, 0) + unitCircleParam θ
      rw [periodic_unitCircleParam θ]
    · change (-3, 0) - unitCircleParam (θ + 1) = (-3, 0) - unitCircleParam θ
      rw [periodic_unitCircleParam θ]
  have hK_cd : ∀ j : Fin 2, ContDiff ℝ 2 (K j) := fun j ↦ by
    fin_cases j
    · change ContDiff ℝ 2 fun θ ↦ (3, 0) + unitCircleParam θ
      exact contDiff_const.add contDiff_unitCircleParam
    · change ContDiff ℝ 2 fun θ ↦ (-3, 0) - unitCircleParam θ
      exact contDiff_const.sub contDiff_unitCircleParam
  have hinj : ∀ j : Fin 2, Injective (circleParam (K j)) := fun j z₁ z₂ h12 ↦ by
    induction z₁ using QuotientAddGroup.induction_on with | H θ₁ =>
    induction z₂ using QuotientAddGroup.induction_on with | H θ₂ =>
    rw [circleParam_coe (hper j), circleParam_coe (hper j)] at h12
    refine injective_circleParam_unitCircleParam ?_
    rw [circleParam_coe periodic_unitCircleParam, circleParam_coe periodic_unitCircleParam]
    fin_cases j <;> simpa [K] using h12
  have hdisj : Disjoint (range (K 0)) (range (K 1)) :=
    disjoint_left.mpr fun z ⟨θ₀, h0⟩ ⟨θ₁, h1⟩ ↦ by
      rw [← h0, hK0, hK1] at h1; have hx := congrArg Prod.fst h1
      simp only [Prod.fst_add, Prod.fst_sub, unitCircleParam_apply] at hx
      linarith [Real.neg_one_le_cos (2 * Real.pi * θ₁), Real.neg_one_le_cos (2 * Real.pi * θ₀)]
  have harea0 : signedLoopArea (K 0) = Real.pi := by
    rw [show K 0 = (fun z ↦ (3, 0) + z) ∘ unitCircleParam from rfl, ← mappedLoopArea_def,
      (htr_area (3, 0)).mappedLoopArea_eq_signedLoopArea periodic_unitCircleParam
        contDiff_unitCircleParam, signedLoopArea_unitCircleParam]
  have harea_ne : signedLoopArea (K 0) ≠ 0 := harea0 ▸ Real.pi_ne_zero
  have hrot0 (θ : ℝ) : planarRotation Real.pi (K 0 θ) = K 1 θ := by
    rw [hK0, hK1]; ext <;> (simp only [planarRotation_apply, unitCircleParam_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Real.cos_pi, Real.sin_pi]; ring)
  have hrot1 (θ : ℝ) : planarRotation Real.pi (K 1 θ) = K 0 θ := by
    rw [hK0, hK1]; ext <;> (simp only [planarRotation_apply, unitCircleParam_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Real.cos_pi, Real.sin_pi]; ring)
  have hzero : multiShootUnfoldedOp 2 F (0, 0) (0, 1) ρ 0 K = (0, 0) := by
    rw [multiShootUnfoldedOp_eq_zero_iff 2]
    refine ⟨by rw [hK0]; simp [unitCircleParam_apply], fun j hj θ ↦ ?_, fun θ ↦ ?_⟩
    · have hj0 : j = 0 := Fin.ext (by omega); subst hj0
      have hns : planarNormSq (K 1 θ - (3, 0)) = 37 + 12 * Real.cos (2 * Real.pi * θ) := by
        rw [hK1]; simp only [planarNormSq_apply, Prod.fst_sub, Prod.snd_sub, sub_zero,
          unitCircleParam_apply]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
      have hbw : birkhoffBumpWeight (planarNormSq (K 1 θ - (3, 0)) / 2) = 0 :=
        birkhoffBumpWeight_eq_zero_of_one_le
          (by rw [hns]; linarith [Real.neg_one_le_cos (2 * Real.pi * θ)])
      change A (planarRotation Real.pi (K 0 θ)) = K 1 θ
      rw [hrot0 θ]; dsimp only [A, radialTwist]; rw [twistBumpAngle, hbw, mul_zero]; simp
    · have hns : planarNormSq (K 0 θ - (3, 0)) = 1 := by
        rw [hK0]; simp [unitCircleParam_apply, Real.cos_sq_add_sin_sq]
      have hω1 : twistBumpAngle ρ (planarNormSq (K 0 θ - (3, 0))) = 2 * Real.pi * ρ := by
        rw [hns, twistBumpAngle]
        have hw : birkhoffBumpWeight (1 / 2) ≠ 0 :=
          (birkhoffBumpWeight_pos_iff.mpr ⟨by norm_num, by norm_num⟩).ne'
        field_simp [hw]
      change A (planarRotation Real.pi (K 1 θ)) = (1 + (0 : ℝ)) • K 0 (θ + ρ)
      rw [hrot1 θ]; dsimp only [A, radialTwist]; rw [hω1, hK0]
      (ext <;> simp only [add_sub_cancel_left, planarRotation_apply, unitCircleParam_apply,
        add_zero, one_smul, Prod.fst_add, Prod.snd_add,
        show 2 * Real.pi * (θ + ρ) = 2 * Real.pi * θ + 2 * Real.pi * ρ by ring,
        Real.cos_add, Real.sin_add]); ring
  have hmulti := hF_area.multiShoot_unfolding 2 hper hK_cd harea_ne (by norm_num) hzero
  exact ⟨hdio, hdio.irrational, hA_cd.comp hRot_cd, hA_bij.comp hRot_bij, hF_area,
    fun j ↦ ⟨hper j, hK_cd j, hinj j⟩, hdisj, harea0, harea_ne,
    by norm_num, hzero, hmulti.2.2.2.1, hmulti.2.2.2.2.1, hmulti.2.2.2.2.2 hdio.irrational⟩
end HenonMultiShoot
end Papers.arxiv_2306_16597
