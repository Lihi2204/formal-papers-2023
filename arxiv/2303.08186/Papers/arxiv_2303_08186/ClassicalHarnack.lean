module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny and Mikołaj Sierżęga,
"A sharp Harnack bound for a nonlocal heat equation", arXiv:2303.08186v1,
https://arxiv.org/abs/2303.08186. Original paper copyright (c) 2023 Mateusz Dembny,
Mikołaj Sierżęga, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2303_08186/README.md.
-/

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.ParabolicCauchyRegularity.LiYauWidder

/-!
# Classical Parabolic and Differential Harnack Bounds via Widder Representation

This module formalizes all results concerning the classical one-dimensional linear heat equation
`∂_t w - ∂_{xx}^2 w = 0` in Mateusz Dembny and Mikołaj Sierżęga, *"A sharp Harnack bound for a
nonlocal heat equation"*, `arXiv:2303.08186v1`:

1. **Gaussian heat kernel and classical solution classes**: `gaussHeatKernel1D`, its bridge to
   `TauCeti.heatKernel` on `EuclideanSpace ℝ (Fin 1)`, strong solutions on `ℝ × [τ, T)`, smooth
   solutions on `ℝ × (0, T)`, and restriction to `ℝ × [τ, T)` for `0 < τ`.
2. **Widder representation and uniqueness on `ℝ × [τ, T)`**: Gaussian-weighted integrability and
   integral representation `w(x, t) = ∫ y, gaussHeatKernel1D (x - y) (t - τ) * w(y, τ) dy`.
3. **Sharp Gaussian kernel ratio inequality**: quadratic difference lower bound and sharp Gaussian
   ratio inequality (Eq. (2.1)) for `0 < σ₁ < σ₂`.
4. **Hadamard–Pini parabolic Harnack bound (Eq. (1.2))**: unconditional bound on `ℝ × (0, T)` and
   `ℝ × (0, ∞)` with exact sharpness on `gaussHeatKernel1D (x - x₀) t`.
5. **Aronson–Bénilan–Li–Yau differential Harnack bound (Eq. (1.1))**: exact Gaussian
   saturation, unconditional proof via `hadamard_pini_bound`, and `∂_{xx}^2 (log w) ≥ -1 / (2t)`.

## Main declarations

* `Papers.arxiv_2303_08186.gaussHeatKernel1D`,
  `Papers.arxiv_2303_08186.gaussHeatKernel1D_eq_heatKernel`
* `Papers.arxiv_2303_08186.IsStrongClassicalHeatSolution1D`,
  `Papers.arxiv_2303_08186.IsSmoothClassicalHeatSolution1D`
* `Papers.arxiv_2303_08186.integrable_gaussHeatKernel1D_mul_of_isStrongClassicalHeatSolution1D`,
  `Papers.arxiv_2303_08186.eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D`,
  `Papers.arxiv_2303_08186.eq_of_isStrongClassicalHeatSolution1D_of_nonneg`
* `Papers.arxiv_2303_08186.gaussHeatKernel1D_ratio_ge`,
  `Papers.arxiv_2303_08186.gaussHeatKernel1D_ratio_eq_iff`
* `Papers.arxiv_2303_08186.hadamard_pini_bound`,
  `Papers.arxiv_2303_08186.gaussHeatKernel1D_div_eq_hadamard_pini_iff`
* `Papers.arxiv_2303_08186.deriv_log_gaussHeatKernel1D_sub_sq`,
  `Papers.arxiv_2303_08186.aronson_benilan_li_yau_bound`,
  `Papers.arxiv_2303_08186.iteratedDeriv_two_log_ge_neg_one_div_two_mul`

## Source correspondence

* Section 1 (`main.tex`, lines 117–139, 164–180): Eq. (1.1), Eq. (1.2),
  `IsStrongClassicalHeatSolution1D`, `IsSmoothClassicalHeatSolution1D`,
  `deriv_log_gaussHeatKernel1D_sub_sq`, `aronson_benilan_li_yau_bound`,
  `iteratedDeriv_two_log_ge_neg_one_div_two_mul`, `hadamard_pini_bound`,
  `hadamard_pini_bound_global`, `gaussHeatKernel1D_div_eq_hadamard_pini_iff`.
* Section 2 (`main.tex`, lines 238–300): Eq. (2.1) and Widder/Hadamard–Pini proof —
  `IsSmoothClassicalHeatSolution1D.isStrongClassicalHeatSolution1D`,
  `eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D`,
  `eq_of_isStrongClassicalHeatSolution1D_of_nonneg`, `sq_div_sub_sq_div_ge`,
  `sq_div_sub_sq_div_eq_iff`, `gaussHeatKernel1D_ratio_ge`, `gaussHeatKernel1D_ratio_ge_exp`,
  `gaussHeatKernel1D_ratio_eq_iff`, `hadamard_pini_bound_of_isStrongClassicalHeatSolution1D_zero`,
  `hadamard_pini_bound_of_isStrongClassicalHeatSolution1D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08186

open TauCeti.PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped Topology ContDiff

/-! ### One-dimensional Euclidean bridge and Gaussian heat kernel -/

section KernelAndSolutions

private def euc1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun z := z 0
  invFun x := EuclideanSpace.single (0 : Fin 1) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; fin_cases i; simp [EuclideanSpace.single]
  right_inv x := by simp [EuclideanSpace.single]
  norm_map' z := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]; rfl

private lemma euc1Equiv_symm_apply (x : ℝ) :
    euc1Equiv.symm x = EuclideanSpace.single (0 : Fin 1) x := rfl

private lemma integral_euc1_symm (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x : ℝ, f (euc1Equiv.symm x) = ∫ z, f z := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := euc1Equiv.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := euc1Equiv.symm.measurePreserving
  exact hmp.integral_comp' f

private lemma integrable_euc1_symm {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Integrable f volume) : Integrable (fun x : ℝ ↦ f (euc1Equiv.symm x)) volume := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := euc1Equiv.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := euc1Equiv.symm.measurePreserving
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf

/-- The one-dimensional Gaussian heat kernel `g(x, t) = (√(4πt))⁻¹ * exp (-|x|² / (4t))`,
fundamental solution of `∂_t w - ∂_{xx}^2 w = 0` for `t > 0`. -/
def gaussHeatKernel1D (x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-|x| ^ 2 / (4 * t))

/-- Unfolding identity for `gaussHeatKernel1D`. -/
theorem gaussHeatKernel1D_def (x t : ℝ) :
    gaussHeatKernel1D x t = (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-|x| ^ 2 / (4 * t)) := by
  rfl

/-- Equivalent form of `gaussHeatKernel1D` dropping the absolute value inside `|x|²`. -/
theorem gaussHeatKernel1D_eq_exp_sq (x t : ℝ) :
    gaussHeatKernel1D x t = (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) := by
  rw [gaussHeatKernel1D_def, sq_abs]

/-- The one-dimensional Gaussian heat kernel is strictly positive for all `t > 0` and `x : ℝ`. -/
theorem gaussHeatKernel1D_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < gaussHeatKernel1D x t := by
  rw [gaussHeatKernel1D_def]; positivity

@[simp, grind =]
theorem gaussHeatKernel1D_neg_left (x t : ℝ) :
    gaussHeatKernel1D (-x) t = gaussHeatKernel1D x t := by simp [gaussHeatKernel1D_def]

/-- Spatial symmetry of `gaussHeatKernel1D` in differences `x - y`. -/
theorem gaussHeatKernel1D_sub_comm (x y t : ℝ) :
    gaussHeatKernel1D (y - x) t = gaussHeatKernel1D (x - y) t := by
  rw [← gaussHeatKernel1D_neg_left (y - x) t, neg_sub]

/-- Exact bridge from `gaussHeatKernel1D` to `TauCeti.heatKernel` on `EuclideanSpace ℝ (Fin 1)`
for `0 < t`. -/
theorem gaussHeatKernel1D_eq_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussHeatKernel1D x t = TauCeti.heatKernel t (EuclideanSpace.single (0 : Fin 1) x) := by
  have h4πt : 0 ≤ 4 * Real.pi * t := by positivity
  rw [gaussHeatKernel1D_def, TauCeti.heatKernel_apply, finrank_euclideanSpace, Fintype.card_fin,
    Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg h4πt, ← Real.sqrt_eq_rpow]
  rw [show ‖EuclideanSpace.single (0 : Fin 1) x‖ = |x| by
    rw [← euc1Equiv_symm_apply, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]]

/-- Unit-mass normalization `∫ x, gaussHeatKernel1D x t = 1` for `0 < t`. -/
@[simp]
theorem integral_gaussHeatKernel1D {t : ℝ} (ht : 0 < t) : ∫ x, gaussHeatKernel1D x t = 1 := by
  simp_rw [gaussHeatKernel1D_eq_heatKernel ht, ← euc1Equiv_symm_apply]
  exact (integral_euc1_symm (TauCeti.heatKernel t)).trans (TauCeti.integral_heatKernel ht)

/-- Strong classical solution of `∂_t w - ∂_{xx}^2 w = 0` on `ℝ × [τ, T)`: continuous on
`ℝ × [τ, T)`, time-differentiable with continuous `∂_t w` on `ℝ × (τ, T)`, slicewise `C²` in space
on `(τ, T)`, and satisfying `∂_t w - ∂_{xx}^2 w = 0` pointwise on `ℝ × (τ, T)`. -/
def IsStrongClassicalHeatSolution1D (w : ℝ → ℝ → ℝ) (τ T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry w) (univ ×ˢ Ico τ T) ∧
    ((∀ x, ∀ t ∈ Ioo τ T, DifferentiableAt ℝ (fun s ↦ w x s) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w p.1 s) p.2) (univ ×ˢ Ioo τ T)) ∧
    (∀ t ∈ Ioo τ T, ContDiff ℝ 2 (fun x ↦ w x t)) ∧
    ∀ x, ∀ t ∈ Ioo τ T, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0

section SolutionProjections

variable {w : ℝ → ℝ → ℝ} {τ T : ℝ}

@[grind =]
theorem isStrongClassicalHeatSolution1D_iff :
    IsStrongClassicalHeatSolution1D w τ T ↔
      ContinuousOn (Function.uncurry w) (univ ×ˢ Ico τ T) ∧
        ((∀ x, ∀ t ∈ Ioo τ T, DifferentiableAt ℝ (fun s ↦ w x s) t) ∧
          ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w p.1 s) p.2) (univ ×ˢ Ioo τ T)) ∧
        (∀ t ∈ Ioo τ T, ContDiff ℝ 2 (fun x ↦ w x t)) ∧
        ∀ x, ∀ t ∈ Ioo τ T, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0 := by
  rfl

/-- Joint continuity of a strong classical heat solution on `ℝ × [τ, T)`. -/
theorem IsStrongClassicalHeatSolution1D.continuousOn (hw : IsStrongClassicalHeatSolution1D w τ T) :
    ContinuousOn (Function.uncurry w) (univ ×ˢ Ico τ T) := hw.1

/-- Pointwise time differentiability of a strong classical heat solution on `ℝ × (τ, T)`. -/
theorem IsStrongClassicalHeatSolution1D.differentiableAt_time
    (hw : IsStrongClassicalHeatSolution1D w τ T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    DifferentiableAt ℝ (fun s ↦ w x s) t := hw.2.1.1 x t ht

/-- Joint continuity of `∂_t w` on `ℝ × (τ, T)` for a strong classical heat solution. -/
theorem IsStrongClassicalHeatSolution1D.continuousOn_deriv_time
    (hw : IsStrongClassicalHeatSolution1D w τ T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w p.1 s) p.2) (univ ×ˢ Ioo τ T) := hw.2.1.2

/-- Spatial `C²` regularity on each time slice `t ∈ (τ, T)` for a strong classical heat solution. -/
theorem IsStrongClassicalHeatSolution1D.contDiff_space
    (hw : IsStrongClassicalHeatSolution1D w τ T) {t : ℝ} (ht : t ∈ Ioo τ T) :
    ContDiff ℝ 2 (fun x ↦ w x t) := hw.2.2.1 t ht

/-- Pointwise heat equation `∂_t w - ∂_{xx}^2 w = 0` on `ℝ × (τ, T)`. -/
theorem IsStrongClassicalHeatSolution1D.heat_eq (hw : IsStrongClassicalHeatSolution1D w τ T)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0 := hw.2.2.2 x t ht

/-- Equality form `∂_t w = ∂_{xx}^2 w` on `ℝ × (τ, T)` for a strong classical heat solution. -/
theorem IsStrongClassicalHeatSolution1D.deriv_eq_iteratedDeriv
    (hw : IsStrongClassicalHeatSolution1D w τ T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    deriv (fun s ↦ w x s) t = iteratedDeriv 2 (fun y ↦ w y t) x := sub_eq_zero.mp (hw.heat_eq x ht)

/-- Time-translation invariance of strong classical heat solutions by `+ δ`. -/
theorem IsStrongClassicalHeatSolution1D.comp_add_time (δ : ℝ)
    (hw : IsStrongClassicalHeatSolution1D w (τ + δ) (T + δ)) :
    IsStrongClassicalHeatSolution1D (fun x t ↦ w x (t + δ)) τ T := by
  have hcont_shift : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + δ)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨(hw.continuousOn.comp hcont_shift.continuousOn fun p hp ↦
      ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun _ _ ↦ rfl,
    ⟨fun x t ht ↦ (hw.differentiableAt_time x ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
      (differentiableAt_id.add_const δ),
      (hw.continuousOn_deriv_time.comp hcont_shift.continuousOn fun p hp ↦
        ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun p _ ↦
        deriv_comp_add_const (fun s ↦ w p.1 s) δ p.2⟩,
    fun t ht ↦ hw.contDiff_space ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun x t ht ↦ (deriv_comp_add_const (fun s ↦ w x s) δ t).symm ▸
      hw.heat_eq x ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

end SolutionProjections

/-- Smooth classical solution of `∂_t w - ∂_{xx}^2 w = 0` on `S_T = ℝ × (0, T)`: jointly `C^∞` on
`ℝ × (0, T)` and satisfying `∂_t w - ∂_{xx}^2 w = 0` pointwise on `ℝ × (0, T)`. -/
def IsSmoothClassicalHeatSolution1D (w : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ioo 0 T) ∧
    ∀ x, ∀ t ∈ Ioo 0 T, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0

section SmoothProjections

variable {w : ℝ → ℝ → ℝ} {τ T : ℝ}

@[grind =]
theorem isSmoothClassicalHeatSolution1D_iff :
    IsSmoothClassicalHeatSolution1D w T ↔
      ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ioo 0 T) ∧
        ∀ x, ∀ t ∈ Ioo 0 T, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0 := by
  rfl

/-- Joint `C^∞` regularity of a smooth classical heat solution on `ℝ × (0, T)`. -/
theorem IsSmoothClassicalHeatSolution1D.contDiffOn (hw : IsSmoothClassicalHeatSolution1D w T) :
    ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ioo 0 T) := hw.1

/-- Pointwise heat equation `∂_t w - ∂_{xx}^2 w = 0` on `ℝ × (0, T)`. -/
theorem IsSmoothClassicalHeatSolution1D.heat_eq (hw : IsSmoothClassicalHeatSolution1D w T)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0 := hw.2 x t ht

/-- Equality form `∂_t w = ∂_{xx}^2 w` on `ℝ × (0, T)` for a smooth classical heat solution. -/
theorem IsSmoothClassicalHeatSolution1D.deriv_eq_iteratedDeriv
    (hw : IsSmoothClassicalHeatSolution1D w T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ w x s) t = iteratedDeriv 2 (fun y ↦ w y t) x := sub_eq_zero.mp (hw.heat_eq x ht)

private lemma contDiffAt_uncurry_of_isSmooth (hw : IsSmoothClassicalHeatSolution1D w T)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ (Function.uncurry w) (x, t) :=
  hw.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)

private lemma hasDerivAt_uncurry_snd {x t : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry w) (x, t)) :
    HasDerivAt (fun s ↦ w x s) (fderiv ℝ (Function.uncurry w) (x, t) (0, 1)) t := by
  have hemb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (((hasDerivAt_const t x).hasFDerivAt.prodMk (hasDerivAt_id' t).hasFDerivAt).hasDerivAt
      ).congr_deriv (by simp)
  exact HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt hemb

private lemma hasDerivAt_uncurry_fst {x t : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry w) (x, t)) :
    HasDerivAt (fun y ↦ w y t) (fderiv ℝ (Function.uncurry w) (x, t) (1, 0)) x := by
  have hemb : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (((hasDerivAt_id' x).hasFDerivAt.prodMk (hasDerivAt_const x t).hasFDerivAt).hasDerivAt
      ).congr_deriv (by simp)
  exact HasFDerivAt.comp_hasDerivAt x hd.hasFDerivAt hemb

/-- Every smooth classical heat solution on `ℝ × (0, T)` restricts to a strong classical heat
solution on `ℝ × [τ, T)` for every `0 < τ`. -/
theorem IsSmoothClassicalHeatSolution1D.isStrongClassicalHeatSolution1D
    (hw : IsSmoothClassicalHeatSolution1D w T) (hτ : 0 < τ) :
    IsStrongClassicalHeatSolution1D w τ T := by
  have hsub_Ico : (univ : Set ℝ) ×ˢ Ico τ T ⊆ univ ×ˢ Ioo 0 T :=
    fun p hp ↦ ⟨mem_univ _, hτ.trans_le hp.2.1, hp.2.2⟩
  have hsub_Ioo : (univ : Set ℝ) ×ˢ Ioo τ T ⊆ univ ×ˢ Ioo 0 T :=
    fun p hp ↦ ⟨mem_univ _, hτ.trans hp.2.1, hp.2.2⟩
  have hfd_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) p (0, 1)) (univ ×ˢ Ioo 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      (hw.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioo) (by simp))
  have hderiv_eq : ∀ x, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ w x s) (fderiv ℝ (Function.uncurry w) (x, t) (0, 1)) t := fun x t ht ↦
    hasDerivAt_uncurry_snd ((contDiffAt_uncurry_of_isSmooth hw x ht).differentiableAt (by simp))
  refine ⟨hw.contDiffOn.continuousOn.mono hsub_Ico,
    ⟨fun x t ht ↦ (hderiv_eq x t ⟨hτ.trans ht.1, ht.2⟩).differentiableAt,
      (hfd_cont.mono hsub_Ioo).congr fun p hp ↦ (hderiv_eq p.1 p.2 (hsub_Ioo hp).2).deriv⟩,
    fun t ht ↦ contDiff_iff_contDiffAt.mpr fun x ↦
      ((contDiffAt_uncurry_of_isSmooth hw x ⟨hτ.trans ht.1, ht.2⟩).comp x
        (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp),
    fun x t ht ↦ hw.heat_eq x ⟨hτ.trans ht.1, ht.2⟩⟩

end SmoothProjections

/-- For every source center `x₀ : ℝ` and horizon `T : ℝ`, `(x, t) ↦ gaussHeatKernel1D (x - x₀) t`
is a smooth classical solution of the heat equation on `ℝ × (0, T)`. -/
theorem isSmoothClassicalHeatSolution1D_gaussHeatKernel1D (x₀ : ℝ) {T : ℝ} :
    IsSmoothClassicalHeatSolution1D (fun x t ↦ gaussHeatKernel1D (x - x₀) t) T := by
  have ht_ne : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo 0 T, p.2 ≠ 0 := fun p hp ↦ hp.2.1.ne'
  have hpi : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo 0 T, 4 * Real.pi * p.2 ≠ 0 :=
    fun p hp ↦ mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (ht_ne p hp)
  have hcd_aux : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (4 * Real.pi * p.2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(p.1 - x₀) ^ 2 / (4 * p.2))) (univ ×ˢ Ioo 0 T) :=
    (((contDiff_const.mul contDiff_snd).contDiffOn.rpow_const_of_ne (p := -(1 : ℝ) / 2) hpi).mul
      ((((contDiff_fst.sub (contDiff_const (c := x₀))).pow 2).neg.contDiffOn.div
        ((contDiff_const (c := (4 : ℝ))).mul contDiff_snd).contDiffOn
        fun p hp ↦ mul_ne_zero four_ne_zero (ht_ne p hp)).exp))
  have hcd : ContDiffOn ℝ ∞
      (Function.uncurry fun x t ↦ gaussHeatKernel1D (x - x₀) t) (univ ×ˢ Ioo 0 T) :=
    hcd_aux.congr fun p hp ↦ by
      have h4πt : 0 ≤ 4 * Real.pi * p.2 := mul_nonneg (by positivity) hp.2.1.le
      rw [Function.uncurry_apply_pair, gaussHeatKernel1D_eq_exp_sq, Real.sqrt_eq_rpow,
        show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg h4πt]
  refine ⟨hcd, fun x t ht ↦ ?_⟩
  have heq_t : (fun s ↦ gaussHeatKernel1D (x - x₀) s) =ᶠ[𝓝 t]
      fun s ↦ TauCeti.heatKernel s (euc1Equiv.symm (x - x₀)) := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs using gaussHeatKernel1D_eq_heatKernel hs (x - x₀)
  have hdt : deriv (fun s ↦ gaussHeatKernel1D (x - x₀) s) t =
      Δ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin 1) → ℝ) (euc1Equiv.symm (x - x₀)) :=
    heq_t.deriv_eq.trans (TauCeti.hasDerivAt_heatKernel ht.1 (euc1Equiv.symm (x - x₀))).deriv
  have heq_x : (fun y ↦ gaussHeatKernel1D (y - x₀) t) =
      ((fun v ↦ TauCeti.heatKernel t (v + -euc1Equiv.symm x₀)) ∘ euc1Equiv.symm) := by
    ext y; rw [Function.comp_apply, gaussHeatKernel1D_eq_heatKernel ht.1,
      ← euc1Equiv_symm_apply, map_sub, sub_eq_add_neg]
  have hdx : iteratedDeriv 2 (fun y ↦ gaussHeatKernel1D (y - x₀) t) x =
      Δ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin 1) → ℝ) (euc1Equiv.symm (x - x₀)) := by
    rw [← laplacian_eq_iteratedDeriv_real, heq_x, TauCeti.laplacian_comp_linearIsometryEquiv_right,
      Function.comp_apply, TauCeti.laplacian_comp_add_right]
    dsimp only; rw [← sub_eq_add_neg, ← map_sub]
  rw [hdt, hdx, sub_self]

/-- For every `x₀ : ℝ`, `δ > 0`, and `T : ℝ`, `(x, t) ↦ gaussHeatKernel1D (x - x₀) (t + δ)` is a
strong classical heat solution on `ℝ × [0, T)`. -/
theorem isStrongClassicalHeatSolution1D_gaussHeatKernel1D_add (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) :
    IsStrongClassicalHeatSolution1D (fun x t ↦ gaussHeatKernel1D (x - x₀) (t + δ)) 0 T :=
  ((isSmoothClassicalHeatSolution1D_gaussHeatKernel1D x₀ (T := T + δ)
    ).isStrongClassicalHeatSolution1D (by simpa using hδ)).comp_add_time δ

end KernelAndSolutions

/-! ### Widder representation and uniqueness on `ℝ × [τ, T)` -/

section WidderRepresentation1D

private lemma widder_bridge_1d {w : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hw : IsStrongClassicalHeatSolution1D w τ T)
    (hnonneg : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w x t) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    Integrable (fun y ↦ gaussHeatKernel1D (x - y) (t - τ) * w y τ) volume ∧
      w x t = ∫ y, gaussHeatKernel1D (x - y) (t - τ) * w y τ := by
  set T' : ℝ := (t + T) / 2
  set d : ℝ := T' - τ
  have hdt_pos : 0 < t - τ := sub_pos.mpr ht.1
  have htd : t - τ ∈ Ioo 0 d := ⟨hdt_pos, by dsimp only [d, T']; linarith [ht.2]⟩
  set u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s z ↦ w (euc1Equiv z) (s + τ)
  have hcont_map : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (euc1Equiv p.2, p.1 + τ)) :=
    (euc1Equiv.continuous.comp continuous_snd).prodMk (continuous_fst.add continuous_const)
  have hucont : ContinuousOn (Function.uncurry u) (Icc 0 d ×ˢ univ) :=
    (hw.continuousOn.comp hcont_map.continuousOn fun p hp ↦
      ⟨mem_univ _, ⟨by linarith [hp.1.1], by dsimp only [d, T'] at hp; linarith [hp.1.2, ht.2]⟩⟩
    ).congr fun _ _ ↦ rfl
  have hunonneg : ∀ ⦃s⦄, s ∈ Icc 0 d → ∀ z, 0 ≤ u s z := fun s hs z ↦ hnonneg (euc1Equiv z)
    (s + τ) ⟨by linarith [hs.1], by dsimp only [d, T'] at hs; linarith [hs.2, ht.2]⟩
  have hucd : ∀ ⦃s⦄, s ∈ Ioo 0 d → ContDiff ℝ 2 (u s) := fun s hs ↦
    (hw.contDiff_space
      ⟨by linarith [hs.1], by dsimp only [d, T'] at hs; linarith [hs.2, ht.2]⟩).comp
      euc1Equiv.contDiff
  have hudiff : ∀ ⦃s⦄, s ∈ Ioo 0 d → ∀ z, DifferentiableAt ℝ (fun r ↦ u r z) s := fun s hs z ↦
    (hw.differentiableAt_time (euc1Equiv z)
      ⟨by linarith [hs.1], by dsimp only [d, T'] at hs; linarith [hs.2, ht.2]⟩).comp s
      (differentiableAt_id.add_const τ)
  have hudcont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ deriv (fun r ↦ u r p.2) p.1) (Ioo 0 d ×ˢ univ) :=
    (hw.continuousOn_deriv_time.comp hcont_map.continuousOn fun p hp ↦ ⟨mem_univ _,
      ⟨by linarith [hp.1.1], by dsimp only [d, T'] at hp; linarith [hp.1.2, ht.2]⟩⟩).congr
      fun p _ ↦ deriv_comp_add_const (fun r ↦ w (euc1Equiv p.2) r) τ p.1
  have huheat : ∀ ⦃s⦄, s ∈ Ioo 0 d → ∀ z, deriv (fun r ↦ u r z) s = Δ (u s) z := fun s hs z ↦ by
    have hlap : Δ (u s) z = iteratedDeriv 2 (fun y ↦ w y (s + τ)) (euc1Equiv z) := by
      change Δ ((fun y ↦ w y (s + τ)) ∘ euc1Equiv) z = _
      rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
        laplacian_eq_iteratedDeriv_real]
    rw [deriv_comp_add_const (fun r ↦ w (euc1Equiv z) r) τ s, hw.deriv_eq_iteratedDeriv
      (euc1Equiv z) ⟨by linarith [hs.1], by dsimp only [d, T'] at hs; linarith [hs.2, ht.2]⟩, hlap]
  have hint_euc := integrable_heatKernel_mul_of_nonneg_Ioo hucont hunonneg
    (fun _ hs y ↦ (hucd hs).contDiffAt) hudiff huheat le_rfl htd.1 htd.2.le (euc1Equiv.symm x)
  have heq_euc := eq_integral_heatKernel_mul_of_nonneg hucont hunonneg hucd hudiff hudcont huheat
    htd (euc1Equiv.symm x)
  simp only [sub_zero] at hint_euc
  have hfun_eq : (fun y ↦ gaussHeatKernel1D (x - y) (t - τ) * w y τ) =
      fun y ↦ TauCeti.heatKernel (t - τ) (euc1Equiv.symm x - euc1Equiv.symm y) *
        u 0 (euc1Equiv.symm y) := by
    ext y; dsimp only [u]
    rw [zero_add, LinearIsometryEquiv.apply_symm_apply, ← map_sub, euc1Equiv_symm_apply,
      gaussHeatKernel1D_eq_heatKernel hdt_pos]
  refine ⟨hfun_eq ▸ integrable_euc1_symm hint_euc, ?_⟩
  have hux : u (t - τ) (euc1Equiv.symm x) = w x t := by
    dsimp only [u]; rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
  rw [← hux, heq_euc, hfun_eq]
  exact (integral_euc1_symm
    (fun z ↦ TauCeti.heatKernel (t - τ) (euc1Equiv.symm x - z) * u 0 z)).symm

/-- **Gaussian-weighted integrability for nonnegative strong heat solutions on `ℝ × [τ, T)`.** -/
theorem integrable_gaussHeatKernel1D_mul_of_isStrongClassicalHeatSolution1D
    {w : ℝ → ℝ → ℝ} {τ T : ℝ} (hw : IsStrongClassicalHeatSolution1D w τ T)
    (hnonneg : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w x t) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    Integrable (fun y ↦ gaussHeatKernel1D (x - y) (t - τ) * w y τ) :=
  (widder_bridge_1d hw hnonneg x ht).1

/-- **Widder representation theorem on `ℝ × [τ, T)`** (`w ≥ 0`). -/
theorem eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D
    {w : ℝ → ℝ → ℝ} {τ T : ℝ} (hw : IsStrongClassicalHeatSolution1D w τ T)
    (hnonneg : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w x t) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    w x t = ∫ y, gaussHeatKernel1D (x - y) (t - τ) * w y τ :=
  (widder_bridge_1d hw hnonneg x ht).2

/-- **Widder uniqueness theorem on `ℝ × [τ, T)`** for nonnegative strong solutions. -/
theorem eq_of_isStrongClassicalHeatSolution1D_of_nonneg {w₁ w₂ : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hw₁ : IsStrongClassicalHeatSolution1D w₁ τ T) (hw₂ : IsStrongClassicalHeatSolution1D w₂ τ T)
    (hnonneg₁ : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w₁ x t) (hnonneg₂ : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w₂ x t)
    (hinit : ∀ x, w₁ x τ = w₂ x τ) (x : ℝ) {t : ℝ} (ht : t ∈ Ico τ T) :
    w₁ x t = w₂ x t := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact hinit x
  · rw [eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D hw₁ hnonneg₁ x ⟨hlt, ht.2⟩,
      eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D hw₂ hnonneg₂ x ⟨hlt, ht.2⟩]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hinit y])

end WidderRepresentation1D

/-! ### Sharp Gaussian kernel ratio inequality -/

section GaussianRatioInequality

variable {σ₁ σ₂ : ℝ}

/-- Exact completed-square identity underlying the sharp Gaussian ratio bound (`σ₁, σ₂ ≠ 0`,
`σ₂ - σ₁ ≠ 0`). -/
theorem sq_div_sub_sq_div_add_sq_div_eq (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hσ₁₂ : σ₂ - σ₁ ≠ 0)
    (x₁ x₂ y : ℝ) :
    (x₁ - y) ^ 2 / σ₁ - (x₂ - y) ^ 2 / σ₂ + (x₂ - x₁) ^ 2 / (σ₂ - σ₁) =
      ((σ₂ - σ₁) / (σ₁ * σ₂)) * (y - (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁)) ^ 2 := by
  field_simp [hσ₁, hσ₂, hσ₁₂]; ring

/-- Sharp quadratic difference inequality
`(x₁ - y)² / σ₁ - (x₂ - y)² / σ₂ ≥ -(x₂ - x₁)² / (σ₂ - σ₁)` for `0 < σ₁ < σ₂`. -/
theorem sq_div_sub_sq_div_ge (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    (x₁ - y) ^ 2 / σ₁ - (x₂ - y) ^ 2 / σ₂ ≥ -(x₂ - x₁) ^ 2 / (σ₂ - σ₁) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hdiff : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  have hid := sq_div_sub_sq_div_add_sq_div_eq hσ₁.ne' hσ₂.ne' hdiff.ne' x₁ x₂ y
  have hnn : 0 ≤ ((σ₂ - σ₁) / (σ₁ * σ₂)) * (y - (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁)) ^ 2 := by
    positivity
  rw [neg_div]; linarith

/-- Equality holds in `sq_div_sub_sq_div_ge` (`0 < σ₁ < σ₂`) iff
`y = (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁)`. -/
theorem sq_div_sub_sq_div_eq_iff (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    (x₁ - y) ^ 2 / σ₁ - (x₂ - y) ^ 2 / σ₂ = -(x₂ - x₁) ^ 2 / (σ₂ - σ₁) ↔
      y = (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁) := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ
  have hdiff : 0 < σ₂ - σ₁ := sub_pos.mpr hσ
  have hc_pos : 0 < (σ₂ - σ₁) / (σ₁ * σ₂) := by positivity
  have hid := sq_div_sub_sq_div_add_sq_div_eq hσ₁.ne' hσ₂.ne' hdiff.ne' x₁ x₂ y
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hzero : ((σ₂ - σ₁) / (σ₁ * σ₂)) * (y - (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁)) ^ 2 = 0 := by
      rw [← hid, heq, neg_div, neg_add_cancel]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hc_pos.ne'))
  · rintro rfl; rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at hid; rw [neg_div]; linarith

private lemma sqrt_mul_gaussHeatKernel1D_ratio_eq_exp (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₁ x₂ y : ℝ) :
    Real.sqrt (σ₂ / σ₁) * (gaussHeatKernel1D (x₂ - y) σ₂ / gaussHeatKernel1D (x₁ - y) σ₁) =
      Real.exp (((x₁ - y) ^ 2 / σ₁ - (x₂ - y) ^ 2 / σ₂) / 4) := by
  have h4π : 0 ≤ 4 * Real.pi := by positivity
  have hs₁ : (Real.sqrt σ₁) ≠ 0 := (Real.sqrt_pos.mpr hσ₁).ne'
  have hs₂ : (Real.sqrt σ₂) ≠ 0 := (Real.sqrt_pos.mpr hσ₂).ne'
  have hs4π : (Real.sqrt (4 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_assoc', div_eq_iff (gaussHeatKernel1D_pos hσ₁ _).ne', gaussHeatKernel1D_eq_exp_sq,
    gaussHeatKernel1D_eq_exp_sq, Real.sqrt_div hσ₂.le, Real.sqrt_mul h4π, Real.sqrt_mul h4π]
  have hexp_sum : Real.exp (((x₁ - y) ^ 2 / σ₁ - (x₂ - y) ^ 2 / σ₂) / 4) *
      Real.exp (-(x₁ - y) ^ 2 / (4 * σ₁)) = Real.exp (-(x₂ - y) ^ 2 / (4 * σ₂)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ₁.ne', hσ₂.ne']; ring
  rw [show Real.sqrt σ₂ / Real.sqrt σ₁ * ((Real.sqrt (4 * Real.pi) * Real.sqrt σ₂)⁻¹ *
      Real.exp (-(x₂ - y) ^ 2 / (4 * σ₂))) =
      (Real.sqrt (4 * Real.pi) * Real.sqrt σ₁)⁻¹ * Real.exp (-(x₂ - y) ^ 2 / (4 * σ₂)) by
      field_simp [hs₁, hs₂, hs4π], ← hexp_sum]; ring

private lemma sqrt_four_pi_mul_gaussHeatKernel1D_eq_exp {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    Real.sqrt (4 * Real.pi * σ) * gaussHeatKernel1D z σ = Real.exp (-|z| ^ 2 / (4 * σ)) := by
  rw [gaussHeatKernel1D_def, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- **Sharp Gaussian kernel ratio inequality (exponential form)** for `0 < σ₁ < σ₂`. -/
theorem gaussHeatKernel1D_ratio_ge_exp (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    Real.sqrt (σ₂ / σ₁) * (gaussHeatKernel1D (x₂ - y) σ₂ / gaussHeatKernel1D (x₁ - y) σ₁) ≥
      Real.exp (-|x₂ - x₁| ^ 2 / (4 * (σ₂ - σ₁))) := by
  rw [sqrt_mul_gaussHeatKernel1D_ratio_eq_exp hσ₁ (hσ₁.trans hσ), sq_abs]
  refine Real.exp_le_exp.mpr ?_
  have hq := sq_div_sub_sq_div_ge hσ₁ hσ x₁ x₂ y
  have hdiv : -(x₂ - x₁) ^ 2 / (4 * (σ₂ - σ₁)) = (-(x₂ - x₁) ^ 2 / (σ₂ - σ₁)) / 4 := by
    field_simp [(sub_pos.mpr hσ).ne']
  rw [hdiv]; linarith

/-- **Sharp Gaussian kernel ratio inequality** for `0 < σ₁ < σ₂`. -/
theorem gaussHeatKernel1D_ratio_ge (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    Real.sqrt (σ₂ / σ₁) * (gaussHeatKernel1D (x₂ - y) σ₂ / gaussHeatKernel1D (x₁ - y) σ₁) ≥
      Real.sqrt (4 * Real.pi * (σ₂ - σ₁)) * gaussHeatKernel1D (x₂ - x₁) (σ₂ - σ₁) := by
  rw [sqrt_four_pi_mul_gaussHeatKernel1D_eq_exp (sub_pos.mpr hσ)]
  exact gaussHeatKernel1D_ratio_ge_exp hσ₁ hσ x₁ x₂ y

/-- **Sharpness of the Gaussian kernel ratio inequality**: equality holds in
`gaussHeatKernel1D_ratio_ge` (`0 < σ₁ < σ₂`) iff `y = (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁)`. -/
theorem gaussHeatKernel1D_ratio_eq_iff (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (x₁ x₂ y : ℝ) :
    Real.sqrt (σ₂ / σ₁) * (gaussHeatKernel1D (x₂ - y) σ₂ / gaussHeatKernel1D (x₁ - y) σ₁) =
        Real.sqrt (4 * Real.pi * (σ₂ - σ₁)) * gaussHeatKernel1D (x₂ - x₁) (σ₂ - σ₁) ↔
      y = (x₁ * σ₂ - x₂ * σ₁) / (σ₂ - σ₁) := by
  have hdiv : -(x₂ - x₁) ^ 2 / (4 * (σ₂ - σ₁)) = (-(x₂ - x₁) ^ 2 / (σ₂ - σ₁)) / 4 := by
    field_simp [(sub_pos.mpr hσ).ne']
  rw [sqrt_mul_gaussHeatKernel1D_ratio_eq_exp hσ₁ (hσ₁.trans hσ),
    sqrt_four_pi_mul_gaussHeatKernel1D_eq_exp (sub_pos.mpr hσ), sq_abs, Real.exp_eq_exp, hdiv,
    div_left_inj₀ (by norm_num : (4 : ℝ) ≠ 0)]
  exact sq_div_sub_sq_div_eq_iff hσ₁ hσ x₁ x₂ y

end GaussianRatioInequality

/-! ### Classical Hadamard–Pini parabolic Harnack bound -/

section HadamardPiniBound

variable {w : ℝ → ℝ → ℝ} {τ T t₁ t₂ : ℝ}

/-- **Shifted Hadamard–Pini lower bound for nonnegative strong solutions on `ℝ × [τ, T)`**
(`τ < t₁ < t₂ < T`). -/
theorem hadamard_pini_bound_of_isStrongClassicalHeatSolution1D
    (hw : IsStrongClassicalHeatSolution1D w τ T) (hnonneg : ∀ x, ∀ t ∈ Ico τ T, 0 ≤ w x t)
    (ht₁ : τ < t₁) (htt : t₁ < t₂) (ht₂ : t₂ < T) (x₁ x₂ : ℝ) :
    w x₂ t₂ ≥
      w x₁ t₁ * Real.sqrt ((t₁ - τ) / (t₂ - τ)) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) := by
  have hσ₁ : 0 < t₁ - τ := sub_pos.mpr ht₁
  have hσ : t₁ - τ < t₂ - τ := sub_lt_sub_right htt τ
  have hσ₂ : 0 < t₂ - τ := hσ₁.trans hσ
  have ht₁_mem : t₁ ∈ Ioo τ T := ⟨ht₁, htt.trans ht₂⟩
  have ht₂_mem : t₂ ∈ Ioo τ T := ⟨ht₁.trans htt, ht₂⟩
  have hint₁ := integrable_gaussHeatKernel1D_mul_of_isStrongClassicalHeatSolution1D hw hnonneg x₁
    ht₁_mem
  have hint₂ := integrable_gaussHeatKernel1D_mul_of_isStrongClassicalHeatSolution1D hw hnonneg x₂
    ht₂_mem
  rw [eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D hw hnonneg x₁ ht₁_mem,
    eq_integral_gaussHeatKernel1D_of_isStrongClassicalHeatSolution1D hw hnonneg x₂ ht₂_mem]
  set c : ℝ := Real.sqrt ((t₁ - τ) / (t₂ - τ)) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁)))
  rw [show (∫ y, gaussHeatKernel1D (x₁ - y) (t₁ - τ) * w y τ) * Real.sqrt ((t₁ - τ) / (t₂ - τ)) *
      Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) =
    c * ∫ y, gaussHeatKernel1D (x₁ - y) (t₁ - τ) * w y τ by ring, ← integral_const_mul]
  refine integral_mono (hint₁.const_mul c) hint₂ fun y ↦ ?_
  dsimp only
  have hrat := gaussHeatKernel1D_ratio_ge_exp hσ₁ hσ x₁ x₂ y
  rw [show t₂ - τ - (t₁ - τ) = t₂ - t₁ by ring] at hrat
  have hs_inv : Real.sqrt ((t₂ - τ) / (t₁ - τ)) * Real.sqrt ((t₁ - τ) / (t₂ - τ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (t₂ - τ) / (t₁ - τ) * ((t₁ - τ) / (t₂ - τ)) = 1 by field_simp [hσ₁.ne', hσ₂.ne'],
      Real.sqrt_one]
  have hker : c * gaussHeatKernel1D (x₁ - y) (t₁ - τ) ≤ gaussHeatKernel1D (x₂ - y) (t₂ - τ) := by
    have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg ((t₁ - τ) / (t₂ - τ)))
    rwa [← mul_assoc, mul_comm (Real.sqrt ((t₁ - τ) / (t₂ - τ))) (Real.sqrt ((t₂ - τ) / (t₁ - τ))),
      hs_inv, one_mul, le_div_iff₀ (gaussHeatKernel1D_pos hσ₁ _)] at hm
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hker (hnonneg y τ ⟨le_rfl, ht₁.trans (htt.trans ht₂)⟩)

/-- **Hadamard–Pini lower bound for nonnegative strong solutions on `ℝ × [0, T)`**
(`0 < t₁ < t₂ < T`). -/
theorem hadamard_pini_bound_of_isStrongClassicalHeatSolution1D_zero
    (hw : IsStrongClassicalHeatSolution1D w 0 T) (hnonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ w x t)
    (ht₁ : 0 < t₁) (htt : t₁ < t₂) (ht₂ : t₂ < T) (x₁ x₂ : ℝ) :
    w x₂ t₂ ≥ w x₁ t₁ * Real.sqrt (t₁ / t₂) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) := by
  simpa only [sub_zero] using
    hadamard_pini_bound_of_isStrongClassicalHeatSolution1D hw hnonneg ht₁ htt ht₂ x₁ x₂

/-- **Classical Hadamard–Pini parabolic Harnack bound on `ℝ × (0, T)`.** Every smooth positive
classical heat solution `w` on `ℝ × (0, T)` (with no spatial growth or initial-trace assumptions)
satisfies `w x₂ t₂ / w x₁ t₁ ≥ √(t₁ / t₂) * exp (-|x₂ - x₁|² / (4 * (t₂ - t₁)))`
for `0 < t₁ < t₂ < T`. -/
theorem hadamard_pini_bound (hw : IsSmoothClassicalHeatSolution1D w T)
    (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < w x t)
    (ht₁ : 0 < t₁) (htt : t₁ < t₂) (ht₂ : t₂ < T) (x₁ x₂ : ℝ) :
    w x₂ t₂ / w x₁ t₁ ≥ Real.sqrt (t₁ / t₂) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) := by
  have hw₁_pos : 0 < w x₁ t₁ := hpos x₁ t₁ ⟨ht₁, htt.trans ht₂⟩
  have hstep : ∀ τ ∈ Ioo 0 t₁,
      Real.sqrt ((t₁ - τ) / (t₂ - τ)) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) ≤
        w x₂ t₂ / w x₁ t₁ := fun τ hτ ↦ by
    have hle := hadamard_pini_bound_of_isStrongClassicalHeatSolution1D
      (hw.isStrongClassicalHeatSolution1D hτ.1)
      (fun x t ht ↦ (hpos x t ⟨hτ.1.trans_le ht.1, ht.2⟩).le) hτ.2 htt ht₂ x₁ x₂
    rw [le_div_iff₀ hw₁_pos]; linarith
  have hcont : ContinuousAt
      (fun τ : ℝ ↦ Real.sqrt ((t₁ - τ) / (t₂ - τ)) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))))
      0 :=
    (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simp [(ht₁.trans htt).ne']))).mul
      continuousAt_const
  exact le_of_tendsto (by simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT ht₁) hstep)

/-- **Global Hadamard–Pini parabolic Harnack bound on `ℝ × (0, ∞)`** (`0 < t₁ < t₂`). -/
theorem hadamard_pini_bound_global
    (hcd : ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ioi 0))
    (hheat : ∀ x, ∀ t > 0, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0)
    (hpos : ∀ x, ∀ t > 0, 0 < w x t) (ht₁ : 0 < t₁) (htt : t₁ < t₂) (x₁ x₂ : ℝ) :
    w x₂ t₂ / w x₁ t₁ ≥ Real.sqrt (t₁ / t₂) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) :=
  hadamard_pini_bound ⟨hcd.mono (prod_mono Subset.rfl Ioo_subset_Ioi_self), fun x t ht ↦
    hheat x t ht.1⟩ (fun x t ht ↦ hpos x t ht.1) ht₁ htt (lt_add_one t₂) x₁ x₂

/-- **Sharpness of the Hadamard–Pini bound on the fundamental solution**: for `0 < t₁ < t₂`,
equality holds on `gaussHeatKernel1D (x - x₀) t` iff `x₀ = (x₁ * t₂ - x₂ * t₁) / (t₂ - t₁)`. -/
theorem gaussHeatKernel1D_div_eq_hadamard_pini_iff (ht₁ : 0 < t₁) (htt : t₁ < t₂) (x₁ x₂ x₀ : ℝ) :
    gaussHeatKernel1D (x₂ - x₀) t₂ / gaussHeatKernel1D (x₁ - x₀) t₁ =
        Real.sqrt (t₁ / t₂) * Real.exp (-|x₂ - x₁| ^ 2 / (4 * (t₂ - t₁))) ↔
      x₀ = (x₁ * t₂ - x₂ * t₁) / (t₂ - t₁) := by
  have ht₂ : 0 < t₂ := ht₁.trans htt
  have hs_pos : 0 < Real.sqrt (t₂ / t₁) := Real.sqrt_pos.mpr (div_pos ht₂ ht₁)
  have hs_inv : Real.sqrt (t₂ / t₁) * Real.sqrt (t₁ / t₂) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show t₂ / t₁ * (t₁ / t₂) = 1 by field_simp [ht₁.ne', ht₂.ne'], Real.sqrt_one]
  rw [← mul_right_inj' hs_pos.ne', ← mul_assoc, hs_inv, one_mul,
    ← sqrt_four_pi_mul_gaussHeatKernel1D_eq_exp (sub_pos.mpr htt)]
  exact gaussHeatKernel1D_ratio_eq_iff ht₁ htt x₁ x₂ x₀

end HadamardPiniBound

/-! ### Classical Aronson–Bénilan–Li–Yau differential Harnack bound -/

section AronsonBenilanLiYau

private lemma log_gaussHeatKernel1D_eq {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Real.log (gaussHeatKernel1D z t) =
      -Real.log (4 * Real.pi) / 2 - (1 / 2) * Real.log t - (z ^ 2 / 4) * t⁻¹ := by
  have h4π : 0 < 4 * Real.pi := by positivity
  rw [gaussHeatKernel1D_eq_exp_sq, Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr
      (mul_pos h4π ht)).ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    Real.log_sqrt (mul_pos h4π ht).le, Real.log_mul h4π.ne' ht.ne']
  ring

/-- **Exact Aronson–Bénilan–Li–Yau saturation on the fundamental solution**: for all `x, x₀ : ℝ`
and `t > 0`, `∂_t (log g(x - x₀, t)) - |∂_x (log g(x - x₀, t))|² = -1 / (2 * t)`. -/
theorem deriv_log_gaussHeatKernel1D_sub_sq {t : ℝ} (ht : 0 < t) (x x₀ : ℝ) :
    deriv (fun s ↦ Real.log (gaussHeatKernel1D (x - x₀) s)) t -
        |deriv (fun y ↦ Real.log (gaussHeatKernel1D (y - x₀) t)) x| ^ 2 = -1 / (2 * t) := by
  have heq_t : (fun s ↦ Real.log (gaussHeatKernel1D (x - x₀) s)) =ᶠ[𝓝 t]
      fun s ↦ -Real.log (4 * Real.pi) / 2 - (1 / 2) * Real.log s - ((x - x₀) ^ 2 / 4) * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using log_gaussHeatKernel1D_eq hs (x - x₀)
  have hdt : HasDerivAt
      (fun s ↦ -Real.log (4 * Real.pi) / 2 - (1 / 2) * Real.log s - ((x - x₀) ^ 2 / 4) * s⁻¹)
      (0 - (1 / 2) * t⁻¹ - ((x - x₀) ^ 2 / 4) * (-(t ^ 2)⁻¹)) t :=
    ((hasDerivAt_const t (-Real.log (4 * Real.pi) / 2)).sub
      ((Real.hasDerivAt_log ht.ne').const_mul (1 / 2))).sub
      ((hasDerivAt_inv ht.ne').const_mul ((x - x₀) ^ 2 / 4))
  have heq_x : (fun y ↦ Real.log (gaussHeatKernel1D (y - x₀) t)) =
      fun y ↦ (-Real.log (4 * Real.pi) / 2 - (1 / 2) * Real.log t) - (t⁻¹ / 4) * (y - x₀) ^ 2 := by
    ext y; rw [log_gaussHeatKernel1D_eq ht (y - x₀)]; ring
  have hdx : HasDerivAt
      (fun y ↦ (-Real.log (4 * Real.pi) / 2 - (1 / 2) * Real.log t) - (t⁻¹ / 4) * (y - x₀) ^ 2)
      (0 - (t⁻¹ / 4) * (2 * (x - x₀))) x := by
    refine (hasDerivAt_const x _).sub (((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul
      (t⁻¹ / 4)).congr_deriv ?_)
    simp only [id_eq, mul_one, Nat.add_one_sub_one, pow_one]; push_cast; ring
  rw [heq_t.deriv_eq, hdt.deriv, heq_x, hdx.deriv, sq_abs]; field_simp [ht.ne']; ring

/-- **Classical Aronson–Bénilan–Li–Yau differential Harnack inequality on `ℝ × (0, T)`.**
Every smooth positive classical heat solution `w` on `ℝ × (0, T)` (with no spatial growth or
initial-trace assumptions) satisfies `∂_t (log w) - |∂_x (log w)|² ≥ -1 / (2 * t)`. -/
theorem aronson_benilan_li_yau_bound {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : IsSmoothClassicalHeatSolution1D w T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < w x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ Real.log (w x s)) t - |deriv (fun y ↦ Real.log (w y t)) x| ^ 2 ≥
      -1 / (2 * t) := by
  have hw_pos : 0 < w x t := hpos x t ht
  have hw_diff : DifferentiableAt ℝ (Function.uncurry w) (x, t) :=
    (contDiffAt_uncurry_of_isSmooth hw x ht).differentiableAt (by simp)
  set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry w) (x, t)
  have hdt_log : deriv (fun s ↦ Real.log (w x s)) t = L (0, 1) / w x t :=
    ((hasDerivAt_uncurry_snd hw_diff).log hw_pos.ne').deriv
  have hdx_log : deriv (fun y ↦ Real.log (w y t)) x = L (1, 0) / w x t :=
    ((hasDerivAt_uncurry_fst hw_diff).log hw_pos.ne').deriv
  have hray : ∀ v : ℝ,
      deriv (fun s ↦ Real.log (w x s)) t + v * deriv (fun y ↦ Real.log (w y t)) x ≥
        -1 / (2 * t) - v ^ 2 / 4 := fun v ↦ by
    set G : ℝ → ℝ := fun h ↦ Real.log (w (x + v * h) (t + h))
    have h1 : HasDerivAt (fun h : ℝ ↦ x + v * h) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul v).const_add x
    have h2 : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add t
    have hγ : HasDerivAt (fun h : ℝ ↦ (x + v * h, t + h)) (v, 1) 0 :=
      ((h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt).congr_deriv (by simp)
    have hd0 : HasFDerivAt (Function.uncurry w) L (x + v * 0, t + 0) := by
      simpa using hw_diff.hasFDerivAt
    have hw_ray : HasDerivAt (fun h ↦ w (x + v * h) (t + h)) (L (v, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := Function.uncurry w) 0 hd0 hγ
    have hL_lin : L (v, 1) = L (0, 1) + v * L (1, 0) := by
      rw [show ((v, 1) : ℝ × ℝ) = (0, 1) + v • (1, 0) by ext <;> simp,
        map_add, map_smul, smul_eq_mul]
    have hG_deriv : HasDerivAt G
        (deriv (fun s ↦ Real.log (w x s)) t + v * deriv (fun y ↦ Real.log (w y t)) x) 0 := by
      refine (hw_ray.log (by simpa using hw_pos.ne')).congr_deriv ?_
      simp only [mul_zero, add_zero, hL_lin, hdt_log, hdx_log]; ring
    have hG_tend : Tendsto (fun h ↦ h⁻¹ * (G h - G 0)) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ Real.log (w x s)) t + v * deriv (fun y ↦ Real.log (w y t)) x)) := by
      simpa only [zero_add, smul_eq_mul] using hG_deriv.tendsto_slope_zero_right
    have ht1 : Tendsto (fun h ↦ h⁻¹ * (Real.log (t + h) - Real.log t)) (𝓝[>] 0) (𝓝 t⁻¹) := by
      simpa only [smul_eq_mul] using (Real.hasDerivAt_log ht.1.ne').tendsto_slope_zero_right
    have hlog_t_tend : Tendsto
        (fun h ↦ -(1 / 2) * (h⁻¹ * (Real.log (t + h) - Real.log t)) - v ^ 2 / 4) (𝓝[>] 0)
        (𝓝 (-1 / (2 * t) - v ^ 2 / 4)) :=
      (by ring : -(1 / 2) * t⁻¹ - v ^ 2 / 4 = -1 / (2 * t) - v ^ 2 / 4) ▸
        (ht1.const_mul (-(1 / 2))).sub tendsto_const_nhds
    have hstep : ∀ h ∈ Ioo 0 (T - t),
        -(1 / 2) * (h⁻¹ * (Real.log (t + h) - Real.log t)) - v ^ 2 / 4 ≤
          h⁻¹ * (G h - G 0) := fun h hh ↦ by
      have hth_pos : 0 < t + h := by linarith [ht.1, hh.1]
      have hth_lt : t + h < T := by linarith [hh.2]
      have hw_th_pos : 0 < w (x + v * h) (t + h) := hpos (x + v * h) (t + h) ⟨hth_pos, hth_lt⟩
      have hhp := hadamard_pini_bound hw hpos ht.1 (by linarith [hh.1]) hth_lt x (x + v * h)
      have hlog := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr (div_pos ht.1 hth_pos))
        (Real.exp_pos _)) hhp
      rw [Real.log_mul (Real.sqrt_pos.mpr (div_pos ht.1 hth_pos)).ne' (Real.exp_pos _).ne',
        Real.log_sqrt (div_pos ht.1 hth_pos).le, Real.log_div ht.1.ne' hth_pos.ne',
        Real.log_exp, sq_abs, show x + v * h - x = v * h by ring, show t + h - t = h by ring,
        Real.log_div hw_th_pos.ne' hw_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hh.1).le
      refine (le_of_eq ?_).trans (by simpa only [G, mul_zero, add_zero] using hmul)
      field_simp [hh.1.ne']; ring
    exact le_of_tendsto_of_tendsto hlog_t_tend hG_tend
      (eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr ht.2)) hstep)
  have hopt := hray (-2 * deriv (fun y ↦ Real.log (w y t)) x)
  rw [sq_abs]; linarith

/-- **Global Aronson–Bénilan–Li–Yau differential Harnack inequality on `ℝ × (0, ∞)`.** -/
theorem aronson_benilan_li_yau_bound_global {w : ℝ → ℝ → ℝ}
    (hcd : ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ioi 0))
    (hheat : ∀ x, ∀ t > 0, deriv (fun s ↦ w x s) t - iteratedDeriv 2 (fun y ↦ w y t) x = 0)
    (hpos : ∀ x, ∀ t > 0, 0 < w x t) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ Real.log (w x s)) t - |deriv (fun y ↦ Real.log (w y t)) x| ^ 2 ≥
      -1 / (2 * t) :=
  aronson_benilan_li_yau_bound ⟨hcd.mono (prod_mono Subset.rfl Ioo_subset_Ioi_self),
    fun y s hs ↦ hheat y s hs.1⟩ (fun y s hs ↦ hpos y s hs.1) x ⟨ht, lt_add_one t⟩

/-- **Logarithmic second-derivative identity for positive strong heat solutions.** -/
theorem iteratedDeriv_two_log_eq_deriv_log_sub_sq_of_isStrong {w : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hw : IsStrongClassicalHeatSolution1D w τ T) {t : ℝ} (ht : t ∈ Ioo τ T)
    (hpos : ∀ y, 0 < w y t) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.log (w y t)) x =
      deriv (fun s ↦ Real.log (w x s)) t - |deriv (fun y ↦ Real.log (w y t)) x| ^ 2 := by
  set f : ℝ → ℝ := fun y ↦ w y t
  have hf : ContDiff ℝ 2 f := hw.contDiff_space ht
  have hf_diff1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hlog_d : deriv (fun y ↦ Real.log (f y)) = deriv f / f :=
    funext fun y ↦ ((hf_diff1 y).hasDerivAt.log (hpos y).ne').deriv
  have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    have h := (hf.differentiable_iteratedDeriv' 1 x).hasDerivAt
    rwa [iteratedDeriv_one, show deriv (deriv f) x = iteratedDeriv 2 f x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hdt_log : deriv (fun s ↦ Real.log (w x s)) t = deriv (fun s ↦ w x s) t / f x :=
    ((hw.differentiableAt_time x ht).hasDerivAt.log (hpos x).ne').deriv
  have hdiv_d : deriv (deriv f / f) x =
      (iteratedDeriv 2 f x * f x - deriv f x * deriv f x) / f x ^ 2 := by
    simpa only [Pi.div_def] using (hd2.div (hf_diff1 x).hasDerivAt (hpos x).ne').deriv
  have h2_lhs : iteratedDeriv 2 (fun y ↦ Real.log (w y t)) x = deriv (deriv f / f) x := by
    rw [show (fun y ↦ Real.log (w y t)) = fun y ↦ Real.log (f y) from rfl,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hlog_d]
  rw [h2_lhs, hdiv_d, hdt_log, congrFun hlog_d x, Pi.div_apply, sq_abs,
    hw.deriv_eq_iteratedDeriv x ht]
  field_simp [(hpos x).ne']; dsimp only [f]; ring

/-- **Logarithmic second-derivative equivalence on `ℝ × (0, T)`** for smooth positive solutions. -/
theorem iteratedDeriv_two_log_eq_deriv_log_sub_sq {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : IsSmoothClassicalHeatSolution1D w T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < w x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    iteratedDeriv 2 (fun y ↦ Real.log (w y t)) x =
      deriv (fun s ↦ Real.log (w x s)) t - |deriv (fun y ↦ Real.log (w y t)) x| ^ 2 :=
  iteratedDeriv_two_log_eq_deriv_log_sub_sq_of_isStrong
    (hw.isStrongClassicalHeatSolution1D (half_pos ht.1)) ⟨half_lt_self ht.1, ht.2⟩
    (fun y ↦ hpos y t ht) x

/-- **Second-derivative form of the Aronson–Bénilan–Li–Yau inequality** on `ℝ × (0, T)`. -/
theorem iteratedDeriv_two_log_ge_neg_one_div_two_mul {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : IsSmoothClassicalHeatSolution1D w T) (hpos : ∀ x, ∀ t ∈ Ioo 0 T, 0 < w x t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    iteratedDeriv 2 (fun y ↦ Real.log (w y t)) x ≥ -1 / (2 * t) :=
  (iteratedDeriv_two_log_eq_deriv_log_sub_sq hw hpos x ht).symm ▸
    aronson_benilan_li_yau_bound hw hpos x ht

end AronsonBenilanLiYau

end Papers.arxiv_2303_08186

end
