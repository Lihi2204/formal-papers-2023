module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Papers.arxiv_2312_15775.WholeLineSingleResolvent

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Example 4.3: Simple Embedded Eigenvalues `{1, -1}` and Krein Determinant

Formalization of the potential, operator, essential/full spectrum, simple embedded eigenvalues
`{1, -1}`, Erratum E6, and explicit upper-half-plane Krein matrix/determinant from Example `4.3`
(`paper_DN_en_05.tex` lines 874–899) of `arXiv:2312.15775v1`. Spectral Lebesgue decomposition and
absolutely continuous subspace results are proved in `WholeLineExampleACSubspace.lean`.

## Main declarations

* `Papers.«arxiv-2312.15775».example43PotFun`, `example43Pot`, `example43Op`,
  `isSelfAdjoint_example43Op`, `nonDiscreteSpectrum_example43Op`, `spectrum_example43Op`.
* `Papers.«arxiv-2312.15775».example43EigenfunFun`, `example43Eigenfun`,
  `example43Eigenfun_traces_and_inner`, `example43Eigenfun_avg_trace_eq_one_iff`,
  `example43Eigenfun_printed_line896_iff`, `example43Op_apply_example43Eigenfun`,
  `pointSpectrum_example43Op`, `finrank_eigenspace_example43Op`.
* `Papers.«arxiv-2312.15775».singleFreeGammaMatrix_example43Pot`,
  `Papers.«arxiv-2312.15775».singleFreeGammaDet_example43Pot`.

## Source correspondence & errata

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 4,
  Example `4.3`, lines 874–899).
* **Erratum E6 (`paper_DN_en_05.tex`, line 896)**: For `ψ_λ(x) = (2 / (1 + λ²)) e^{-|x|}
  (1 + i λ sign x)` (`(880)`), `(1 / 2) (ψ_λ(-0) + ψ_λ(+0)) = 2 / (1 + λ²)`. Line 896 prints
  `= 2` (which holds at `λ = 0`, not `λ = ±1`), a typo for `= 1` (`↔ λ = ±1`). See
  `example43Eigenfun_avg_trace_eq_one_iff` and `example43Eigenfun_printed_line896_iff`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap Matrix Real

/-! ### Potential `v(x) = 2 i sign(x) e^{-|x|}`, operator `A(v, 0)`, and essential spectrum -/

section PotentialAndSpectrum

/-- Pointwise potential `v(x) = 2 i sign(x) e^{-|x|}` from Example `4.3` (`paper_DN_en_05.tex`
line 877). -/
def example43PotFun (x : ℝ) : ℂ :=
  if 0 < x then 2 * I * Complex.exp (-x) else if x < 0 then -2 * I * Complex.exp x else 0

/-- Definitional unfolding of `example43PotFun`. -/
theorem example43PotFun_def (x : ℝ) :
    example43PotFun x =
      if 0 < x then 2 * I * Complex.exp (-x)
      else if x < 0 then -2 * I * Complex.exp x else 0 := by rfl

private lemma measurable_example43PotFun : Measurable example43PotFun := by
  unfold example43PotFun; exact Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

private lemma norm_example43PotFun (x : ℝ) :
    ‖example43PotFun x‖ = if x = 0 then 0 else 2 * Real.exp (-|x|) := by
  rw [example43PotFun_def]; rcases lt_trichotomy 0 x with hx | rfl | hx
  · simp [hx, hx.ne', abs_of_pos hx, Complex.norm_exp]
  · simp
  · simp [hx, not_lt.2 hx.le, hx.ne, abs_of_neg hx, Complex.norm_exp]

private lemma integrable_exp_neg_abs_mul (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) volume ∧ ∫ x : ℝ, Real.exp (-c * |x|) = 2 / c := by
  have hsplit : (fun x : ℝ ↦ Real.exp (-c * |x|)) = fun x ↦
      (Iic (0 : ℝ)).indicator (fun y ↦ Real.exp (c * y)) x +
        (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp ((-c) * y)) x := funext fun x ↦ by
    rcases le_or_gt x 0 with hx | hx <;> simp [hx, not_lt.2, not_le.2, abs_of_nonpos, abs_of_pos]
  have h1 := (integrableOn_exp_mul_Iic hc 0).integrable_indicator measurableSet_Iic
  have h2 := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).integrable_indicator measurableSet_Ioi
  rw [hsplit]; refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, MeasureTheory.integral_indicator measurableSet_Iic,
    MeasureTheory.integral_indicator measurableSet_Ioi, integral_exp_mul_Iic hc 0,
    integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hc.ne']; ring

/-- `example43PotFun` is integrable on `ℝ` with `∫ ‖v(x)‖ dx = 4`. -/
theorem integrable_example43PotFun :
    Integrable example43PotFun volume ∧ ∫ x : ℝ, ‖example43PotFun x‖ = 4 := by
  have he := integrable_exp_neg_abs_mul 1 zero_lt_one
  have hae : (fun x : ℝ ↦ ‖example43PotFun x‖) =ᵐ[volume] fun x ↦ 2 * Real.exp (-|x|) :=
    (volume.ae_ne 0).mono fun x hx ↦ by simp [norm_example43PotFun, hx]
  refine ⟨(integrable_norm_iff measurable_example43PotFun.aestronglyMeasurable).1
    ((he.1.const_mul 2).congr (hae.symm.mono fun _ h ↦ by simpa using h)), ?_⟩
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
    show (fun a : ℝ ↦ Real.exp (-|a|)) = fun x : ℝ ↦ Real.exp (-1 * |x|) from
      funext fun x ↦ congrArg Real.exp (by ring), he.2]; norm_num

/-- `example43PotFun` belongs to `L²(ℝ; ℂ)`. -/
theorem memLp_example43PotFun : MemLp example43PotFun 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm measurable_example43PotFun.aestronglyMeasurable).2 <|
    ((integrable_exp_neg_abs_mul 2 two_pos).1.const_mul 4).congr
      ((volume.ae_ne 0).mono fun x hx ↦ ?_)
  change 4 * Real.exp (-2 * |x|) = ‖example43PotFun x‖ ^ 2
  rw [norm_example43PotFun, ite_eq_right hx, mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- The `L²(ℝ; ℂ)` potential `v` for Example `4.3`. -/
def example43Pot : L2Real := memLp_example43PotFun.toLp example43PotFun

/-- Definitional unfolding of `example43Pot`. -/
theorem example43Pot_def : example43Pot = memLp_example43PotFun.toLp example43PotFun := by rfl

/-- `example43Pot` agrees almost everywhere with `example43PotFun`. -/
theorem coeFn_example43Pot : (example43Pot : ℝ → ℂ) =ᵐ[volume] example43PotFun :=
  memLp_example43PotFun.coeFn_toLp

/-- The nonlocal momentum operator `A(v, 0) = singleMomentum example43Pot 0` of Example `4.3`. -/
def example43Op : L2Real →ₗ.[ℂ] L2Real := singleMomentum example43Pot 0

/-- Definitional unfolding of `example43Op`. -/
theorem example43Op_def : example43Op = singleMomentum example43Pot 0 := by rfl

/-- **Example `4.3` (self-adjointness)**: `example43Op` is self-adjoint in `L²(ℝ; ℂ)`
(`paper_DN_en_05.tex` line 877). -/
theorem isSelfAdjoint_example43Op : IsSelfAdjoint example43Op :=
  example43Op_def ▸ isSelfAdjoint_singleMomentum example43Pot 0

/-- **Example `4.3` (essential spectrum)**: the non-discrete essential spectrum of `example43Op`
is the entire real line `Set.range Complex.ofReal`. -/
theorem nonDiscreteSpectrum_example43Op :
    example43Op.nonDiscreteSpectrum = Set.range Complex.ofReal := by
  have hI : (I : ℂ).im ≠ 0 := by simp
  let D : L2Real →L[ℂ] L2Real := singleResolventCLM I example43Pot 0 - pointResolventCLM I 0
  have hdiff : example43Op.subInv I - freeMomentum.subInv I = D := by
    rw [example43Op_def, singleMomentum_subInv_eq hI, ← pointMomentum_zero,
      pointMomentum_subInv_eq hI 0]
  have hfg : LinearMap.HasFiniteRange (D : L2Real →ₗ[ℂ] L2Real) := by
    classical
    let S := Submodule.span ℂ ({singleE1Lp I 0, singleE2Lp I example43Pot 0} : Set L2Real)
    have hle : LinearMap.range (D : L2Real →ₗ[ℂ] L2Real) ≤ S := by
      rintro _ ⟨h, rfl⟩; change D h ∈ S
      have hD : D h = (singleGammaDet I example43Pot 0)⁻¹ • ∑ j : Fin 2, ∑ k : Fin 2,
          (singleGammaMatrix I example43Pot 0 j k * ⟪singleELp k (star I) example43Pot 0, h⟫_ℂ) •
            singleELp j I example43Pot 0 := by simp [D, singleResolventCLM_apply]
      rw [hD]; refine S.smul_mem _ (S.sum_mem fun j _ ↦ S.sum_mem fun k _ ↦ S.smul_mem _ ?_)
      fin_cases j <;> exact Submodule.subset_span (by simp)
    have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
    have _ : Module.Finite ℂ (LinearMap.range (D : L2Real →ₗ[ℂ] L2Real)) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact LinearMap.hasFiniteRange_iff_range.2 ((Submodule.fg_top _).1 Module.Finite.fg_top)
  rw [isSelfAdjoint_example43Op.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub
    isSelfAdjoint_freeMomentum isSelfAdjoint_example43Op.I_mem_resolventSet
    isSelfAdjoint_freeMomentum.I_mem_resolventSet (by rw [hdiff]; exact hfg.isCompactOperator),
    nonDiscreteSpectrum_freeMomentum_eq_real, Set.image_univ]

/-- **Example `4.3` (full spectrum)**: `example43Op.spectrum = Set.range Complex.ofReal`. -/
theorem spectrum_example43Op : example43Op.spectrum = Set.range Complex.ofReal :=
  Subset.antisymm (fun z hz ↦ ⟨z.re, Complex.ext rfl
    (isSelfAdjoint_example43Op.spectrum_subset_im_eq_zero hz).symm⟩)
    (nonDiscreteSpectrum_example43Op ▸ LinearPMap.nonDiscreteSpectrum_subset_spectrum example43Op)

end PotentialAndSpectrum

/-! ### Eigenfunctions `(880)`, simplicity, point spectrum `{1, -1}`, and Erratum E6 -/

section EigenfunctionsAndPointSpectrum

private lemma one_add_ofReal_sq_ne_zero (lam : ℝ) : (1 : ℂ) + (lam : ℂ) ^ 2 ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + lam ^ 2 := by positivity
  exact_mod_cast hpos.ne'

/-- Pointwise candidate eigenfunction
`ψ_λ(x) = (2 / (1 + λ²)) e^{-|x|} (1 + i λ sign(x))` from `(880)` (`paper_DN_en_05.tex`
line 880). -/
def example43EigenfunFun (lam : ℝ) (x : ℝ) : ℂ :=
  (2 / (1 + (lam : ℂ) ^ 2)) * Complex.exp (-|x|) *
    (1 + I * lam * (if 0 < x then 1 else if x < 0 then -1 else 0))

/-- Definitional unfolding of `example43EigenfunFun`. -/
theorem example43EigenfunFun_def (lam : ℝ) (x : ℝ) :
    example43EigenfunFun lam x =
      (2 / (1 + (lam : ℂ) ^ 2)) * Complex.exp (-|x|) *
        (1 + I * lam * (if 0 < x then 1 else if x < 0 then -1 else 0)) := by rfl

private def example43EigenfunDerivFun (lam : ℝ) (x : ℝ) : ℂ :=
  if 0 < x then -(2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) * Complex.exp (-x)
  else if x < 0 then (2 / (1 + (lam : ℂ) ^ 2)) * (1 - I * lam) * Complex.exp x else 0

private lemma norm_sq_example43EigenfunFun (lam : ℝ) (x : ℝ) (hx : x ≠ 0) :
    ‖example43EigenfunFun lam x‖ ^ 2 = (4 / (1 + lam ^ 2)) * Real.exp (-2 * |x|) := by
  have h1 : ‖(2 : ℂ) / (1 + (lam : ℂ) ^ 2)‖ = 2 / (1 + lam ^ 2) := by
    rw [show (2 : ℂ) / (1 + (lam : ℂ) ^ 2) = ((2 / (1 + lam ^ 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpm : ‖(1 : ℂ) + I * lam‖ ^ 2 = 1 + lam ^ 2 ∧ ‖(1 : ℂ) - I * lam‖ ^ 2 = 1 + lam ^ 2 :=
    ⟨by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq],
     by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]⟩
  have hexp : ‖Complex.exp (-((|x| : ℝ) : ℂ))‖ ^ 2 = Real.exp (-2 * |x|) := by
    rw [Complex.norm_exp, neg_re, ofReal_re, ← Real.exp_nat_mul]; ring_nf
  have hden : (1 : ℝ) + lam ^ 2 ≠ 0 := by positivity
  rw [example43EigenfunFun_def, norm_mul, norm_mul, mul_pow, mul_pow, h1, hexp]
  rcases hx.lt_or_gt with hlt | hgt
  · simp only [not_lt.2 hlt.le, hlt, ↓reduceIte, mul_neg, mul_one, ← sub_eq_add_neg, hpm.2]
    field_simp [hden]; ring
  · simp only [hgt, ↓reduceIte, mul_one, hpm.1]; field_simp [hden]; ring

/-- For every `lam : ℝ`, `example43EigenfunFun lam` belongs to `L²(ℝ; ℂ)` with squared norm
`4 / (1 + lam ^ 2)`. -/
theorem memLp_example43EigenfunFun (lam : ℝ) : MemLp (example43EigenfunFun lam) 2 volume := by
  have hm : Measurable (example43EigenfunFun lam) := by
    unfold example43EigenfunFun
    exact ((by fun_prop : Measurable fun x : ℝ ↦ (2 / (1 + (lam : ℂ) ^ 2)) *
      Complex.exp (-|x|))).mul (measurable_const.add ((measurable_const.mul measurable_const).mul
        (Measurable.ite measurableSet_Ioi measurable_const
          (Measurable.ite measurableSet_Iio measurable_const measurable_const))))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 <|
    ((integrable_exp_neg_abs_mul 2 two_pos).1.const_mul (4 / (1 + lam ^ 2))).congr
      ((volume.ae_ne 0).mono fun x hx ↦ (norm_sq_example43EigenfunFun lam x hx).symm)

private lemma memLp_example43EigenfunDerivFun (lam : ℝ) :
    MemLp (example43EigenfunDerivFun lam) 2 volume := by
  have hm : Measurable (example43EigenfunDerivFun lam) := by
    unfold example43EigenfunDerivFun
    exact Measurable.ite measurableSet_Ioi (by fun_prop)
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 <|
    ((integrable_exp_neg_abs_mul 2 two_pos).1.const_mul (4 / (1 + lam ^ 2))).congr
      ((volume.ae_ne 0).mono fun x hx ↦ ?_)
  change (4 / (1 + lam ^ 2)) * Real.exp (-2 * |x|) = ‖example43EigenfunDerivFun lam x‖ ^ 2
  rw [← norm_sq_example43EigenfunFun lam x hx]; congr 1
  rw [example43EigenfunDerivFun, example43EigenfunFun_def]
  rcases hx.lt_or_gt with hlt | hgt
  · simp only [not_lt.2 hlt.le, hlt, ↓reduceIte, abs_of_neg hlt, Complex.ofReal_neg, neg_neg]
    congr 1; ring
  · simp only [hgt, ↓reduceIte, abs_of_pos hgt,
      show -(2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) * Complex.exp (-(x : ℂ)) =
        -(2 / (1 + (lam : ℂ) ^ 2) * Complex.exp (-(x : ℂ)) * (1 + I * lam * 1)) by ring,
      norm_neg]

/-- The `L²(ℝ; ℂ)` class `ψ_λ` of `example43EigenfunFun lam` (`(880)`). -/
def example43Eigenfun (lam : ℝ) : L2Real :=
  (memLp_example43EigenfunFun lam).toLp (example43EigenfunFun lam)

/-- Definitional unfolding of `example43Eigenfun`. -/
theorem example43Eigenfun_def (lam : ℝ) : example43Eigenfun lam =
    (memLp_example43EigenfunFun lam).toLp (example43EigenfunFun lam) := by rfl

/-- `example43Eigenfun lam` agrees almost everywhere with `example43EigenfunFun lam`. -/
theorem coeFn_example43Eigenfun (lam : ℝ) : (example43Eigenfun lam : ℝ → ℂ) =ᵐ[volume]
    example43EigenfunFun lam := (memLp_example43EigenfunFun lam).coeFn_toLp

/-- Squared `L²` norm `‖example43Eigenfun lam‖ ^ 2 = 4 / (1 + lam ^ 2)`. -/
theorem norm_sq_example43Eigenfun (lam : ℝ) : ‖example43Eigenfun lam‖ ^ 2 = 4 / (1 + lam ^ 2) := by
  have h1 : ((‖example43Eigenfun lam‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : ℝ, ((‖example43EigenfunFun lam x‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖example43Eigenfun lam‖ ^ 2 : ℝ) : ℂ) = ⟪example43Eigenfun lam,
        example43Eigenfun lam⟫_ℂ by simp [inner_self_eq_norm_sq_to_K], L2.inner_def]
    exact integral_congr_ae ((coeFn_example43Eigenfun lam).mono fun _ hx ↦ by
      simp [hx, inner_self_eq_norm_sq_to_K])
  rw [integral_complex_ofReal] at h1
  rw [Complex.ofReal_inj.1 h1, integral_congr_ae ((volume.ae_ne 0).mono fun x hx ↦
    norm_sq_example43EigenfunFun lam x hx), MeasureTheory.integral_const_mul,
    (integrable_exp_neg_abs_mul 2 two_pos).2]; ring

/-- Every `example43Eigenfun lam` is nonzero in `L²(ℝ; ℂ)`. -/
theorem example43Eigenfun_ne_zero (lam : ℝ) : example43Eigenfun lam ≠ 0 := fun h0 ↦ by
  have hsq := norm_sq_example43Eigenfun lam; rw [h0, norm_zero, sq, mul_zero] at hsq
  linarith [show (0 : ℝ) < 4 / (1 + lam ^ 2) by positivity]

private lemma example43EigenfunFun_hasDerivAt (lam : ℝ) :
    (∀ t ∈ (({0} : Set ℝ)ᶜ \ (∅ : Set ℝ)),
      HasDerivAt (example43EigenfunFun lam) (example43EigenfunDerivFun lam t) t) ∧
    ContinuousOn (example43EigenfunFun lam) (Iio 0) ∧
    ContinuousOn (example43EigenfunFun lam) (Ioi 0) := by
  let cP : ℂ := (2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam)
  let cN : ℂ := (2 / (1 + (lam : ℂ) ^ 2)) * (1 - I * lam)
  have hN : ∀ s < 0, example43EigenfunFun lam s = cN * Complex.exp (s : ℂ) := fun s hs ↦ by
    simp [example43EigenfunFun_def, not_lt.2 hs.le, hs, abs_of_neg hs, cN]; ring
  have hP : ∀ s, 0 < s → example43EigenfunFun lam s = cP * Complex.exp (-(s : ℂ)) := fun s hs ↦ by
    simp [example43EigenfunFun_def, hs, abs_of_pos hs, cP]; ring
  refine ⟨fun t ⟨ht0, _⟩ ↦ ?_,
    (by fun_prop : Continuous fun s : ℝ ↦ cN * Complex.exp s).continuousOn.congr hN,
    (by fun_prop : Continuous fun s : ℝ ↦ cP * Complex.exp (-s)).continuousOn.congr hP⟩
  rcases (mem_compl_singleton_iff.1 ht0).lt_or_gt with hlt | hgt
  · rw [example43EigenfunDerivFun, ite_eq_right (not_lt.2 hlt.le), ite_eq_left hlt]
    exact (by simpa using (hasDerivAt_id t).ofReal_comp.cexp.const_mul cN : HasDerivAt
      (fun s : ℝ ↦ cN * Complex.exp s) (cN * Complex.exp t) t).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) hN)
  · rw [example43EigenfunDerivFun, ite_eq_left hgt,
      show -(2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) = -cP by dsimp [cP]; ring]
    exact (by simpa [neg_mul] using (hasDerivAt_id t).ofReal_comp.neg.cexp.const_mul cP :
      HasDerivAt (fun s : ℝ ↦ cP * Complex.exp (-s)) (-cP * Complex.exp (-t))
        t).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hgt) hP)

/-- For every `lam : ℝ`, `example43Eigenfun lam` belongs to `H¹(ℝ \ {0})`. -/
theorem example43Eigenfun_mem_h1Split (lam : ℝ) : example43Eigenfun lam ∈ h1SplitSubmodule := by
  have h := example43EigenfunFun_hasDerivAt lam; rw [example43Eigenfun_def]
  exact isInH1Split_of_hasDerivAt_off_countable (memLp_example43EigenfunFun lam)
    (memLp_example43EigenfunDerivFun lam) h.2.1 h.2.2 countable_empty h.1

/-- Exact ODE identity `i ψ_λ' + v = λ ψ_λ` (`(886)`) on `ℝ \ {0}` for every `lam : ℝ`. -/
theorem splitWeakDeriv_example43Eigenfun (lam : ℝ) :
    I • splitWeakDeriv ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ + example43Pot =
      (lam : ℂ) • example43Eigenfun lam := by
  have h := example43EigenfunFun_hasDerivAt lam
  have hw : splitWeakDeriv ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ =
      (memLp_example43EigenfunDerivFun lam).toLp (example43EigenfunDerivFun lam) := by
    simpa [example43Eigenfun_def] using splitWeakDeriv_of_hasDerivAt_off_countable
      (memLp_example43EigenfunFun lam) (memLp_example43EigenfunDerivFun lam)
      h.2.1 h.2.2 countable_empty h.1
  rw [hw]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (I • (memLp_example43EigenfunDerivFun lam).toLp _) example43Pot,
    Lp.coeFn_smul I ((memLp_example43EigenfunDerivFun lam).toLp _),
    (memLp_example43EigenfunDerivFun lam).coeFn_toLp, coeFn_example43Pot,
    Lp.coeFn_smul (lam : ℂ) (example43Eigenfun lam), coeFn_example43Eigenfun lam,
    volume.ae_ne 0] with x hadd hsmI hd hv hsml hψ hx0
  rw [hadd, Pi.add_apply, hsmI, Pi.smul_apply, smul_eq_mul, hd, hv, hsml, Pi.smul_apply,
    smul_eq_mul, hψ]
  have hden := one_add_ofReal_sq_ne_zero lam
  dsimp only [example43EigenfunDerivFun, example43EigenfunFun, example43PotFun]
  rcases hx0.lt_or_gt with hlt | hgt
  · simp only [not_lt.2 hlt.le, hlt, ↓reduceIte, abs_of_neg hlt, Complex.ofReal_neg, neg_neg]
    field_simp [hden]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [hgt, ↓reduceIte, abs_of_pos hgt]; field_simp [hden]; ring_nf; rw [Complex.I_sq]; ring

/-- General traces and sesquilinear pairing of `example43Eigenfun lam` for every `lam : ℝ`:
`ψ_λ(-0) = (2 / (1 + λ²))(1 - i λ)`, `ψ_λ(+0) = (2 / (1 + λ²))(1 + i λ)`, and
`⟨ψ_λ, v⟩_{L²} = ⟪example43Pot, example43Eigenfun lam⟫_ℂ = 4 λ / (1 + λ²)`. -/
theorem example43Eigenfun_traces_and_inner_general (lam : ℝ) :
    splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ =
        (2 / (1 + (lam : ℂ) ^ 2)) * (1 - I * lam) ∧
      splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ =
        (2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) ∧
      ⟪example43Pot, example43Eigenfun lam⟫_ℂ = (4 * (lam : ℂ)) / (1 + (lam : ℂ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · let fN : ℝ → ℂ := fun t ↦ (2 / (1 + (lam : ℂ) ^ 2)) * (1 - I * lam) * Complex.exp (t : ℂ)
    rw [show (2 / (1 + (lam : ℂ) ^ 2)) * (1 - I * lam) = fN 0 by simp [fN] ]
    refine splitTraceMinus_eq_of_continuousOn_ae_eq _ (by fun_prop : Continuous fN).continuousOn ?_
    filter_upwards [ae_restrict_of_ae (coeFn_example43Eigenfun lam),
      ae_restrict_mem measurableSet_Iio] with t ht (hlt : t < 0)
    rw [ht, example43EigenfunFun_def]; simp [not_lt.2 hlt.le, hlt, abs_of_neg hlt, fN]; ring
  · let fP : ℝ → ℂ := fun t ↦ (2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) * Complex.exp (-(t : ℂ))
    rw [show (2 / (1 + (lam : ℂ) ^ 2)) * (1 + I * lam) = fP 0 by simp [fP] ]
    refine splitTracePlus_eq_of_continuousOn_ae_eq _ (by fun_prop : Continuous fP).continuousOn ?_
    filter_upwards [ae_restrict_of_ae (coeFn_example43Eigenfun lam),
      ae_restrict_mem measurableSet_Ioi] with t ht (hgt : 0 < t)
    rw [ht, example43EigenfunFun_def]; simp [hgt, abs_of_pos hgt, fP]; ring
  · rw [← integral_mul_star_eq_inner]
    let cL : ℂ := (2 / (1 + (lam : ℂ) ^ 2)) * (2 * (lam : ℂ) + 2 * I)
    let cR : ℂ := (2 / (1 + (lam : ℂ) ^ 2)) * (2 * (lam : ℂ) - 2 * I)
    have hae : (fun x : ℝ ↦ (example43Eigenfun lam : ℝ → ℂ) x * star ((example43Pot : ℝ → ℂ) x))
        =ᵐ[volume] fun x : ℝ ↦ (Iic (0 : ℝ)).indicator (fun y ↦ cL * Complex.exp ((2 : ℂ) * y)) x +
          (Ioi (0 : ℝ)).indicator (fun y ↦ cR * Complex.exp (-(2 : ℂ) * y)) x := by
      filter_upwards [coeFn_example43Eigenfun lam, coeFn_example43Pot, volume.ae_ne 0]
        with x hψ hv hx0
      rw [hψ, hv, example43EigenfunFun_def, example43PotFun_def]
      rcases hx0.lt_or_gt with hlt | hgt
      · rw [indicator_of_mem (mem_Iic.2 hlt.le), indicator_of_notMem (not_lt.2 hlt.le), add_zero]
        simp only [not_lt.2 hlt.le, hlt, ↓reduceIte, abs_of_neg hlt, Complex.ofReal_neg, neg_neg,
          star_mul, star_neg, star_ofNat, Complex.star_def, Complex.conj_I, ← Complex.exp_conj,
          Complex.conj_ofReal, cL]
        calc _ = (2 / (1 + (lam : ℂ) ^ 2) * ((1 - I * lam) * (2 * I))) *
                (Complex.exp (x : ℂ) * Complex.exp (x : ℂ)) := by ring
          _ = _ := by
            rw [← Complex.exp_add, show (x : ℂ) + x = 2 * x by ring]
            congr 1; ring_nf; rw [Complex.I_sq]; ring
      · rw [indicator_of_notMem (not_le.2 hgt), indicator_of_mem (mem_Ioi.2 hgt), zero_add]
        simp only [hgt, ↓reduceIte, abs_of_pos hgt, star_mul, star_ofNat, Complex.star_def,
          Complex.conj_I, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, cR]
        calc _ = (2 / (1 + (lam : ℂ) ^ 2) * ((1 + I * lam) * (-2 * I))) *
                (Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ))) := by ring
          _ = _ := by
            rw [← Complex.exp_add, show -(x : ℂ) + -(x : ℂ) = -(2 : ℂ) * x by ring]
            congr 1; ring_nf; rw [Complex.I_sq]; ring
    have hiL := IntegrableOn.integrable_indicator ((integrableOn_exp_mul_complex_Iic
      (by norm_num : 0 < (2 : ℂ).re) 0).const_mul cL) measurableSet_Iic
    have hiR := IntegrableOn.integrable_indicator ((integrableOn_exp_mul_complex_Ioi
      (by norm_num : (-(2 : ℂ)).re < 0) 0).const_mul cR) measurableSet_Ioi
    rw [integral_congr_ae hae, integral_add hiL hiR,
      MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_exp_mul_complex_Iic (by norm_num) 0,
      integral_exp_mul_complex_Ioi (by norm_num) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, cL, cR]
    field_simp [one_add_ofReal_sq_ne_zero lam]; ring

/-- **Example `4.3` (`(889)` repaired)**: at `λ = 1` and `λ = -1`,
`ψ_λ(+0) = 1 + i λ`, `ψ_λ(-0) = 1 - i λ`, `(1/2)(ψ_λ(-0) + ψ_λ(+0)) = 1`, and
`⟨ψ_λ, v⟩_{L²} = 2 λ`. -/
theorem example43Eigenfun_traces_and_inner {lam : ℝ} (hlam : lam = 1 ∨ lam = -1) :
    splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ = 1 + I * lam ∧
      splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ = 1 - I * lam ∧
      (1 / 2 : ℂ) * (splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ +
        splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩) = 1 ∧
      ⟪example43Pot, example43Eigenfun lam⟫_ℂ = 2 * (lam : ℂ) := by
  obtain ⟨hm, hp, hi⟩ := example43Eigenfun_traces_and_inner_general lam
  have hsq : (lam : ℂ) ^ 2 = 1 := by rcases hlam with rfl | rfl <;> norm_num
  rw [hsq, show (2 : ℂ) / (1 + 1) = 1 by norm_num, one_mul] at hm hp; rw [hsq] at hi
  refine ⟨hp, hm, by rw [hm, hp]; ring, by rw [hi]; ring⟩

/-- **Erratum E6 (`(896)`)**: `(1/2)(ψ_λ(-0) + ψ_λ(+0)) = 1 ↔ lam = 1 ∨ lam = -1`, whereas
`(1/2)(ψ_λ(-0) + ψ_λ(+0)) = 2 ↔ lam = 0`. -/
theorem example43Eigenfun_avg_trace_eq_one_iff (lam : ℝ) :
    ((1 / 2 : ℂ) * (splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ +
      splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩) = 1 ↔
      lam = 1 ∨ lam = -1) ∧
    ((1 / 2 : ℂ) * (splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ +
      splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩) = 2 ↔
      lam = 0) := by
  obtain ⟨hm, hp, _⟩ := example43Eigenfun_traces_and_inner_general lam
  rw [show (1 / 2 : ℂ) * (splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩
    + splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩) =
      2 / (1 + (lam : ℂ) ^ 2) by rw [hm, hp]; ring]
  have hden := one_add_ofReal_sq_ne_zero lam
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩,
    ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩⟩
  · rw [div_eq_iff hden, one_mul] at h
    exact sq_eq_one_iff.1 (by linarith [show 1 + lam ^ 2 = 2 from by exact_mod_cast h.symm])
  · rw [div_eq_iff hden] at h
    nlinarith [show 2 * (1 + lam ^ 2) = 2 from by exact_mod_cast h.symm]

/-- **Erratum E6 (`(896)`)**: the printed trace condition `(1/2)(ψ_λ(-0) + ψ_λ(+0)) = 2` holds
if and only if `lam = 0` (not `λ = ±1`). -/
theorem example43Eigenfun_printed_line896_iff (lam : ℝ) :
    (1 / 2 : ℂ) * (splitTraceMinus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩ +
      splitTracePlus ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩) = 2 ↔ lam = 0 :=
  (example43Eigenfun_avg_trace_eq_one_iff lam).2

/-- For `lam = 1` or `lam = -1`, `example43Eigenfun lam` belongs to `example43Op.domain`. -/
theorem example43Eigenfun_mem_domain {lam : ℝ} (hlam : lam = 1 ∨ lam = -1) :
    example43Eigenfun lam ∈ example43Op.domain := by
  rw [example43Op_def, mem_singleMomentum_domain_iff]
  obtain ⟨hp, hm, _, hi⟩ := example43Eigenfun_traces_and_inner hlam
  refine ⟨example43Eigenfun_mem_h1Split lam, ?_⟩
  rw [hm, hp, hi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- **Example `4.3` (`(892)`)**: for `lam = 1` or `lam = -1`,
`example43Op (example43Eigenfun lam) = (lam : ℂ) • example43Eigenfun lam`. -/
theorem example43Op_apply_example43Eigenfun {lam : ℝ} (hlam : lam = 1 ∨ lam = -1) :
    example43Op ⟨example43Eigenfun lam, example43Eigenfun_mem_domain hlam⟩ =
      (lam : ℂ) • example43Eigenfun lam := by
  have hdom' : example43Eigenfun lam ∈ (singleMomentum example43Pot 0).domain :=
    example43Eigenfun_mem_domain hlam
  change singleMomentum example43Pot 0 ⟨_, hdom'⟩ = _
  rw [singleMomentum_apply example43Pot 0 ⟨_, hdom'⟩ (example43Eigenfun_mem_h1Split lam)]
  obtain ⟨hp, hm, _, _⟩ := example43Eigenfun_traces_and_inner hlam
  rw [hm, hp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show (1 / 2 : ℂ) * (1 - I * lam) + (1 / 2 : ℂ) * 1 * (1 + I * lam) = 1 by ring, one_smul]
  exact splitWeakDeriv_example43Eigenfun lam

private lemma norm_sq_eq_of_isInH1Interval_deriv_ae_eq {a b : ℝ} {u : ℝ → ℂ} (lam : ℝ)
    (hab : a ≤ b) (hu : TauCeti.IsInH1Interval a b u)
    (hd : deriv u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ (-I * (lam : ℂ)) * u t) :
    ‖u b‖ ^ 2 = ‖u a‖ ^ 2 := by
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hu hu
  have h1 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv) hu.isInL2Interval
  have h2 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    hu.isInL2Interval (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv)
  have hzero : ∫ t in a..b, (deriv u t * star (u t) + u t * star (deriv u t)) = 0 := by
    rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      MeasureTheory.integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (hd.mono fun t ht ↦ by
        rw [ht, star_mul, show star (-I * (lam : ℂ)) = I * (lam : ℂ) by
          rw [star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring]
        dsimp only; ring)]; simp
  have hc : u b * star (u b) - u a * star (u a) = ((‖u b‖ ^ 2 - ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj']; push_cast; rfl
  rw [← intervalIntegral.integral_add h1 h2, hzero, hc] at hibp
  linarith [Complex.ofReal_injective hibp.symm]

private lemma eq_zero_of_splitWeakDeriv_eq_neg_I_smul {lam : ℝ} (uS : h1SplitSubmodule)
    (hode : splitWeakDeriv uS = (-I * (lam : ℂ)) • (uS : L2Real)) : (uS : L2Real) = 0 := by
  have hsm (s : Set ℝ) := ae_restrict_of_ae (μ := volume) (s := s)
    (Lp.coeFn_smul (-I * (lam : ℂ)) (uS : L2Real))
  have hR (x : ℝ) (hx : 0 ≤ x) : splitRightRep uS x = 0 :=
    norm_eq_zero.1 <| sq_eq_zero_iff.1 <| tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop x).mono fun R hR ↦ (norm_sq_eq_of_isInH1Interval_deriv_ae_eq lam hR
        (isInH1Interval_splitRightRep uS) (by
          filter_upwards [deriv_splitRightRep_ae_eq uS hx, hsm (Ioo x R),
            ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ hx.trans_lt ht.1)
              (splitRightRep_ae_eq uS)] with t hd hs hr
          rw [hd, hode, hs, Pi.smul_apply, smul_eq_mul, hr])).symm))
      (by simpa using ((continuous_norm.tendsto 0).comp (tendsto_splitRightRep_atTop uS)).pow 2)
  have hL (x : ℝ) (hx : x ≤ 0) : splitLeftRep uS x = 0 :=
    norm_eq_zero.1 <| sq_eq_zero_iff.1 <| tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_le_atBot x).mono fun R hR ↦ norm_sq_eq_of_isInH1Interval_deriv_ae_eq lam hR
        (isInH1Interval_splitLeftRep uS) (by
          filter_upwards [deriv_splitLeftRep_ae_eq uS hx, hsm (Ioo R x),
            ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2.trans_le hx)
              (splitLeftRep_ae_eq uS)] with t hd hs hr
          rw [hd, hode, hs, Pi.smul_apply, smul_eq_mul, hr])))
      (by simpa using ((continuous_norm.tendsto 0).comp (tendsto_splitLeftRep_atBot uS)).pow 2)
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Iio).1 ((splitLeftRep_ae_eq uS).mp
      (ae_restrict_mem measurableSet_Iio |>.mono fun x hlt hx ↦ hx.symm.trans (hL x hlt.le))),
    (ae_restrict_iff' measurableSet_Ioi).1 ((splitRightRep_ae_eq uS).mp
      (ae_restrict_mem measurableSet_Ioi |>.mono fun x hgt hx ↦ hx.symm.trans (hR x hgt.le))),
    Lp.coeFn_zero ℂ 2 volume, volume.ae_ne 0] with x hxL hxR hz0 hx0
  rw [hz0, Pi.zero_apply]; rcases hx0.lt_or_gt with hlt | hgt <;> [exact hxL hlt; exact hxR hgt]

/-- Uniqueness of ODE solutions in `example43Op.domain`: if `ψ ∈ example43Op.domain` satisfies
`example43Op ψ = (lam : ℂ) • ψ` (`lam : ℝ`), then `ψ = c • example43Eigenfun lam` with
`c = (1 / 2) (ψ(-0) + ψ(+0))` and `c * (2 / (1 + lam ^ 2)) = c`. -/
theorem eq_smul_example43Eigenfun_of_apply_eq_smul {lam : ℝ} (ψ : example43Op.domain)
    (heig : example43Op ψ = (lam : ℂ) • (ψ : L2Real)) :
    ∃ c : ℂ, (ψ : L2Real) = c • example43Eigenfun lam ∧ c * (2 / (1 + (lam : ℂ) ^ 2)) = c := by
  have hdom' : (ψ : L2Real) ∈ (singleMomentum example43Pot 0).domain := by
    rw [← example43Op_def]; exact ψ.2
  have hψ := ((mem_singleMomentum_domain_iff example43Pot 0 _).1 hdom').1
  let ψS : h1SplitSubmodule := ⟨(ψ : L2Real), hψ⟩
  let c : ℂ := (1 / 2 : ℂ) * (splitTraceMinus ψS + splitTracePlus ψS)
  let φS : h1SplitSubmodule := ⟨example43Eigenfun lam, example43Eigenfun_mem_h1Split lam⟩
  have hode_ψ : I • splitWeakDeriv ψS + c • example43Pot = (lam : ℂ) • (ψ : L2Real) := by
    have ha := singleMomentum_apply example43Pot 0 ⟨(ψ : L2Real), hdom'⟩ hψ
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at ha
    rw [show (1 / 2 : ℂ) * splitTraceMinus ψS + (1 / 2 : ℂ) * splitTracePlus ψS = c by
      dsimp [c]; ring] at ha; exact ha.symm.trans heig
  have hode_u : splitWeakDeriv (ψS - c • φS) =
      (-I * (lam : ℂ)) • ((ψS - c • φS : h1SplitSubmodule) : L2Real) := by
    have h1 : I • splitWeakDeriv (ψS - c • φS) =
        (lam : ℂ) • ((ψS - c • φS : h1SplitSubmodule) : L2Real) := by
      change I • splitWeakDeriv (ψS - c • φS) = (lam : ℂ) • ((ψ : L2Real) - c • (φS : L2Real))
      rw [map_sub, map_smul, smul_sub, smul_comm I c, smul_sub]
      have hφ' := congrArg (c • ·) (splitWeakDeriv_example43Eigenfun lam)
      rw [smul_add, smul_comm c (lam : ℂ)] at hφ'
      change c • (I • splitWeakDeriv φS) + c • example43Pot =
        (lam : ℂ) • (c • (φS : L2Real)) at hφ'
      linear_combination (norm := module) hode_ψ - hφ'
    rw [show splitWeakDeriv (ψS - c • φS) = (-I) • (I • splitWeakDeriv (ψS - c • φS)) by
      rw [smul_smul, neg_mul, Complex.I_mul_I]; simp, h1, smul_smul]
  have hψ_eq : (ψ : L2Real) = c • example43Eigenfun lam :=
    sub_eq_zero.1 (eq_zero_of_splitWeakDeriv_eq_neg_I_smul (ψS - c • φS) hode_u)
  obtain ⟨hm, hp, _⟩ := example43Eigenfun_traces_and_inner_general lam
  refine ⟨c, hψ_eq, Eq.symm ?_⟩
  change (1 / 2 : ℂ) * (splitTraceMinus ψS + splitTracePlus ψS) = _
  rw [show ψS = c • φS from Subtype.ext hψ_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hm, hp]; ring

/-- **Example `4.3` (exact point spectrum)**: `example43Op.pointSpectrum = {(1 : ℂ), (-1 : ℂ)}`. -/
theorem pointSpectrum_example43Op : example43Op.pointSpectrum = {(1 : ℂ), (-1 : ℂ)} := by
  ext z; rw [LinearPMap.mem_pointSpectrum_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨ψ, hψ_ne, heig⟩
    obtain ⟨lam, rfl⟩ := spectrum_example43Op ▸ example43Op.pointSpectrum_subset_spectrum
      (LinearPMap.mem_pointSpectrum_iff.2 ⟨ψ, hψ_ne, heig⟩)
    obtain ⟨c, hψ_eq, hc_eq⟩ := eq_smul_example43Eigenfun_of_apply_eq_smul ψ heig
    have hmul : 2 / (1 + (lam : ℂ) ^ 2) = 1 := mul_left_cancel₀
      (fun hc0 ↦ hψ_ne (by rw [hψ_eq, hc0, zero_smul])) (hc_eq.trans (mul_one c).symm)
    rw [div_eq_iff (one_add_ofReal_sq_ne_zero lam), one_mul] at hmul
    have hr : 1 + lam ^ 2 = 2 := by exact_mod_cast hmul.symm
    rcases sq_eq_one_iff.1 (by linarith : lam ^ 2 = 1) with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨_, example43Eigenfun_mem_domain (Or.inl rfl)⟩, example43Eigenfun_ne_zero _,
        by simpa using example43Op_apply_example43Eigenfun (Or.inl rfl)⟩
    · exact ⟨⟨_, example43Eigenfun_mem_domain (Or.inr rfl)⟩, example43Eigenfun_ne_zero _,
        by simpa using example43Op_apply_example43Eigenfun (Or.inr rfl)⟩

/-- **Example `4.3` (eigenvalue simplicity)**: for `lam = 1` or `lam = -1`, the geometric
eigenspace `LinearMap.ker (example43Op.smulSub (lam : ℂ))` is `1`-dimensional (`finrank = 1`). -/
theorem finrank_eigenspace_example43Op {lam : ℝ} (hlam : lam = 1 ∨ lam = -1) :
    Module.finrank ℂ (LinearMap.ker (example43Op.smulSub (lam : ℂ))) = 1 := by
  let e : example43Op.domain := ⟨example43Eigenfun lam, example43Eigenfun_mem_domain hlam⟩
  have he_ker : e ∈ LinearMap.ker (example43Op.smulSub (lam : ℂ)) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, example43Op_apply_example43Eigenfun hlam,
      sub_self]
  refine finrank_eq_one ⟨e, he_ker⟩ (fun h0 ↦ example43Eigenfun_ne_zero lam (congrArg
    (fun u : example43Op.domain ↦ (u : L2Real)) (congrArg Subtype.val h0))) fun w ↦ ?_
  have hk := LinearMap.mem_ker.1 w.2; rw [LinearPMap.smulSub_apply, sub_eq_zero] at hk
  obtain ⟨c, hw_eq, _⟩ := eq_smul_example43Eigenfun_of_apply_eq_smul w.1 hk.symm
  exact ⟨c, Subtype.ext (Subtype.ext hw_eq.symm)⟩

end EigenfunctionsAndPointSpectrum

/-! ### Explicit upper-half-plane Krein matrix and determinant `(z² - 1)/(1 - i z)²` -/

section KreinDeterminant

private lemma one_sub_I_mul_ne_zero {z : ℂ} (hz : 0 < z.im) : 1 - I * z ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith

private lemma inner_freeGreenLp_example43Pot {z : ℂ} (hz : 0 < z.im) :
    ⟪freeGreenLp (star z), example43Pot⟫_ℂ = -2 / (1 - I * z) ∧
      ⟪example43Pot, freeGreenLp z⟫_ℂ = -2 / (1 - I * z) := by
  have hden := one_sub_I_mul_ne_zero hz; refine ⟨?_, ?_⟩
  · rw [inner_freeGreenLp_star_eq]
    have hae : (fun y : ℝ ↦ star (freeGreen (star z) y) * (example43Pot : ℝ → ℂ) y) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun y ↦ (-2 : ℂ) * Complex.exp ((I * z - 1) * (y : ℂ))) := by
      filter_upwards [coeFn_example43Pot, volume.ae_ne 0] with y hy hy0
      rw [hy, star_freeGreen_conj z y, freeGreen_apply_pos hz, example43PotFun_def]
      rcases hy0.lt_or_gt with hlt | hgt
      · simp [not_lt.2 hlt.le, show ¬ -y < 0 by linarith, hlt]
      · simp only [hgt, show -y < 0 by linarith, ↓reduceIte, mem_Ioi, indicator_of_mem,
          Complex.ofReal_neg]
        calc _ = (2 * I ^ 2) * (Complex.exp (-I * z * -(y : ℂ)) * Complex.exp (-(y : ℂ))) := by
                ring
          _ = _ := by
            rw [Complex.I_sq, ← Complex.exp_add,
              show -I * z * -(y : ℂ) + -(y : ℂ) = (I * z - 1) * (y : ℂ) by ring]; ring
    rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi
      (by simp; linarith : ((I * z - 1 : ℂ)).re < 0) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [show I * z - 1 ≠ 0 from fun h ↦ hden (by linear_combination -h), hden]; ring
  · rw [← integral_mul_star_eq_inner]
    have hae : (fun y : ℝ ↦ (freeGreenLp z : ℝ → ℂ) y * star ((example43Pot : ℝ → ℂ) y)) =ᵐ[volume]
        (Iic (0 : ℝ)).indicator (fun y ↦ (-2 : ℂ) * Complex.exp ((1 - I * z) * (y : ℂ))) := by
      filter_upwards [coeFn_freeGreenLp z, coeFn_example43Pot, volume.ae_ne 0] with y hg hv hy0
      rw [hg, hv, freeGreen_apply_pos hz, example43PotFun_def]
      rcases hy0.lt_or_gt with hlt | hgt
      · simp only [not_lt.2 hlt.le, hlt, hlt.le, ↓reduceIte, mem_Iic, indicator_of_mem, star_mul,
          star_neg, star_ofNat, Complex.star_def, Complex.conj_I, ← Complex.exp_conj,
          Complex.conj_ofReal]
        calc _ = (2 * I ^ 2) * (Complex.exp (-I * z * (y : ℂ)) * Complex.exp (y : ℂ)) := by ring
          _ = _ := by
            rw [Complex.I_sq, ← Complex.exp_add,
              show -I * z * (y : ℂ) + (y : ℂ) = (1 - I * z) * (y : ℂ) by ring]; ring
      · simp [hgt, not_lt.2 hgt.le, not_le.2 hgt]
    rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.integral_const_mul, integral_exp_mul_complex_Iic
      (by simp; linarith : (0 : ℝ) < (1 - I * z).re) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hden]

private lemma example43Pot_eq_freeGreenLp :
    example43Pot = (-2 : ℂ) • freeGreenLp (-I) + (-2 : ℂ) • freeGreenLp I := by
  refine Lp.ext ?_
  filter_upwards [coeFn_example43Pot, Lp.coeFn_add ((-2 : ℂ) • freeGreenLp (-I))
      ((-2 : ℂ) • freeGreenLp I), Lp.coeFn_smul (-2 : ℂ) (freeGreenLp (-I)),
    coeFn_freeGreenLp (-I), Lp.coeFn_smul (-2 : ℂ) (freeGreenLp I), coeFn_freeGreenLp I,
    volume.ae_ne 0] with x hv hadd hsm1 hg1 hsm2 hg2 hx0
  rw [hv, hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hg1, hsm2, Pi.smul_apply,
    smul_eq_mul, hg2, example43PotFun_def, freeGreen_apply_neg (by simp : (-I : ℂ).im < 0),
    freeGreen_apply_pos (by simp : 0 < (I : ℂ).im)]
  have hI1 : -I * (-I : ℂ) = -1 := by rw [neg_mul, mul_neg, neg_neg, Complex.I_mul_I]
  have hI2 : -I * (I : ℂ) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rcases hx0.lt_or_gt with hlt | hgt
  · simp [hlt, not_lt.2 hlt.le, hI2]; ring
  · simp [hgt, not_lt.2 hgt.le, hI1]; ring

private lemma inner_example43Pot_freeGreenLp_neg_I : ⟪example43Pot, freeGreenLp (-I)⟫_ℂ = -1 := by
  have horth : ⟪freeGreenLp I, freeGreenLp (-I)⟫_ℂ = 0 := by
    rw [← integral_mul_star_eq_inner, MeasureTheory.integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (by
      filter_upwards [coeFn_freeGreenLp (-I), coeFn_freeGreenLp I, volume.ae_ne 0]
        with x h1 h2 hx0
      rw [h1, h2, freeGreen_apply_neg (by simp : (-I : ℂ).im < 0),
        freeGreen_apply_pos (by simp : 0 < (I : ℂ).im)]
      rcases hx0.lt_or_gt with hx | hx <;> simp [hx, not_lt.2 hx.le])]; simp
  have hnegI : (-I : ℂ).im ≠ 0 := by simp
  have hnorm : ‖freeGreenLp (-I)‖ = 1 / Real.sqrt 2 := by
    simpa using norm_freeGreen_eq hnegI
  have hself : ⟪freeGreenLp (-I), freeGreenLp (-I)⟫_ℂ = 1 / 2 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [example43Pot_eq_freeGreenLp, inner_add_left, inner_smul_left, inner_smul_left, horth, hself]
  simp only [map_neg, map_ofNat]; norm_num

private lemma freeResolventCLM_freeGreenLp_eq {z ζ : ℂ} (hz : z.im ≠ 0) (hζ : ζ.im ≠ 0)
    (hne : z ≠ ζ) :
    freeResolventCLM z (freeGreenLp ζ) = (z - ζ)⁻¹ • (freeGreenLp z - freeGreenLp ζ) := by
  let d : L2Real := freeGreenLp z - freeGreenLp ζ
  have hd_split : d ∈ h1SplitSubmodule :=
    h1SplitSubmodule.sub_mem (freeGreenLp_mem_h1Split hz) (freeGreenLp_mem_h1Split hζ)
  have htr (w : ℂ) (hw : w.im ≠ 0) :
      splitTraceMinus ⟨freeGreenLp w, freeGreenLp_mem_h1Split hw⟩ -
        splitTracePlus ⟨freeGreenLp w, freeGreenLp_mem_h1Split hw⟩ = I := by
    rw [freeGreenLp_traceMinus hw, freeGreenLp_tracePlus hw]
    rcases hw.lt_or_gt with h | h <;> simp [h, not_lt.2 h.le]
  have hd_real : d ∈ h1RealSubmodule :=
    mem_h1RealSubmodule_iff_trace_eq.2 ⟨hd_split, sub_eq_zero.1 (by
      rw [show (⟨d, hd_split⟩ : h1SplitSubmodule) = ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩
          - ⟨freeGreenLp ζ, freeGreenLp_mem_h1Split hζ⟩ from rfl, map_sub, map_sub]
      linear_combination htr z hz - htr ζ hζ)⟩
  let u : L2Real := (z - ζ)⁻¹ • d
  have hu_real : u ∈ h1RealSubmodule := h1RealSubmodule.smul_mem _ hd_real
  have hode : freeMomentum ⟨u, hu_real⟩ - z • u = freeGreenLp ζ := by
    rw [freeMomentum_apply_mk hu_real, realWeakDeriv_eq_splitWeakDeriv,
      show (⟨u, h1RealSubmodule_le_h1SplitSubmodule hu_real⟩ : h1SplitSubmodule) = (z - ζ)⁻¹ •
        (⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ - ⟨freeGreenLp ζ, freeGreenLp_mem_h1Split hζ⟩)
        from rfl, map_smul, map_sub, splitWeakDeriv_freeGreenLp hz, splitWeakDeriv_freeGreenLp hζ,
      smul_comm I (z - ζ)⁻¹, smul_sub, smul_smul, smul_smul,
      show I * (-I * z) = z by rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring,
      show I * (-I * ζ) = ζ by rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring]
    rw [show (z - ζ)⁻¹ • (z • freeGreenLp z - ζ • freeGreenLp ζ) -
        z • ((z - ζ)⁻¹ • (freeGreenLp z - freeGreenLp ζ)) =
      ((z - ζ)⁻¹ * (z - ζ)) • freeGreenLp ζ by module, inv_mul_cancel₀ (sub_ne_zero.2 hne),
      one_smul]
  conv_lhs => rw [← freeMomentum_subInv_eq hz, ← hode]
  exact freeMomentum.subInv_apply_sub
    (isSelfAdjoint_freeMomentum.mem_resolventSet_of_im_ne_zero hz) ⟨u, hu_real⟩

private lemma inner_example43Pot_singleFreeE2Lp_ne_I {z : ℂ} (hz : 0 < z.im) (hzI : z ≠ I) :
    ⟪example43Pot, singleFreeE2Lp z example43Pot⟫_ℂ = 4 * z / (1 - I * z) ^ 2 := by
  have hden := one_sub_I_mul_ne_zero hz; have hden' : 1 - z * I ≠ 0 := by rwa [mul_comm]
  have hz_add : z + I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hz_sub : z - I ≠ 0 := sub_ne_zero.2 hzI
  rw [singleFreeE2Lp_def,
    show freeResolventCLM z example43Pot = (-2 : ℂ) • freeResolventCLM z (freeGreenLp (-I)) +
        (-2 : ℂ) • freeResolventCLM z (freeGreenLp I) by
      conv_lhs => rw [example43Pot_eq_freeGreenLp]; rw [map_add, map_smul, map_smul],
    inner_add_right, inner_smul_right, inner_smul_right,
    freeResolventCLM_freeGreenLp_eq hz.ne' (by simp : (-I : ℂ).im ≠ 0)
      (fun h ↦ by have := congrArg Complex.im h; simp at this; linarith),
    freeResolventCLM_freeGreenLp_eq hz.ne' (by simp : (I : ℂ).im ≠ 0) hzI,
    inner_smul_right, inner_sub_right, inner_smul_right, inner_sub_right,
    (inner_freeGreenLp_example43Pot hz).2, inner_example43Pot_freeGreenLp_neg_I,
    (inner_freeGreenLp_example43Pot (by simp : 0 < (I : ℂ).im)).2,
    show (1 : ℂ) - I * I = 2 by rw [Complex.I_mul_I]; norm_num, show z - -I = z + I by ring]
  field_simp [hden, hden', hz_add, hz_sub]; ring_nf; rw [Complex.I_sq]; ring

private lemma inner_example43Pot_singleFreeE2Lp {z : ℂ} (hz : 0 < z.im) :
    ⟪example43Pot, singleFreeE2Lp z example43Pot⟫_ℂ = 4 * z / (1 - I * z) ^ 2 := by
  obtain rfl | hzI := eq_or_ne z I
  · have ht1 : Tendsto (fun t : ℝ ↦ ⟪example43Pot, singleFreeE2Lp (I * (t : ℂ)) example43Pot⟫_ℂ)
        (𝓝[>] (1 : ℝ)) (𝓝 (4 * I / (1 - I * I) ^ 2)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ 4 * (I * (t : ℂ)) / (1 - I * (I * (t : ℂ))) ^ 2) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by
          rw [Complex.ofReal_one, mul_one, show (1 : ℂ) - I * I = 2 by
            rw [Complex.I_mul_I]; norm_num]
          exact pow_ne_zero 2 two_ne_zero)
      refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ ↦
        4 * (I * (t : ℂ)) / (1 - I * (I * (t : ℂ))) ^ 2) (𝓝[>] (1 : ℝ))
          (𝓝 (4 * I / (1 - I * I) ^ 2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      exact (inner_example43Pot_singleFreeE2Lp_ne_I (by simp; linarith)
        fun h ↦ by have := congrArg Complex.im h; simp at this; linarith).symm
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g := fun t : ℝ ↦
        ‖example43Pot‖ * |t - 1| * t⁻¹ * ‖freeResolventCLM I example43Pot‖) ?_ ?_) ht1
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have htz : (I * (t : ℂ)).im ≠ 0 := by simp; linarith
      have hRw (w : ℂ) (hw : w.im ≠ 0) : freeMomentum.resolvent w = -freeResolventCLM w := by
        rw [← freeMomentum_subInv_eq hw, LinearPMap.subInv_eq_neg_resolvent
          (isSelfAdjoint_freeMomentum.mem_resolventSet_of_im_ne_zero hw), neg_neg]
      have hnorm := congrArg norm <| congrArg (fun T : L2Real →L[ℂ] L2Real ↦ T example43Pot)
        (LinearPMap.resolvent_sub_resolvent
          (isSelfAdjoint_freeMomentum.mem_resolventSet_of_im_ne_zero htz)
          isSelfAdjoint_freeMomentum.I_mem_resolventSet)
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hRw _ htz,
        hRw _ (by simp : (I : ℂ).im ≠ 0), neg_apply, map_neg, neg_neg] at hnorm
      rw [show -freeResolventCLM (I * (t : ℂ)) example43Pot - -freeResolventCLM I example43Pot =
            -(freeResolventCLM (I * (t : ℂ)) example43Pot - freeResolventCLM I example43Pot)
          by abel, norm_neg, norm_smul, show I - I * (t : ℂ) = -(((t - 1 : ℝ) : ℂ) * I) by
          push_cast; ring, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs] at hnorm
      rw [singleFreeE2Lp_def, singleFreeE2Lp_def, ← inner_sub_right]
      have hb : ‖freeResolventCLM (I * (t : ℂ)) example43Pot - freeResolventCLM I example43Pot‖ ≤
          |t - 1| * (t⁻¹ * ‖freeResolventCLM I example43Pot‖) := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_freeResolventCLM_le htz).trans_eq
            (by simp [abs_of_pos (by linarith : 0 < t)])) (norm_nonneg _))) (abs_nonneg _)
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hb
        (norm_nonneg _)).trans_eq (by ring))
    · exact (by simpa using (((tendsto_const_nhds.mul ((continuous_sub_right (1 : ℝ)).abs.tendsto
        1)).mul (continuousAt_inv₀ one_ne_zero).tendsto).mul tendsto_const_nhds) :
        Tendsto (fun t : ℝ ↦ ‖example43Pot‖ * |t - 1| * t⁻¹ * ‖freeResolventCLM I example43Pot‖)
          (𝓝 (1 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  · exact inner_example43Pot_singleFreeE2Lp_ne_I hz hzI

/-- **Example `4.3` (Krein matrix)**: for `0 < z.im`, `singleFreeGammaMatrix z example43Pot 0` has
entries `4 z / (1 - i z)²`, `(1 + i z) / (1 - i z)`, `(1 + i z) / (1 - i z)`, `i / 2`. -/
theorem singleFreeGammaMatrix_example43Pot {z : ℂ} (hz : 0 < z.im) :
    singleFreeGammaMatrix z example43Pot 0 =
      !![4 * z / (1 - I * z) ^ 2, (1 + I * z) / (1 - I * z);
         (1 + I * z) / (1 - I * z), I / 2] := by
  have hden := one_sub_I_mul_ne_zero hz
  obtain ⟨hG1, hG2⟩ := inner_freeGreenLp_example43Pot hz
  rw [singleFreeGammaMatrix_def]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      inner_example43Pot_singleFreeE2Lp hz, hz, not_lt.2 hz.le, ↓reduceIte]
  · simp
  · rw [hG1]; field_simp [hden]; ring
  · rw [hG2]; field_simp [hden]; ring
  · ring

/-- **Example `4.3` (Krein determinant `(z² - 1) / (1 - i z)²`)**: for `0 < z.im`,
`singleFreeGammaDet z example43Pot 0 = (z ^ 2 - 1) / (1 - I * z) ^ 2`. -/
theorem singleFreeGammaDet_example43Pot {z : ℂ} (hz : 0 < z.im) :
    singleFreeGammaDet z example43Pot 0 = (z ^ 2 - 1) / (1 - I * z) ^ 2 := by
  have hden := one_sub_I_mul_ne_zero hz
  rw [singleFreeGammaDet_def, singleFreeGammaMatrix_example43Pot hz, Matrix.det_fin_two_of]
  field_simp [hden]; ring_nf; rw [Complex.I_sq]; ring

end KreinDeterminant

end

end Papers.arxiv_2312_15775
