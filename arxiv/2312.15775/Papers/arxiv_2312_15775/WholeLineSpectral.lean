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
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Whole-Line Essential Spectrum, Eigenvalue Criterion, and Explicit Examples

Formalization of Section 4 (`paper_DN_en_05.tex` lines 824–873) of `arXiv:2312.15775v1`:
* Essential and full spectra of `singleMomentum v α` and `nonlocalMomentum v₁ v₂ α`: finite-rank /
  compact resolvent perturbation over `freeMomentum`, giving `σ_ess = σ = ℝ` and `σ_disc = ∅`.
* Theorem `4.1` (`(4.1)`–`(4.4)`): improper-integral necessary and sufficient criterion for real
  eigenvalues `λ ∈ ℝ` of `singleMomentum v α`, `L¹(ℝ)` specialization, and multiplicity one.
* Example `4.1` (step potential on `(0, 1)`) and Example `4.2` + **Erratum E5** (exponential
  potential on `(0, ∞)` and counterexample to the printed eigenfunction formula omitting
  `e^{-iγx}`).

## Main declarations

* `finrank_range_singleMomentum_subInv_sub_freeMomentum_le_two`,
  `nonDiscreteSpectrum_singleMomentum`, `spectrum_singleMomentum`,
  `nonDiscreteSpectrum_nonlocalMomentum`, `spectrum_nonlocalMomentum`.
* `HasSingleEigenImproperLimit`, `IsSingleNormalizedEigenfun`,
  `mem_pointSpectrum_singleMomentum_iff`, `mem_pointSpectrum_singleMomentum_iff_of_integrable`,
  `finrank_ker_smulSub_singleMomentum_le_one`, `finrank_ker_smulSub_singleMomentum_eq_one`.
* `example41Pot`, `example41Eigenfun`, `zero_mem_pointSpectrum_example41Pot_iff`,
  `pointSpectrum_example41Pot`, `example42Pot`, `example42Eigenfun`, `pointSpectrum_example42Pot`,
  `example42_printed_eigenfun_counterexample`.

## Source correspondence & errata

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 4,
  lines 824–873).
* **Erratum E5 (Example `4.2`, line 865)**: For $v(x) = \theta(x) k e^{-(1 + i\gamma)x}$ and
  $k = 2 i e^{i\alpha}$, line 865 writes $\psi_\gamma(x) = \theta(x)(-i k e^{-x})$, omitting
  $e^{-i\gamma x}$ derived on line 870 ($\psi_\gamma = -i v$). Repaired in `example42Eigenfun` and
  refuted at $\gamma = 1, \alpha = 0, k = 2 i$ in `example42_printed_eigenfun_counterexample`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add, show a * b + -a * b = 0 by ring, Complex.exp_zero]
private lemma star_exp_I_mul (α : ℝ) : star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  ((hf.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma ae_of_ae_restrict_Iio_Ioi {P : ℝ → Prop} (hL : ∀ᵐ x ∂volume.restrict (Iio 0), P x)
    (hR : ∀ᵐ x ∂volume.restrict (Ioi 0), P x) : ∀ᵐ x ∂volume, P x := by
  have hu : ∀ᵐ x ∂volume.restrict (Iio (0 : ℝ) ∪ Ioi 0), P x := by
    rw [ae_restrict_union_iff]; exact ⟨hL, hR⟩
  rwa [show Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ from by ext t; exact ne_iff_lt_or_gt.symm,
    Measure.restrict_congr_set (ae_eq_univ.2 (by simp)), Measure.restrict_univ] at hu

private lemma hasFiniteRange_of_range_le_span (T : L2Real →L[ℂ] L2Real) (F : Finset L2Real)
    (hle : LinearMap.range (T : L2Real →ₗ[ℂ] L2Real) ≤ Submodule.span ℂ (F : Set L2Real)) :
    LinearMap.HasFiniteRange (T : L2Real →ₗ[ℂ] L2Real) := by
  let S : Submodule ℂ L2Real := Submodule.span ℂ (F : Set L2Real)
  have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have _ : Module.Finite ℂ (LinearMap.range (T : L2Real →ₗ[ℂ] L2Real)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact LinearMap.hasFiniteRange_iff_range.2 ((Submodule.fg_top _).1 Module.Finite.fg_top)

/-! ### Essential and full spectra of `singleMomentum` and `nonlocalMomentum` -/

section EssentialAndFullSpectrum

private lemma singleResolvent_sub_freeResolvent_span (z : ℂ) (v : L2Real)
    (α : ℝ) (h : L2Real) :
    ∃ c₀ c₁ : ℂ, (singleResolventCLM z v α - freeResolventCLM z) h =
        c₀ • freeGreenLp z + c₁ • singleE2Lp z v α := by
  let Γ := singleGammaMatrix z v α
  let d₀ := (singleGammaDet z v α)⁻¹ * (Γ 0 0 * ⟪singleE1Lp (star z) α, h⟫_ℂ +
    Γ 0 1 * ⟪singleE2Lp (star z) v α, h⟫_ℂ)
  let d₁ := (singleGammaDet z v α)⁻¹ * (Γ 1 0 * ⟪singleE1Lp (star z) α, h⟫_ℂ +
    Γ 1 1 * ⟪singleE2Lp (star z) v α, h⟫_ℂ)
  refine ⟨pointBeta z α * ⟪freeGreenLp (star z), h⟫_ℂ + d₀ * pointW z α, d₁, ?_⟩
  rw [sub_apply, singleResolventCLM_apply, pointResolventCLM_eq_freeResolventCLM_add z α,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [singleELp_zero, singleELp_one]
  rw [singleE1Lp_def z α]; dsimp only [d₀, d₁, Γ]; module

private lemma range_singleResolvent_sub_freeResolvent_le (z : ℂ) (v : L2Real)
    (α : ℝ) (F : Finset L2Real) (h0 : freeGreenLp z ∈ F) (h1 : singleE2Lp z v α ∈ F) :
    LinearMap.range ((singleResolventCLM z v α - freeResolventCLM z :
      L2Real →L[ℂ] L2Real) : L2Real →ₗ[ℂ] L2Real) ≤ Submodule.span ℂ (F : Set L2Real) := by
  rintro _ ⟨h, rfl⟩
  obtain ⟨c₀, c₁, heq⟩ := singleResolvent_sub_freeResolvent_span z v α h
  change (singleResolventCLM z v α - freeResolventCLM z) h ∈ Submodule.span ℂ (F : Set L2Real)
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

/-- **Rank-at-most-2 free-resolvent perturbation**: for nonreal `z`, the resolvent difference
`(singleMomentum v α).subInv z - freeMomentum.subInv z` has range of dimension at most `2`. -/
theorem finrank_range_singleMomentum_subInv_sub_freeMomentum_le_two {z : ℂ} (hz : z.im ≠ 0)
    (v : L2Real) (α : ℝ) :
    Module.finrank ℂ (LinearMap.range
      (((singleMomentum v α).subInv z - freeMomentum.subInv z : L2Real →L[ℂ] L2Real) :
        L2Real →ₗ[ℂ] L2Real)) ≤ 2 := by
  classical
  rw [singleMomentum_subInv_eq hz v α, freeMomentum_subInv_eq hz]
  let F : Finset L2Real := {freeGreenLp z, singleE2Lp z v α}
  have _ : Module.Finite ℂ (Submodule.span ℂ (F : Set L2Real)) :=
    FiniteDimensional.span_of_finite ℂ F.finite_toSet
  exact (Submodule.finrank_mono (range_singleResolvent_sub_freeResolvent_le z v α F
    (by simp [F]) (by simp [F]))).trans
    ((finrank_span_le_card (F : Set L2Real)).trans (by simpa [F] using Finset.card_le_two))

/-- For nonreal `z`, `(singleMomentum v α).subInv z - freeMomentum.subInv z` is compact. -/
theorem isCompactOperator_singleMomentum_subInv_sub_freeMomentum {z : ℂ} (hz : z.im ≠ 0)
    (v : L2Real) (α : ℝ) :
    IsCompactOperator ((singleMomentum v α).subInv z - freeMomentum.subInv z) := by
  classical
  rw [singleMomentum_subInv_eq hz v α, freeMomentum_subInv_eq hz]
  let F : Finset L2Real := {freeGreenLp z, singleE2Lp z v α}
  exact LinearMap.HasFiniteRange.isCompactOperator (hasFiniteRange_of_range_le_span _ F
    (range_singleResolvent_sub_freeResolvent_le z v α F (by simp [F]) (by simp [F])))

private lemma spectrum_eq_real_of_nonDiscreteSpectrum {T : L2Real →ₗ.[ℂ] L2Real}
    (hT : IsSelfAdjoint T) (hess : T.nonDiscreteSpectrum = Set.range Complex.ofReal) :
    T.spectrum = Set.range Complex.ofReal := by
  refine Subset.antisymm (fun z hz ↦ ?_) (hess ▸ LinearPMap.nonDiscreteSpectrum_subset_spectrum T)
  have him : z.im = 0 := by simpa using hT.spectrum_subset_im_eq_zero hz
  exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

private lemma discreteSpectrum_eq_empty_of_eq {T : L2Real →ₗ.[ℂ] L2Real}
    (h : T.nonDiscreteSpectrum = T.spectrum) : T.discreteSpectrum = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hz ↦
    (h.symm ▸ T.discreteSpectrum_subset_spectrum hz).2 hz

/-- **Essential spectrum of `singleMomentum v α`** (`paper_DN_en_05.tex` line 826). -/
theorem nonDiscreteSpectrum_singleMomentum (v : L2Real) (α : ℝ) :
    (singleMomentum v α).nonDiscreteSpectrum = Set.range Complex.ofReal := by
  have hSA := isSelfAdjoint_singleMomentum v α
  have hFree := isSelfAdjoint_freeMomentum
  rw [hSA.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub hFree hSA.I_mem_resolventSet
      hFree.I_mem_resolventSet
      (isCompactOperator_singleMomentum_subInv_sub_freeMomentum (by simp) v α),
    nonDiscreteSpectrum_freeMomentum_eq_real, Set.image_univ]

/-- **Full spectrum of `singleMomentum v α`** (`paper_DN_en_05.tex` line 826). -/
theorem spectrum_singleMomentum (v : L2Real) (α : ℝ) :
    (singleMomentum v α).spectrum = Set.range Complex.ofReal :=
  spectrum_eq_real_of_nonDiscreteSpectrum (isSelfAdjoint_singleMomentum v α)
    (nonDiscreteSpectrum_singleMomentum v α)

/-- `singleMomentum v α` has empty discrete spectrum (all eigenvalues are embedded in `ℝ`). -/
theorem discreteSpectrum_singleMomentum (v : L2Real) (α : ℝ) :
    (singleMomentum v α).discreteSpectrum = ∅ :=
  discreteSpectrum_eq_empty_of_eq
    ((nonDiscreteSpectrum_singleMomentum v α).trans (spectrum_singleMomentum v α).symm)

/-- Self-adjointness of `nonlocalMomentum v₁ v₂ α` via bounded perturbation of `singleMomentum`. -/
theorem isSelfAdjoint_nonlocalMomentum_of_single (v₁ v₂ : L2Real) (α : ℝ) :
    IsSelfAdjoint (nonlocalMomentum v₁ v₂ α) := by
  rw [nonlocalMomentum_eq_vadd_singleMomentum]
  exact LinearPMap.isSelfAdjoint_perturb_bounded
    (isSelfAdjoint_singleMomentum _ α) (isSelfAdjoint_nonlocalDiffOp v₁ v₂ α)

private lemma subInv_vadd_sub_eq {A : L2Real →ₗ.[ℂ] L2Real} (hA : IsSelfAdjoint A)
    {V : L2Real →L[ℂ] L2Real} (hV : IsSelfAdjoint V) {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) :
    (((V : L2Real →ₗ[ℂ] L2Real) +ᵥ A).subInv z - A.subInv z) h =
      -(((V : L2Real →ₗ[ℂ] L2Real) +ᵥ A).subInv z (V (A.subInv z h))) := by
  let B := (V : L2Real →ₗ[ℂ] L2Real) +ᵥ A
  have hzA := hA.mem_resolventSet_of_im_ne_zero hz
  have hzB := (LinearPMap.isSelfAdjoint_perturb_bounded hA hV).mem_resolventSet_of_im_ne_zero hz
  let u := A.subInv z h
  have huA : u ∈ A.domain := A.subInv_apply_mem_domain hzA h
  have hBu : B ⟨u, huA⟩ - z • u = V u + h := by
    change V u + A ⟨u, huA⟩ - z • u = V u + h
    rw [add_sub_assoc, A.apply_subInv_sub hzA h]
  have hinv : B.subInv z (V u) + B.subInv z h = u := by
    have h0 := B.subInv_apply_sub hzB ⟨u, huA⟩
    rwa [hBu, map_add] at h0
  have hsub : ∀ x y w : L2Real, x + y = w → y - w = -x := fun _ _ _ hw ↦ by subst hw; abel
  rw [sub_apply]; exact hsub (B.subInv z (V u)) (B.subInv z h) u hinv

/-- For nonreal `z`, `(nonlocalMomentum v₁ v₂ α).subInv z - freeMomentum.subInv z` is compact. -/
theorem isCompactOperator_nonlocalMomentum_subInv_sub_freeMomentum {z : ℂ} (hz : z.im ≠ 0)
    (v₁ v₂ : L2Real) (α : ℝ) :
    IsCompactOperator ((nonlocalMomentum v₁ v₂ α).subInv z - freeMomentum.subInv z) := by
  classical
  let w : L2Real := v₁ + Complex.exp (I * α) • v₂
  let A := singleMomentum w α
  let V := nonlocalDiffOp v₁ v₂ α
  let B := (V : L2Real →ₗ[ℂ] L2Real) +ᵥ A
  have hdiff : (nonlocalMomentum v₁ v₂ α).subInv z - freeMomentum.subInv z =
      (B.subInv z - A.subInv z) + (A.subInv z - freeMomentum.subInv z) := by
    rw [nonlocalMomentum_eq_vadd_singleMomentum]; abel
  rw [hdiff]
  let F : Finset L2Real := {B.subInv z v₁, B.subInv z v₂, freeGreenLp z, singleE2Lp z w α}
  refine LinearMap.HasFiniteRange.isCompactOperator (hasFiniteRange_of_range_le_span _ F ?_)
  rintro _ ⟨h, rfl⟩
  let S := Submodule.span ℂ (F : Set L2Real)
  change ((B.subInv z - A.subInv z) + (A.subInv z - freeMomentum.subInv z)) h ∈ S
  rw [add_apply]
  refine S.add_mem ?_ ?_
  · rw [subInv_vadd_sub_eq (isSelfAdjoint_singleMomentum w α)
        (isSelfAdjoint_nonlocalDiffOp v₁ v₂ α) hz h,
      nonlocalDiffOp_apply, map_sub, map_smul, map_smul]
    exact S.neg_mem (S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F, B, V, A])))
      (S.smul_mem _ (Submodule.subset_span (by simp [F, B, V, A]))))
  · rw [singleMomentum_subInv_eq hz w α, freeMomentum_subInv_eq hz]
    exact range_singleResolvent_sub_freeResolvent_le z w α F (by simp [F]) (by simp [F]) ⟨h, rfl⟩

/-- **Essential spectrum of `nonlocalMomentum v₁ v₂ α`**. -/
theorem nonDiscreteSpectrum_nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).nonDiscreteSpectrum = Set.range Complex.ofReal := by
  have hSA := isSelfAdjoint_nonlocalMomentum_of_single v₁ v₂ α
  have hFree := isSelfAdjoint_freeMomentum
  rw [hSA.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub hFree hSA.I_mem_resolventSet
      hFree.I_mem_resolventSet
      (isCompactOperator_nonlocalMomentum_subInv_sub_freeMomentum (by simp) v₁ v₂ α),
    nonDiscreteSpectrum_freeMomentum_eq_real, Set.image_univ]

/-- **Full spectrum of `nonlocalMomentum v₁ v₂ α`**. -/
theorem spectrum_nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).spectrum = Set.range Complex.ofReal :=
  spectrum_eq_real_of_nonDiscreteSpectrum (isSelfAdjoint_nonlocalMomentum_of_single v₁ v₂ α)
    (nonDiscreteSpectrum_nonlocalMomentum v₁ v₂ α)

/-- `nonlocalMomentum v₁ v₂ α` has empty discrete spectrum. -/
theorem discreteSpectrum_nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).discreteSpectrum = ∅ :=
  discreteSpectrum_eq_empty_of_eq
    ((nonDiscreteSpectrum_nonlocalMomentum v₁ v₂ α).trans
      (spectrum_nonlocalMomentum v₁ v₂ α).symm)

end EssentialAndFullSpectrum

/-! ### Theorem 4.1: eigenvalue and simple-multiplicity criterion for `singleMomentum` -/

section Theorem41

private def ePos (lam t : ℝ) : ℂ := Complex.exp (I * (lam : ℂ) * (t : ℂ))
private def eNeg (lam t : ℝ) : ℂ := Complex.exp (-I * (lam : ℂ) * (t : ℂ))

private lemma ePos_mul_eNeg (lam t : ℝ) : ePos lam t * eNeg lam t = 1 := by
  rw [ePos, eNeg, ← Complex.exp_add,
    show I * (lam : ℂ) * (t : ℂ) + -I * (lam : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
private lemma norm_ePos (lam t : ℝ) : ‖ePos lam t‖ = 1 := by
  rw [ePos, Complex.norm_exp, show (I * (lam : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma norm_eNeg (lam t : ℝ) : ‖eNeg lam t‖ = 1 := by
  rw [eNeg, Complex.norm_exp, show (-I * (lam : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma star_eNeg (lam t : ℝ) : star (eNeg lam t) = ePos lam t := by
  rw [eNeg, ePos, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma star_ePos (lam t : ℝ) : star (ePos lam t) = eNeg lam t := by
  rw [eNeg, ePos, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eNeg_mul_ePos (lam x y : ℝ) :
    eNeg lam x * ePos lam y = Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) := by
  rw [eNeg, ePos, ← Complex.exp_add]; congr 1; ring

private lemma star_deriv_eNeg (lam t : ℝ) :
    star (deriv (eNeg lam) t) = (I * (lam : ℂ)) * ePos lam t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ -I * (lam : ℂ) * (s : ℂ)) (-I * (lam : ℂ)) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul (-I * (lam : ℂ))).congr_deriv (by simp)
  have hd : HasDerivAt (eNeg lam) (eNeg lam t * (-I * (lam : ℂ))) t := h0.cexp
  rw [hd.deriv, star_mul, star_eNeg, Complex.star_def, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, mul_comm]

private lemma star_deriv_ePos (lam t : ℝ) :
    star (deriv (ePos lam) t) = (-I * (lam : ℂ)) * eNeg lam t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ I * (lam : ℂ) * (s : ℂ)) (I * (lam : ℂ)) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul (I * (lam : ℂ))).congr_deriv (by simp)
  have hd : HasDerivAt (ePos lam) (ePos lam t * (I * (lam : ℂ))) t := h0.cexp
  rw [hd.deriv, star_mul, star_ePos, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal, mul_comm]

private lemma contDiff_ePos (lam : ℝ) : ContDiff ℝ 1 (ePos lam) := by
  change ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp ((I * (lam : ℂ)) * Complex.ofRealCLM t))
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
private lemma contDiff_eNeg (lam : ℝ) : ContDiff ℝ 1 (eNeg lam) := by
  change ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp ((-I * (lam : ℂ)) * Complex.ofRealCLM t))
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Truncated right improper integral `-i ∫_x^R e^{-i λ (x - y)} v(y) dy` in `(4.1)`. -/
def singleEigenRightTrunc (v : L2Real) (lam x R : ℝ) : ℂ :=
  -I * ∫ y in x..R, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y

/-- Definitional unfolding of `singleEigenRightTrunc`. -/
theorem singleEigenRightTrunc_def (v : L2Real) (lam x R : ℝ) :
    singleEigenRightTrunc v lam x R =
      -I * ∫ y in x..R, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y := by rfl

/-- Truncated left improper integral `i ∫_R^x e^{-i λ (x - y)} v(y) dy` in `(4.1)`. -/
def singleEigenLeftTrunc (v : L2Real) (lam x R : ℝ) : ℂ :=
  I * ∫ y in R..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y

/-- Definitional unfolding of `singleEigenLeftTrunc`. -/
theorem singleEigenLeftTrunc_def (v : L2Real) (lam x R : ℝ) :
    singleEigenLeftTrunc v lam x R =
      I * ∫ y in R..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y := by rfl

private lemma memLp_ePos_mul (v : L2Real) (lam : ℝ) :
    MemLp (fun y : ℝ ↦ ePos lam y * (v : ℝ → ℂ) y) 2 volume :=
  (Lp.memLp v).mono ((contDiff_ePos lam).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun y ↦ by rw [norm_mul, norm_ePos, one_mul])

private lemma integral_exp_sub_mul (v : L2Real) (lam x a b : ℝ) :
    (∫ y in a..b, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y) =
      eNeg lam x * ∫ y in a..b, ePos lam y * (v : ℝ → ℂ) y := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [← eNeg_mul_ePos, mul_assoc]

private lemma singleEigenRightTrunc_decomp (v : L2Real) (lam x R : ℝ) :
    singleEigenRightTrunc v lam x R =
      eNeg lam x * (singleEigenRightTrunc v lam 0 R +
        I * ∫ y in (0 : ℝ)..x, ePos lam y * (v : ℝ → ℂ) y) := by
  have hint := intervalIntegrable_of_memLp_two (memLp_ePos_mul v lam)
  rw [singleEigenRightTrunc_def, singleEigenRightTrunc_def, integral_exp_sub_mul,
    integral_exp_sub_mul, show eNeg lam 0 = 1 by simp [eNeg], one_mul,
    ← intervalIntegral.integral_interval_sub_left (hint 0 R) (hint 0 x)]; ring

private lemma singleEigenLeftTrunc_decomp (v : L2Real) (lam x R : ℝ) :
    singleEigenLeftTrunc v lam x R =
      eNeg lam x * (singleEigenLeftTrunc v lam 0 R +
        I * ∫ y in (0 : ℝ)..x, ePos lam y * (v : ℝ → ℂ) y) := by
  have hint := intervalIntegrable_of_memLp_two (memLp_ePos_mul v lam)
  rw [singleEigenLeftTrunc_def, singleEigenLeftTrunc_def, integral_exp_sub_mul,
    integral_exp_sub_mul, show eNeg lam 0 = 1 by simp [eNeg], one_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint R 0) (hint 0 x)]; ring

/-- Convergence predicate for the improper integrals `(4.1)` of `paper_DN_en_05.tex` at real `λ`:
`ψfn(x) = lim_{R → +∞} (-i ∫_x^R e^{-iλ(x-y)} v(y) dy)` for `x > 0` and
`ψfn(x) = lim_{R → -∞} (i ∫_R^x e^{-iλ(x-y)} v(y) dy)` for `x < 0`. -/
def HasSingleEigenImproperLimit (v : L2Real) (lam : ℝ) (ψfn : ℝ → ℂ) : Prop :=
  (∀ x > 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (ψfn x))) ∧
    (∀ x < 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (ψfn x)))

/-- Definitional unfolding of `HasSingleEigenImproperLimit`. -/
theorem hasSingleEigenImproperLimit_def (v : L2Real) (lam : ℝ) (ψfn : ℝ → ℂ) :
    HasSingleEigenImproperLimit v lam ψfn =
      ((∀ x > 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (ψfn x))) ∧
        (∀ x < 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (ψfn x)))) := by rfl

@[simp, grind =] theorem hasSingleEigenImproperLimit_iff {v : L2Real} {lam : ℝ} {ψfn : ℝ → ℂ} :
    HasSingleEigenImproperLimit v lam ψfn ↔
      (∀ x > 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (ψfn x))) ∧
        (∀ x < 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (ψfn x))) := Iff.rfl

private def eigenBranch (v : L2Real) (lam : ℝ) (L : ℂ) (x : ℝ) : ℂ :=
  eNeg lam x * (L + I * ∫ y in (0 : ℝ)..x, ePos lam y * (v : ℝ → ℂ) y)

private lemma continuous_eigenBranch (v : L2Real) (lam : ℝ) (L : ℂ) :
    Continuous (eigenBranch v lam L) :=
  (contDiff_eNeg lam).continuous.mul (continuous_const.add
    (continuous_const.mul (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_memLp_two (memLp_ePos_mul v lam)) 0)))

private lemma eigenBranch_sub_eq_integral (v : L2Real) (lam : ℝ) (L : ℂ) {a b : ℝ}
    (hab : a ≤ b) :
    eigenBranch v lam L b - eigenBranch v lam L a =
      ∫ t in a..b, ((-I * (lam : ℂ)) * eigenBranch v lam L t + I * (v : ℝ → ℂ) t) := by
  let U : ℝ → ℂ := fun t ↦ L + I * ∫ y in (0 : ℝ)..t, ePos lam y * (v : ℝ → ℂ) y
  let w : ℝ → ℂ := fun y ↦ I * (ePos lam y * (v : ℝ → ℂ) y)
  have hw_mem : MemLp w 2 volume := (memLp_ePos_mul v lam).const_mul I
  have hint := intervalIntegrable_of_memLp_two (memLp_ePos_mul v lam)
  have hU_ftc (t : ℝ) : ∫ y in a..t, w y = U t - U a := by
    dsimp only [U, w]
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 a)]; ring
  have hU_cont : Continuous U :=
    continuous_const.add (continuous_const.mul (intervalIntegral.continuous_primitive hint 0))
  have hU_h1 : TauCeti.IsInH1Interval a b U :=
    TauCeti.isInH1Interval_of_integral_eq_sub hU_cont.continuousOn
      (hw_mem.mono_measure Measure.restrict_le_self) fun t _ ↦ hU_ftc t
  have hW_h1 : TauCeti.IsInH1Interval a b (ePos lam) :=
    TauCeti.isInH1Interval_of_contDiff (contDiff_ePos lam)
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hU_h1 hW_h1
  have hU_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ U w 1 := by
    have hw0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (U a)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (TauCeti.IsInL2Interval.integrableOn
          (TauCeti.isInL2Interval_iff.2 (hw_mem.mono_measure Measure.restrict_le_self))))
    refine (hw0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add w))
    change ∀ᵐ t ∂volume.restrict (Ioo a b), U a + (∫ s in a..t, w s) = U t
    exact Eventually.of_forall fun t ↦ by rw [hU_ftc t, add_sub_cancel]
  have hd_ae : deriv U =ᵐ[volume.restrict (Ioo a b)] w := (hU_h1.ae_eq_deriv hU_weak).symm
  have hd1 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_iff.2 hU_h1.memLp_deriv) hW_h1.isInL2Interval
  have hd2 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    hU_h1.isInL2Interval (TauCeti.isInL2Interval_iff.2 hW_h1.memLp_deriv)
  have hsum : (fun t ↦ deriv U t * star (ePos lam t) + U t * star (deriv (ePos lam) t)) =ᵐ[
      volume.restrict (Ioc a b)]
      fun t ↦ (-I * (lam : ℂ)) * eigenBranch v lam L t + I * (v : ℝ → ℂ) t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hd_ae] with t ht
    dsimp only [eigenBranch, U, w] at ht ⊢
    rw [ht, star_ePos, star_deriv_ePos]
    linear_combination I * (v : ℝ → ℂ) t * ePos_mul_eNeg lam t
  rw [← intervalIntegral.integral_add hd1 hd2, intervalIntegral.integral_of_le hab,
    integral_congr_ae hsum, ← intervalIntegral.integral_of_le hab,
    star_ePos, star_ePos, mul_comm (U b), mul_comm (U a)] at hibp
  exact hibp.symm

private lemma eigenBranch_eq_zero_add (v : L2Real) (lam : ℝ) (L : ℂ) (x : ℝ) :
    eigenBranch v lam L x =
      L + ∫ t in (0 : ℝ)..x, ((-I * (lam : ℂ)) * eigenBranch v lam L t + I * (v : ℝ → ℂ) t) := by
  have h0 : eigenBranch v lam L 0 = L := by simp [eigenBranch, eNeg]
  rcases le_total 0 x with hx | hx
  · have hs := eigenBranch_sub_eq_integral v lam L hx
    rw [h0] at hs; linear_combination hs
  · have hs := eigenBranch_sub_eq_integral v lam L hx
    rw [h0, intervalIntegral.integral_symm] at hs; linear_combination -hs

private lemma exists_limits_at_zero_of_improper {v : L2Real} {lam : ℝ} {ψfn : ℝ → ℂ}
    (hlim : HasSingleEigenImproperLimit v lam ψfn) :
    (∃ Lp : ℂ, Tendsto (singleEigenRightTrunc v lam 0) atTop (𝓝 Lp) ∧
        ∀ x > 0, ψfn x = eigenBranch v lam Lp x) ∧
      (∃ Lm : ℂ, Tendsto (singleEigenLeftTrunc v lam 0) atBot (𝓝 Lm) ∧
        ∀ x < 0, ψfn x = eigenBranch v lam Lm x) := by
  obtain ⟨hR, hL⟩ := hasSingleEigenImproperLimit_iff.1 hlim
  let cR : ℂ := I * ∫ y in (0 : ℝ)..1, ePos lam y * (v : ℝ → ℂ) y
  have h0R : Tendsto (singleEigenRightTrunc v lam 0) atTop (𝓝 (ePos lam 1 * ψfn 1 - cR)) :=
    (((hR 1 zero_lt_one).const_mul (ePos lam 1)).sub_const cR).congr'
      (Eventually.of_forall fun R ↦ by
        rw [singleEigenRightTrunc_decomp v lam 1 R, ← mul_assoc, ePos_mul_eNeg, one_mul]; ring)
  let cL : ℂ := I * ∫ y in (0 : ℝ)..(-1), ePos lam y * (v : ℝ → ℂ) y
  have h0L : Tendsto (singleEigenLeftTrunc v lam 0) atBot (𝓝 (ePos lam (-1) * ψfn (-1) - cL)) :=
    (((hL (-1) (by norm_num)).const_mul (ePos lam (-1))).sub_const cL).congr'
      (Eventually.of_forall fun R ↦ by
        rw [singleEigenLeftTrunc_decomp v lam (-1) R, ← mul_assoc, ePos_mul_eNeg, one_mul]; ring)
  exact ⟨⟨_, h0R, fun x hx ↦ tendsto_nhds_unique (hR x hx)
      (((h0R.add_const _).const_mul (eNeg lam x)).congr'
        (Eventually.of_forall fun R ↦ (singleEigenRightTrunc_decomp v lam x R).symm))⟩,
    ⟨_, h0L, fun x hx ↦ tendsto_nhds_unique (hL x hx)
      (((h0L.add_const _).const_mul (eNeg lam x)).congr'
        (Eventually.of_forall fun R ↦ (singleEigenLeftTrunc_decomp v lam x R).symm))⟩⟩

private lemma hasWeakLineDerivOn_of_improper {v : L2Real} {lam : ℝ} {ψfn : ℝ → ℂ}
    (hlim : HasSingleEigenImproperLimit v lam ψfn) (hf : MemLp ψfn 2 volume) :
    TauCeti.HasWeakLineDerivOn volume splitOpens (⇑(hf.toLp ψfn))
      (⇑((-I * (lam : ℂ)) • hf.toLp ψfn + I • v)) 1 := by
  obtain ⟨⟨Lp0, _, hψR⟩, ⟨Lm0, _, hψL⟩⟩ := exists_limits_at_zero_of_improper hlim
  let ψ : L2Real := hf.toLp ψfn
  let g : L2Real := (-I * (lam : ℂ)) • ψ + I • v
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun t ↦ (-I * (lam : ℂ)) * ψfn t + I * (v : ℝ → ℂ) t := by
    filter_upwards [Lp.coeFn_add ((-I * (lam : ℂ)) • ψ) (I • v),
      Lp.coeFn_smul (-I * (lam : ℂ)) ψ, Lp.coeFn_smul I v, hf.coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
  have hU : splitOpens = (⨆ n : ℕ, (⟨Ioo (-((n : ℝ) + 1)) 0, isOpen_Ioo⟩ : Opens ℝ)) ⊔
      (⨆ n : ℕ, (⟨Ioo 0 ((n : ℝ) + 1), isOpen_Ioo⟩ : Opens ℝ)) := SetLike.coe_injective <| by
    ext x; simp only [coe_splitOpens, mem_compl_singleton_iff, Opens.coe_sup, Opens.coe_iSup,
      mem_union, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (⟨_, _, hn⟩ | ⟨_, hp, _⟩) <;> linarith⟩
    rcases hx.lt_or_gt with hneg | hpos
    · obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact Or.inl ⟨n, by linarith, hneg⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt x; exact Or.inr ⟨n, hpos, hn.trans (lt_add_one _)⟩
  have hsup (U₁ U₂ : Opens ℝ) : TauCeti.HasWeakLineDerivOn volume (U₁ ⊔ U₂) (⇑ψ) (⇑g) 1 ↔
      TauCeti.HasWeakLineDerivOn volume U₁ (⇑ψ) (⇑g) 1 ∧
        TauCeti.HasWeakLineDerivOn volume U₂ (⇑ψ) (⇑g) 1 := by
    rw [show U₁ ⊔ U₂ = ⨆ b : Bool, cond b U₂ U₁ from SetLike.coe_injective (by
      ext x; simp only [Opens.coe_sup, Opens.coe_iSup, mem_union, mem_iUnion, Bool.exists_bool,
        Bool.cond_false, Bool.cond_true]), TauCeti.hasWeakLineDerivOn_iSup_iff, Bool.forall_bool]
    simp only [Bool.cond_false, Bool.cond_true]
  rw [hU, hsup, TauCeti.hasWeakLineDerivOn_iSup_iff, TauCeti.hasWeakLineDerivOn_iSup_iff]
  have hint_g := intervalIntegrable_of_memLp_two (Lp.memLp g)
  constructor <;> intro n
  · let a : ℝ := -((n : ℝ) + 1)
    have ha : a < 0 := by dsimp [a]; linarith [n.cast_nonneg (α := ℝ)]
    refine (((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a 0, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (Lm0 - ∫ s in a..0, (g : ℝ → ℂ) s)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).1 (hint_g a 0)))).congr_ae
      ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
    filter_upwards [ae_restrict_of_ae hf.coeFn_toLp.symm, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    dsimp only [Pi.add_apply]
    have hcongr : ∫ s in (0 : ℝ)..x, (g : ℝ → ℂ) s =
        ∫ s in (0 : ℝ)..x, ((-I * (lam : ℂ)) * eigenBranch v lam Lm0 s + I * (v : ℝ → ℂ) s) := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm x 0]; congr 1
      rw [intervalIntegral.integral_of_le hmem.2.le, intervalIntegral.integral_of_le hmem.2.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      rw [hs, hψL s hsI.2]
    rw [← hx, hψL x hmem.2, eigenBranch_eq_zero_add v lam Lm0 x, ← hcongr,
      ← intervalIntegral.integral_interval_sub_left (hint_g a x) (hint_g a 0)]; ring
  · let b : ℝ := (n : ℝ) + 1
    have hb : 0 < b := by positivity
    refine (((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 b, isOpen_Ioo⟩)
      (v := (1 : ℝ)) Lp0).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).1 (hint_g 0 b)))).congr_ae
      ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
    filter_upwards [ae_restrict_of_ae hf.coeFn_toLp.symm, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    dsimp only [Pi.add_apply]
    have hcongr : ∫ s in (0 : ℝ)..x, (g : ℝ → ℂ) s =
        ∫ s in (0 : ℝ)..x, ((-I * (lam : ℂ)) * eigenBranch v lam Lp0 s + I * (v : ℝ → ℂ) s) := by
      rw [intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      rw [hs, hψR s hsI.1]
    rw [← hx, hψR x hmem.1, eigenBranch_eq_zero_add v lam Lp0 x, ← hcongr]

/-- Any `ψfn ∈ L²(ℝ)` given on `(0, ∞)` and `(-∞, 0)` by the convergent improper integrals `(4.1)`
automatically belongs to `H¹(ℝ \ {0})`. -/
theorem mem_h1Split_of_hasSingleEigenImproperLimit {v : L2Real} {lam : ℝ} {ψfn : ℝ → ℂ}
    (hlim : HasSingleEigenImproperLimit v lam ψfn) (hf : MemLp ψfn 2 volume) :
    hf.toLp ψfn ∈ h1SplitSubmodule :=
  mem_h1SplitSubmodule_iff.2 (isInH1Split_iff.2
    ⟨(-I * (lam : ℂ)) • hf.toLp ψfn + I • v, hasWeakLineDerivOn_of_improper hlim hf⟩)

private lemma splitReps_of_improper {v : L2Real} {lam : ℝ} {ψfn : ℝ → ℂ}
    (hlim : HasSingleEigenImproperLimit v lam ψfn) (hf : MemLp ψfn 2 volume) :
    let ψH : h1SplitSubmodule := ⟨hf.toLp ψfn, mem_h1Split_of_hasSingleEigenImproperLimit hlim hf⟩
    (∀ x ≥ 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep ψH x))) ∧
      (∀ x ≤ 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep ψH x))) := by
  intro ψH
  obtain ⟨⟨Lp0, h0R, hψR⟩, ⟨Lm0, h0L, hψL⟩⟩ := exists_limits_at_zero_of_improper hlim
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [splitRightRep_eq_of_continuousOn_ae_eq ψH (continuous_eigenBranch v lam Lp0).continuousOn
      (by filter_upwards [ae_restrict_of_ae hf.coeFn_toLp, ae_restrict_mem measurableSet_Ioi]
            with t ht hgt; rw [ht, hψR t hgt]) hx]
    exact ((h0R.add_const _).const_mul (eNeg lam x)).congr' (Eventually.of_forall fun R ↦
      (singleEigenRightTrunc_decomp v lam x R).symm)
  · rw [splitLeftRep_eq_of_continuousOn_ae_eq ψH (continuous_eigenBranch v lam Lm0).continuousOn
      (by filter_upwards [ae_restrict_of_ae hf.coeFn_toLp, ae_restrict_mem measurableSet_Iio]
            with t ht hlt; rw [ht, hψL t hlt]) hx]
    exact ((h0L.add_const _).const_mul (eNeg lam x)).congr' (Eventually.of_forall fun R ↦
      (singleEigenLeftTrunc_decomp v lam x R).symm)

private def piecewiseSplitRep (ψH : h1SplitSubmodule) (x : ℝ) : ℂ :=
  if 0 < x then splitRightRep ψH x else if x < 0 then splitLeftRep ψH x else 0

private lemma ae_eq_piecewiseSplitRep (ψH : h1SplitSubmodule) :
    ((ψH : L2Real) : ℝ → ℂ) =ᵐ[volume] piecewiseSplitRep ψH :=
  ae_of_ae_restrict_Iio_Ioi
    (by filter_upwards [splitLeftRep_ae_eq ψH, ae_restrict_mem measurableSet_Iio] with x hx
          (hlt : x < 0)
        dsimp only [piecewiseSplitRep]; rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left hlt, hx])
    (by filter_upwards [splitRightRep_ae_eq ψH, ae_restrict_mem measurableSet_Ioi] with x hx
          (hgt : 0 < x)
        dsimp only [piecewiseSplitRep]; rw [ite_eq_left hgt, hx])

private lemma hasImproper_piecewiseSplitRep {v : L2Real} {lam : ℝ} (ψH : h1SplitSubmodule)
    (hR : ∀ x ≥ 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep ψH x)))
    (hL : ∀ x ≤ 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep ψH x))) :
    HasSingleEigenImproperLimit v lam (piecewiseSplitRep ψH) :=
  ⟨fun x hx ↦ by dsimp only [piecewiseSplitRep]; rw [ite_eq_left hx]; exact hR x hx.le,
   fun x hx ↦ by
     dsimp only [piecewiseSplitRep]
     rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx]; exact hL x hx.le⟩

/-- Normalized eigenfunction candidate predicate (`(4.1)`–`(4.2)` of Theorem `4.1`). -/
def IsSingleNormalizedEigenfun (v : L2Real) (α lam : ℝ) (ψ : L2Real) : Prop :=
  ∃ hψ : ψ ∈ h1SplitSubmodule,
    (∀ x ≥ 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep ⟨ψ, hψ⟩ x))) ∧
      (∀ x ≤ 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep ⟨ψ, hψ⟩ x))) ∧
      splitTraceMinus ⟨ψ, hψ⟩ + Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = 2 ∧
      splitTraceMinus ⟨ψ, hψ⟩ - Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = -I * ⟪v, ψ⟫_ℂ

/-- Definitional unfolding of `IsSingleNormalizedEigenfun`. -/
theorem isSingleNormalizedEigenfun_def (v : L2Real) (α lam : ℝ) (ψ : L2Real) :
    IsSingleNormalizedEigenfun v α lam ψ =
      (∃ hψ : ψ ∈ h1SplitSubmodule,
        (∀ x ≥ 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep ⟨ψ, hψ⟩ x))) ∧
          (∀ x ≤ 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep ⟨ψ, hψ⟩ x))) ∧
          splitTraceMinus ⟨ψ, hψ⟩ + Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = 2 ∧
          splitTraceMinus ⟨ψ, hψ⟩ - Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ =
            -I * ⟪v, ψ⟫_ℂ) := by rfl

@[simp, grind =] theorem isSingleNormalizedEigenfun_iff {v : L2Real} {α lam : ℝ} {ψ : L2Real} :
    IsSingleNormalizedEigenfun v α lam ψ ↔
      ∃ hψ : ψ ∈ h1SplitSubmodule,
        (∀ x ≥ 0, Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep ⟨ψ, hψ⟩ x))) ∧
          (∀ x ≤ 0, Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep ⟨ψ, hψ⟩ x))) ∧
          splitTraceMinus ⟨ψ, hψ⟩ + Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = 2 ∧
          splitTraceMinus ⟨ψ, hψ⟩ - Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ =
            -I * ⟪v, ψ⟫_ℂ := Iff.rfl

/-- **Theorem `4.1` sufficiency (`(4.3)`)**: if `ψ` satisfies `IsSingleNormalizedEigenfun v α lam`,
then `ψ ≠ 0`, `ψ ∈ (singleMomentum v α).domain`, and `singleMomentum v α ψ = λ • ψ`. -/
theorem singleEigen_mem_domain_and_apply {v : L2Real} {α lam : ℝ} {ψ : L2Real}
    (h : IsSingleNormalizedEigenfun v α lam ψ) :
    ψ ≠ 0 ∧ ∃ hdom : ψ ∈ (singleMomentum v α).domain,
      singleMomentum v α ⟨ψ, hdom⟩ = (lam : ℂ) • ψ := by
  obtain ⟨hψ, hR, hL, hsum, hdiff⟩ := h
  let ψH : h1SplitSubmodule := ⟨ψ, hψ⟩
  have hne : ψ ≠ 0 := fun h0 ↦ by
    have hH0 : ψH = 0 := Subtype.ext h0
    change splitTraceMinus ψH + Complex.exp (-I * α) * splitTracePlus ψH = 2 at hsum
    rw [hH0, map_zero, map_zero, mul_zero, add_zero] at hsum; norm_num at hsum
  have hbc : I * splitTraceMinus ψH - I * Complex.exp (-I * α) * splitTracePlus ψH = ⟪v, ψ⟫_ℂ := by
    calc I * splitTraceMinus ψH - I * Complex.exp (-I * α) * splitTracePlus ψH
        = I * (-I * ⟪v, ψ⟫_ℂ) := by rw [← hdiff]; ring
      _ = ⟪v, ψ⟫_ℂ := by linear_combination -⟪v, ψ⟫_ℂ * Complex.I_mul_I
  have hdom : ψ ∈ (singleMomentum v α).domain := (mem_singleMomentum_domain_iff v α ψ).2 ⟨hψ, hbc⟩
  refine ⟨hne, hdom, ?_⟩
  have hae := ae_eq_piecewiseSplitRep ψH
  have hf : MemLp (piecewiseSplitRep ψH) 2 volume := (Lp.memLp ψ).ae_eq hae
  have hw := hasWeakLineDerivOn_of_improper (hasImproper_piecewiseSplitRep ψH hR hL) hf
  rw [show hf.toLp (piecewiseSplitRep ψH) = ψ from Lp.ext (hf.coeFn_toLp.trans hae.symm)] at hw
  have hd : splitWeakDeriv ψH = (-I * (lam : ℂ)) • ψ + I • v :=
    splitWeakDeriv_eq_of_hasWeakLineDerivOn hw
  have havg : (1 / 2 : ℂ) * splitTraceMinus ψH +
      (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ψH = 1 := by linear_combination hsum / 2
  rw [singleMomentum_apply v α ⟨ψ, hdom⟩ hψ, hd, havg, one_smul, smul_add, smul_smul, smul_smul,
    show I * (-I * (lam : ℂ)) = -(I * I) * (lam : ℂ) by ring, Complex.I_mul_I]; module

private lemma ibp_eNeg_step {v : L2Real} {lam : ℝ} {u : h1SplitSubmodule} {c : ℂ} {a b : ℝ}
    (hab : a ≤ b) {rep : ℝ → ℂ} (hrep_h1 : TauCeti.IsInH1Interval a b rep)
    (hd_rep : deriv rep =ᵐ[volume.restrict (Ioo a b)] (⇑(splitWeakDeriv u) : ℝ → ℂ))
    (hae_rep : rep =ᵐ[volume.restrict (Ioo a b)] (⇑(u : L2Real) : ℝ → ℂ))
    (hd_ae : (⇑(splitWeakDeriv u) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (-I * (lam : ℂ)) * (u : ℝ → ℂ) t + (I * c) * (v : ℝ → ℂ) t) :
    rep b * ePos lam b - rep a * ePos lam a =
      (I * c) * ∫ t in a..b, ePos lam t * (v : ℝ → ℂ) t := by
  have hW : TauCeti.IsInH1Interval a b (eNeg lam) :=
    TauCeti.isInH1Interval_of_contDiff (contDiff_eNeg lam)
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hrep_h1 hW
  have hd1 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    (TauCeti.isInL2Interval_iff.2 hrep_h1.memLp_deriv) hW.isInL2Interval
  have hd2 := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
    hrep_h1.isInL2Interval (TauCeti.isInL2Interval_iff.2 hW.memLp_deriv)
  have hae : (fun t ↦ deriv rep t * star (eNeg lam t) + rep t * star (deriv (eNeg lam) t)) =ᵐ[
      volume.restrict (Ioc a b)] fun t ↦ (I * c) * (ePos lam t * (v : ℝ → ℂ) t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hd_rep, hae_rep, ae_restrict_of_ae hd_ae] with t h1 h2 h3
    rw [h1, h3, ← h2, star_eNeg, star_deriv_eNeg]; ring
  rw [← intervalIntegral.integral_add hd1 hd2, intervalIntegral.integral_of_le hab,
    integral_congr_ae hae, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, star_eNeg, star_eNeg] at hibp
  exact hibp.symm

private lemma ode_trunc_tendsto {v : L2Real} {lam : ℝ} (u : h1SplitSubmodule) {c : ℂ}
    (hode : I • splitWeakDeriv u + c • v = (lam : ℂ) • (u : L2Real)) :
    (∀ x ≥ 0, Tendsto (fun R : ℝ ↦ c * singleEigenRightTrunc v lam x R) atTop
        (𝓝 (splitRightRep u x))) ∧
      (∀ x ≤ 0, Tendsto (fun R : ℝ ↦ c * singleEigenLeftTrunc v lam x R) atBot
        (𝓝 (splitLeftRep u x))) := by
  have hderiv : splitWeakDeriv u = (-I * (lam : ℂ)) • (u : L2Real) + (I * c) • v := by
    have h1 := congrArg ((-I : ℂ) • ·) hode
    rw [smul_add, smul_smul, smul_smul, smul_smul,
      show (-I : ℂ) * I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul] at h1
    linear_combination (norm := module) h1
  have hd_ae : (⇑(splitWeakDeriv u) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (-I * (lam : ℂ)) * (u : ℝ → ℂ) t + (I * c) * (v : ℝ → ℂ) t := by
    rw [hderiv]
    filter_upwards [Lp.coeFn_add ((-I * (lam : ℂ)) • (u : L2Real)) ((I * c) • v),
      Lp.coeFn_smul (-I * (lam : ℂ)) (u : L2Real), Lp.coeFn_smul (I * c) v] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hvan : Tendsto (fun R : ℝ ↦ splitRightRep u R * ePos lam R * eNeg lam x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, show (fun R : ℝ ↦
          ‖splitRightRep u R * ePos lam R * eNeg lam x‖) = fun R ↦ ‖splitRightRep u R‖ from
        funext fun R ↦ by rw [norm_mul, norm_mul, norm_ePos, norm_eNeg, mul_one, mul_one] ]
      exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_splitRightRep_atTop u)
    refine (by simpa using tendsto_const_nhds.sub hvan :
      Tendsto (fun R : ℝ ↦ splitRightRep u x - splitRightRep u R * ePos lam R * eNeg lam x)
        atTop (𝓝 (splitRightRep u x))).congr' ?_
    filter_upwards [eventually_ge_atTop x] with R hR
    have hmul := congrArg (· * eNeg lam x) (ibp_eNeg_step hR (isInH1Interval_splitRightRep u)
      (deriv_splitRightRep_ae_eq u hx)
      (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ hx.trans_lt ht.1) (splitRightRep_ae_eq u))
      hd_ae)
    rw [sub_mul, mul_assoc (splitRightRep u x), ePos_mul_eNeg, mul_one] at hmul
    rw [singleEigenRightTrunc_def, integral_exp_sub_mul]; linear_combination -hmul
  · have hvan : Tendsto (fun R : ℝ ↦ splitLeftRep u R * ePos lam R * eNeg lam x) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, show (fun R : ℝ ↦
          ‖splitLeftRep u R * ePos lam R * eNeg lam x‖) = fun R ↦ ‖splitLeftRep u R‖ from
        funext fun R ↦ by rw [norm_mul, norm_mul, norm_ePos, norm_eNeg, mul_one, mul_one] ]
      exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_splitLeftRep_atBot u)
    refine (by simpa using tendsto_const_nhds.sub hvan :
      Tendsto (fun R : ℝ ↦ splitLeftRep u x - splitLeftRep u R * ePos lam R * eNeg lam x)
        atBot (𝓝 (splitLeftRep u x))).congr' ?_
    filter_upwards [eventually_le_atBot x] with R hR
    have hmul := congrArg (· * eNeg lam x) (ibp_eNeg_step hR (isInH1Interval_splitLeftRep u)
      (deriv_splitLeftRep_ae_eq u hx)
      (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2.trans_le hx) (splitLeftRep_ae_eq u))
      hd_ae)
    rw [sub_mul, mul_assoc (splitLeftRep u x), ePos_mul_eNeg, mul_one] at hmul
    rw [singleEigenLeftTrunc_def, integral_exp_sub_mul]; linear_combination hmul

private lemma eq_zero_of_ode_avg_zero {v : L2Real} {lam : ℝ} (u : h1SplitSubmodule)
    (hode : I • splitWeakDeriv u + (0 : ℂ) • v = (lam : ℂ) • (u : L2Real)) :
    (u : L2Real) = 0 := by
  obtain ⟨hR, hL⟩ := ode_trunc_tendsto u hode
  have hR0 (x : ℝ) (hx : x ≥ 0) : splitRightRep u x = 0 :=
    tendsto_nhds_unique (by simpa only [zero_mul] using hR x hx) tendsto_const_nhds
  have hL0 (x : ℝ) (hx : x ≤ 0) : splitLeftRep u x = 0 :=
    tendsto_nhds_unique (by simpa only [zero_mul] using hL x hx) tendsto_const_nhds
  refine Lp.ext (ae_of_ae_restrict_Iio_Ioi ?_ ?_)
  · filter_upwards [(splitLeftRep_ae_eq u).symm, ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume),
      ae_restrict_mem measurableSet_Iio] with x hx hz (hlt : x < 0)
    rw [hx, hz, Pi.zero_apply, hL0 x hlt.le]
  · filter_upwards [(splitRightRep_ae_eq u).symm, ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume),
      ae_restrict_mem measurableSet_Ioi] with x hx hz (hgt : 0 < x)
    rw [hx, hz, Pi.zero_apply, hR0 x hgt.le]

/-- **Theorem `4.1` (`(4.1)`–`(4.2)`, normalized `H¹` form)**: `λ ∈ ℝ` is an eigenvalue of
`singleMomentum v α` iff there exists `ψ ∈ L²(ℝ; ℂ)` satisfying `IsSingleNormalizedEigenfun`. -/
theorem mem_pointSpectrum_singleMomentum_iff_exists_normalized (v : L2Real) (α lam : ℝ) :
    (lam : ℂ) ∈ (singleMomentum v α).pointSpectrum ↔
      ∃ ψ : L2Real, IsSingleNormalizedEigenfun v α lam ψ := by
  constructor
  · rintro ⟨ψ, hψ_ne, hAψ⟩
    obtain ⟨hψ1, hbc⟩ := (mem_singleMomentum_domain_iff v α (ψ : L2Real)).1 ψ.2
    let ψH : h1SplitSubmodule := ⟨(ψ : L2Real), hψ1⟩
    let c : ℂ := (1 / 2 : ℂ) * splitTraceMinus ψH +
      (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ψH
    have hode : I • splitWeakDeriv ψH + c • v = (lam : ℂ) • (ψ : L2Real) := by
      rw [← singleMomentum_apply v α ψ hψ1]; exact hAψ
    have hc_ne : c ≠ 0 := fun hc0 ↦
      hψ_ne (eq_zero_of_ode_avg_zero (v := v) (lam := lam) ψH (hc0 ▸ hode))
    refine ⟨c⁻¹ • (ψ : L2Real), h1SplitSubmodule.smul_mem c⁻¹ hψ1, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hsc : splitRightRep (c⁻¹ • ψH) x = c⁻¹ * splitRightRep ψH x :=
        splitRightRep_eq_of_continuousOn_ae_eq (c⁻¹ • ψH)
          (continuous_const.mul (continuous_splitRightRep ψH)).continuousOn
          (by filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c⁻¹ (ψH : L2Real)),
                splitRightRep_ae_eq ψH] with t ht h1; exact ht.trans (by simp [h1])) hx
      change Tendsto (singleEigenRightTrunc v lam x) atTop (𝓝 (splitRightRep (c⁻¹ • ψH) x))
      rw [hsc]
      exact (((ode_trunc_tendsto ψH hode).1 x hx).const_mul c⁻¹).congr'
        (Eventually.of_forall fun R ↦ inv_mul_cancel_left₀ hc_ne _)
    · intro x hx
      have hsc : splitLeftRep (c⁻¹ • ψH) x = c⁻¹ * splitLeftRep ψH x :=
        splitLeftRep_eq_of_continuousOn_ae_eq (c⁻¹ • ψH)
          (continuous_const.mul (continuous_splitLeftRep ψH)).continuousOn
          (by filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c⁻¹ (ψH : L2Real)),
                splitLeftRep_ae_eq ψH] with t ht h1; exact ht.trans (by simp [h1])) hx
      change Tendsto (singleEigenLeftTrunc v lam x) atBot (𝓝 (splitLeftRep (c⁻¹ • ψH) x))
      rw [hsc]
      exact (((ode_trunc_tendsto ψH hode).2 x hx).const_mul c⁻¹).congr'
        (Eventually.of_forall fun R ↦ inv_mul_cancel_left₀ hc_ne _)
    · rw [show (⟨c⁻¹ • (ψ : L2Real), h1SplitSubmodule.smul_mem c⁻¹ hψ1⟩ : h1SplitSubmodule) =
          c⁻¹ • ψH from rfl, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2c : splitTraceMinus ψH + Complex.exp (-I * α) * splitTracePlus ψH = c * 2 := by
        dsimp only [c]; ring
      calc c⁻¹ * splitTraceMinus ψH + Complex.exp (-I * α) * (c⁻¹ * splitTracePlus ψH)
          = c⁻¹ * (c * 2) := by rw [← h2c]; ring
        _ = 2 := inv_mul_cancel_left₀ hc_ne 2
    · rw [show (⟨c⁻¹ • (ψ : L2Real), h1SplitSubmodule.smul_mem c⁻¹ hψ1⟩ : h1SplitSubmodule) =
          c⁻¹ • ψH from rfl, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_smul_right]
      calc c⁻¹ * splitTraceMinus ψH - Complex.exp (-I * α) * (c⁻¹ * splitTracePlus ψH)
          = (-I * c⁻¹) * (I * splitTraceMinus ψH -
              I * Complex.exp (-I * α) * splitTracePlus ψH) := by
                linear_combination c⁻¹ *
                  (splitTraceMinus ψH - Complex.exp (-I * α) * splitTracePlus ψH) *
                  Complex.I_mul_I
        _ = -I * (c⁻¹ * ⟪v, (ψ : L2Real)⟫_ℂ) := by rw [hbc]; ring
  · rintro ⟨ψ, hψ⟩
    obtain ⟨hne, hdom, heq⟩ := singleEigen_mem_domain_and_apply hψ
    exact ⟨⟨ψ, hdom⟩, hne, heq⟩

/-- **Theorem `4.1` (`paper_DN_en_05.tex` lines 827–845)**: `λ ∈ ℝ` is an eigenvalue of
`singleMomentum v α` iff the improper integral `(4.1)` converges to an `L²(ℝ)` function whose
one-sided traces at `0` satisfy `(4.2)`. -/
theorem mem_pointSpectrum_singleMomentum_iff (v : L2Real) (α lam : ℝ) :
    (lam : ℂ) ∈ (singleMomentum v α).pointSpectrum ↔
      ∃ (ψfn : ℝ → ℂ) (hlim : HasSingleEigenImproperLimit v lam ψfn) (hf : MemLp ψfn 2 volume),
        let ψH : h1SplitSubmodule :=
          ⟨hf.toLp ψfn, mem_h1Split_of_hasSingleEigenImproperLimit hlim hf⟩
        splitTraceMinus ψH + Complex.exp (-I * α) * splitTracePlus ψH = 2 ∧
          splitTraceMinus ψH - Complex.exp (-I * α) * splitTracePlus ψH =
            -I * ⟪v, (ψH : L2Real)⟫_ℂ := by
  rw [mem_pointSpectrum_singleMomentum_iff_exists_normalized]
  constructor
  · rintro ⟨ψ, hψ, hR, hL, hsum, hdiff⟩
    let ψH : h1SplitSubmodule := ⟨ψ, hψ⟩
    have hae := ae_eq_piecewiseSplitRep ψH
    have hf : MemLp (piecewiseSplitRep ψH) 2 volume := (Lp.memLp ψ).ae_eq hae
    have hlim := hasImproper_piecewiseSplitRep ψH hR hL
    have heq : (⟨hf.toLp (piecewiseSplitRep ψH),
        mem_h1Split_of_hasSingleEigenImproperLimit hlim hf⟩ : h1SplitSubmodule) = ψH :=
      Subtype.ext (Lp.ext (hf.coeFn_toLp.trans hae.symm))
    exact ⟨piecewiseSplitRep ψH, hlim, hf, by rw [heq]; exact ⟨hsum, hdiff⟩⟩
  · rintro ⟨ψfn, hlim, hf, hsum, hdiff⟩
    obtain ⟨hR, hL⟩ := splitReps_of_improper hlim hf
    exact ⟨hf.toLp ψfn, mem_h1Split_of_hasSingleEigenImproperLimit hlim hf, hR, hL, hsum, hdiff⟩

/-- Pointwise Bochner-integral formula `(4.1)` for integrable potentials `v ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
def singleEigenCandidateL1 (v : L2Real) (lam x : ℝ) : ℂ :=
  if 0 < x then -I * ∫ y in Ioi x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y
  else if x < 0 then I * ∫ y in Iio x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y
  else 0

/-- Definitional unfolding of `singleEigenCandidateL1`. -/
theorem singleEigenCandidateL1_def (v : L2Real) (lam x : ℝ) :
    singleEigenCandidateL1 v lam x =
      if 0 < x then -I * ∫ y in Ioi x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y
      else if x < 0 then
        I * ∫ y in Iio x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y
      else 0 := by rfl

private lemma integrable_exp_mul_of_integrable {v : L2Real} (hv : Integrable (v : ℝ → ℂ) volume)
    (lam x : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) * (v : ℝ → ℂ) y) volume :=
  hv.mono (((by fun_prop : Continuous fun y : ℝ ↦
    Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y))).aestronglyMeasurable).mul
    hv.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
      rw [norm_mul, ← eNeg_mul_ePos, norm_mul, norm_eNeg, norm_ePos, mul_one, one_mul])

/-- When `v ∈ L¹(ℝ)`, `singleEigenCandidateL1 v lam` satisfies `HasSingleEigenImproperLimit`. -/
theorem hasSingleEigenImproperLimit_singleEigenCandidateL1 {v : L2Real}
    (hv : Integrable (v : ℝ → ℂ) volume) (lam : ℝ) :
    HasSingleEigenImproperLimit v lam (singleEigenCandidateL1 v lam) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [singleEigenCandidateL1_def, ite_eq_left hx]
    exact (intervalIntegral_tendsto_integral_Ioi x
      (integrable_exp_mul_of_integrable hv lam x).integrableOn tendsto_id).const_mul (-I)
  · rw [singleEigenCandidateL1_def, ite_eq_right (not_lt.2 hx.le), ite_eq_left hx,
      ← integral_Iic_eq_integral_Iio]
    exact (intervalIntegral_tendsto_integral_Iic x
      (integrable_exp_mul_of_integrable hv lam x).integrableOn tendsto_id).const_mul I

private lemma tendsto_trunc_zero_of_integrable {v : L2Real} (hv : Integrable (v : ℝ → ℂ) volume)
    (lam : ℝ) :
    Tendsto (singleEigenRightTrunc v lam 0) atTop
        (𝓝 (-I * ∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y)) ∧
      Tendsto (singleEigenLeftTrunc v lam 0) atBot
        (𝓝 (I * ∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y)) := by
  have hint0 :
      Integrable (fun y : ℝ ↦ Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) volume := by
    simpa [sub_eq_add_neg] using integrable_exp_mul_of_integrable hv lam 0
  refine ⟨((intervalIntegral_tendsto_integral_Ioi 0 hint0.integrableOn tendsto_id).const_mul
    (-I)).congr' (Eventually.of_forall fun R ↦ by rw [singleEigenRightTrunc_def]; simp), ?_⟩
  rw [← integral_Iic_eq_integral_Iio]
  exact ((intervalIntegral_tendsto_integral_Iic 0 hint0.integrableOn tendsto_id).const_mul
    I).congr' (Eventually.of_forall fun R ↦ by rw [singleEigenLeftTrunc_def]; simp)

private lemma isSingleNormalizedEigenfun_toLp_of_integrable {v : L2Real}
    (hv : Integrable (v : ℝ → ℂ) volume) {α lam : ℝ}
    (hf : MemLp (singleEigenCandidateL1 v lam) 2 volume)
    (hsum : (I * ∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) +
      Complex.exp (-I * α) *
        (-I * ∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) = 2)
    (hdiff : (I * ∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) -
      Complex.exp (-I * α) *
        (-I * ∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) =
      -I * ⟪v, hf.toLp (singleEigenCandidateL1 v lam)⟫_ℂ) :
    IsSingleNormalizedEigenfun v α lam (hf.toLp (singleEigenCandidateL1 v lam)) := by
  have hlim₀ := hasSingleEigenImproperLimit_singleEigenCandidateL1 hv lam
  obtain ⟨hRR, hLL⟩ := splitReps_of_improper hlim₀ hf
  obtain ⟨htR, htL⟩ := tendsto_trunc_zero_of_integrable hv lam
  let ψH : h1SplitSubmodule :=
    ⟨hf.toLp (singleEigenCandidateL1 v lam), mem_h1Split_of_hasSingleEigenImproperLimit hlim₀ hf⟩
  have htrP := (splitTracePlus_def ψH).trans (tendsto_nhds_unique (hRR 0 le_rfl) htR)
  have htrM := (splitTraceMinus_def ψH).trans (tendsto_nhds_unique (hLL 0 le_rfl) htL)
  exact ⟨ψH.2, hRR, hLL, by rwa [htrM, htrP], by rwa [htrM, htrP]⟩

/-- **Theorem `4.1` (`L¹(ℝ)` specialization)**: when `v ∈ L¹(ℝ) ∩ L²(ℝ)`, `λ ∈ ℝ` is an
eigenvalue of `singleMomentum v α` iff `singleEigenCandidateL1 v lam ∈ L²(ℝ)` and `(4.2)` holds. -/
theorem mem_pointSpectrum_singleMomentum_iff_of_integrable {v : L2Real}
    (hv : Integrable (v : ℝ → ℂ) volume) (α lam : ℝ) :
    (lam : ℂ) ∈ (singleMomentum v α).pointSpectrum ↔
      ∃ hf : MemLp (singleEigenCandidateL1 v lam) 2 volume,
        (I * ∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) +
            Complex.exp (-I * α) *
              (-I * ∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) = 2 ∧
          (I * ∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) -
            Complex.exp (-I * α) *
              (-I * ∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (v : ℝ → ℂ) y) =
            -I * ⟪v, hf.toLp (singleEigenCandidateL1 v lam)⟫_ℂ := by
  rw [mem_pointSpectrum_singleMomentum_iff_exists_normalized]
  constructor
  · rintro ⟨ψ, hψ, hR, hL, hsum, hdiff⟩
    have hlim₀ := hasSingleEigenImproperLimit_singleEigenCandidateL1 hv lam
    obtain ⟨htR, htL⟩ := tendsto_trunc_zero_of_integrable hv lam
    let ψH : h1SplitSubmodule := ⟨ψ, hψ⟩
    have hae : (ψ : ℝ → ℂ) =ᵐ[volume] singleEigenCandidateL1 v lam := ae_of_ae_restrict_Iio_Ioi
      (by filter_upwards [splitLeftRep_ae_eq ψH, ae_restrict_mem measurableSet_Iio] with x hx
            (hlt : x < 0)
          exact hx.symm.trans (tendsto_nhds_unique (hL x hlt.le) (hlim₀.2 x hlt)))
      (by filter_upwards [splitRightRep_ae_eq ψH, ae_restrict_mem measurableSet_Ioi] with x hx
            (hgt : 0 < x)
          exact hx.symm.trans (tendsto_nhds_unique (hR x hgt.le) (hlim₀.1 x hgt)))
    have hf₀ : MemLp (singleEigenCandidateL1 v lam) 2 volume := (Lp.memLp ψ).ae_eq hae
    have hLp : hf₀.toLp (singleEigenCandidateL1 v lam) = ψ :=
      Lp.ext (hf₀.coeFn_toLp.trans hae.symm)
    have htrP := (splitTracePlus_def ψH).trans (tendsto_nhds_unique (hR 0 le_rfl) htR)
    have htrM := (splitTraceMinus_def ψH).trans (tendsto_nhds_unique (hL 0 le_rfl) htL)
    exact ⟨hf₀, by rwa [← htrM, ← htrP], by rwa [← htrM, ← htrP, hLp]⟩
  · rintro ⟨hf₀, hsum, hdiff⟩
    exact ⟨_, isSingleNormalizedEigenfun_toLp_of_integrable hv hf₀ hsum hdiff⟩

private lemma eq_ofReal_re_of_mem_pointSpectrum {v : L2Real} {α : ℝ} {z : ℂ}
    (hz : z ∈ (singleMomentum v α).pointSpectrum) : z = (z.re : ℂ) := by
  have him : z.im = 0 := by
    simpa using (isSelfAdjoint_singleMomentum v α).spectrum_subset_im_eq_zero
      ((singleMomentum v α).pointSpectrum_subset_spectrum hz)
  exact Complex.ext rfl (by simp [him])

/-- Any two eigenfunctions of `singleMomentum v α` for the same eigenvalue are scalar multiples. -/
theorem eq_smul_of_singleMomentum_eigenfun {v : L2Real} {α : ℝ} {z : ℂ}
    {ψ₁ ψ₂ : (singleMomentum v α).domain} (hψ₁ : (ψ₁ : L2Real) ≠ 0)
    (he₁ : singleMomentum v α ψ₁ = z • (ψ₁ : L2Real))
    (he₂ : singleMomentum v α ψ₂ = z • (ψ₂ : L2Real)) :
    ∃ c : ℂ, ψ₂ = c • ψ₁ := by
  let lam : ℝ := z.re
  have hz_eq : z = (lam : ℂ) := eq_ofReal_re_of_mem_pointSpectrum ⟨ψ₁, hψ₁, he₁⟩
  rw [hz_eq] at he₁ he₂
  have h1 := ((mem_singleMomentum_domain_iff v α (ψ₁ : L2Real)).1 ψ₁.2).1
  have h2 := ((mem_singleMomentum_domain_iff v α (ψ₂ : L2Real)).1 ψ₂.2).1
  let u₁ : h1SplitSubmodule := ⟨(ψ₁ : L2Real), h1⟩
  let u₂ : h1SplitSubmodule := ⟨(ψ₂ : L2Real), h2⟩
  let c₁ : ℂ := (1 / 2 : ℂ) * splitTraceMinus u₁ +
    (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus u₁
  let c₂ : ℂ := (1 / 2 : ℂ) * splitTraceMinus u₂ +
    (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus u₂
  have hc₁ : c₁ ≠ 0 := fun hc0 ↦ hψ₁ (eq_zero_of_ode_avg_zero (v := v) (lam := lam) u₁ <| by
    rw [← hc0, ← singleMomentum_apply v α ψ₁ h1]; exact he₁)
  let c : ℂ := c₂ * c₁⁻¹
  refine ⟨c, Subtype.ext <| sub_eq_zero.1 ?_⟩
  let wH : h1SplitSubmodule := u₂ - c • u₁
  refine eq_zero_of_ode_avg_zero (v := v) (lam := lam) wH ?_
  have hw_apply := singleMomentum_apply v α (ψ₂ - c • ψ₁) wH.2
  have hlin : singleMomentum v α (ψ₂ - c • ψ₁) = (lam : ℂ) • (wH : L2Real) := by
    rw [LinearPMap.map_sub, LinearPMap.map_smul, he₂, he₁]
    change (lam : ℂ) • (ψ₂ : L2Real) - c • (lam : ℂ) • (ψ₁ : L2Real) =
      (lam : ℂ) • ((ψ₂ : L2Real) - c • (ψ₁ : L2Real))
    module
  have havg0 : (1 / 2 : ℂ) * splitTraceMinus wH +
      (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus wH = 0 := by
    dsimp only [wH, c]; rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    calc (1 / 2 : ℂ) * (splitTraceMinus u₂ - c₂ * c₁⁻¹ * splitTraceMinus u₁) +
          (1 / 2 : ℂ) * Complex.exp (-I * α) * (splitTracePlus u₂ - c₂ * c₁⁻¹ * splitTracePlus u₁)
        = c₂ - c₂ * (c₁⁻¹ * c₁) := by dsimp only [c₁, c₂]; ring
      _ = 0 := by rw [inv_mul_cancel₀ hc₁, mul_one, sub_self]
  rw [show (⟨((ψ₂ - c • ψ₁ : (singleMomentum v α).domain) : L2Real), wH.2⟩ : h1SplitSubmodule) =
      wH from rfl, havg0] at hw_apply
  exact hw_apply.symm.trans hlin

/-- **Theorem `4.1` (simple eigenvalues)**: every eigenvalue
`z ∈ (singleMomentum v α).pointSpectrum` has multiplicity `1`. -/
theorem finrank_ker_smulSub_singleMomentum_eq_one {v : L2Real} {α : ℝ} {z : ℂ}
    (hz : z ∈ (singleMomentum v α).pointSpectrum) :
    Module.finrank ℂ (LinearMap.ker ((singleMomentum v α).smulSub z)) = 1 := by
  obtain ⟨ψ, hψ_ne, heq⟩ := hz
  have hmem : ψ ∈ LinearMap.ker ((singleMomentum v α).smulSub z) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, heq, sub_self]
  let f : ℂ →ₗ[ℂ] LinearMap.ker ((singleMomentum v α).smulSub z) :=
    LinearMap.toSpanSingleton ℂ _ ⟨ψ, hmem⟩
  have hinj : Function.Injective f := fun c₁ c₂ hc ↦ by
    have hv : c₁ • (ψ : L2Real) = c₂ • (ψ : L2Real) :=
      congrArg (fun x : LinearMap.ker ((singleMomentum v α).smulSub z) ↦ (x.1 : L2Real)) hc
    rw [← sub_eq_zero, ← sub_smul] at hv
    exact sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_right hψ_ne)
  have hsurj : Function.Surjective f := fun ⟨ψ₂, hker₂⟩ ↦ by
    have he₂ : singleMomentum v α ψ₂ = z • (ψ₂ : L2Real) := by
      have hk := LinearMap.mem_ker.1 hker₂
      rw [LinearPMap.smulSub_apply, sub_eq_zero] at hk; exact hk.symm
    obtain ⟨c, rfl⟩ := eq_smul_of_singleMomentum_eigenfun hψ_ne heq he₂
    exact ⟨c, Subtype.ext rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm.trans (Module.finrank_self ℂ)

/-- **Theorem `4.1` (multiplicity `≤ 1`)**: every eigenspace of `singleMomentum v α` has dimension
at most `1` (`paper_DN_en_05.tex` line 844). -/
theorem finrank_ker_smulSub_singleMomentum_le_one (v : L2Real) (α : ℝ) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((singleMomentum v α).smulSub z)) ≤ 1 := by
  by_cases hz : z ∈ (singleMomentum v α).pointSpectrum
  · exact (finrank_ker_smulSub_singleMomentum_eq_one hz).le
  · have _ : Subsingleton (LinearMap.ker ((singleMomentum v α).smulSub z)) :=
      ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ by
        have h0 (x : (singleMomentum v α).domain)
            (hx : x ∈ LinearMap.ker ((singleMomentum v α).smulSub z)) : x = 0 := by
          by_contra hne
          have heq := LinearMap.mem_ker.1 hx
          rw [LinearPMap.smulSub_apply, sub_eq_zero] at heq
          exact hz ⟨x, fun h ↦ hne (Subtype.ext h), heq.symm⟩
        exact Subtype.ext ((h0 u hu).trans (h0 w hw).symm)⟩
    rw [Module.finrank_eq_zero_of_subsingleton ℂ (LinearMap.ker ((singleMomentum v α).smulSub z))]
    exact Nat.zero_le 1

end Theorem41

/-! ### Example 4.1: constant step potential on `(0, 1)` -/

section Example41

private def example41PotFn (k : ℂ) : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ k

private lemma memLp_example41PotFn (k : ℂ) : MemLp (example41PotFn k) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet k
    (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))

/-- Step potential `example41Pot k` equal to `k` on `(0, 1)` and `0` outside `[0, 1]`
(`paper_DN_en_05.tex` Example `4.1` line 858). -/
def example41Pot (k : ℂ) : L2Real := (memLp_example41PotFn k).toLp (example41PotFn k)

/-- Almost-everywhere evaluation of `example41Pot k`. -/
theorem coeFn_example41Pot (k : ℂ) :
    (example41Pot k : ℝ → ℂ) =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator fun _ ↦ k :=
  (memLp_example41PotFn k).coeFn_toLp

/-- `example41Pot k` is integrable on `ℝ`. -/
theorem integrable_example41Pot (k : ℂ) : Integrable (example41Pot k : ℝ → ℂ) volume := by
  have hi : Integrable (example41PotFn k) volume :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo
  exact hi.congr (coeFn_example41Pot k).symm

private def example41EigenfunFn (α : ℝ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator fun x ↦ 2 * Complex.exp (I * α) * (1 - (x : ℂ))

private lemma memLp_example41EigenfunFn (α : ℝ) : MemLp (example41EigenfunFn α) 2 volume := by
  refine (memLp_example41PotFn (2 : ℂ)).mono ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((by fun_prop : Continuous fun x : ℝ ↦
      2 * Complex.exp (I * α) * (1 - (x : ℂ))).measurable.indicator
      measurableSet_Ioo).aestronglyMeasurable
  · dsimp only [example41EigenfunFn, example41PotFn]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, norm_mul, norm_ofNat,
        Complex.norm_exp, show (I * (α : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.2 hx.2)]
      linarith [hx.1]
    · simp [hx]

/-- Explicit zero-mode eigenfunction `ψ₀(x) = 2 e^{iα}(1 - x)` on `(0, 1)` and `0` outside `[0, 1]`
for Example `4.1` (`paper_DN_en_05.tex` line 861). -/
def example41Eigenfun (α : ℝ) : L2Real :=
  (memLp_example41EigenfunFn α).toLp (example41EigenfunFn α)

/-- Almost-everywhere evaluation of `example41Eigenfun α`. -/
theorem coeFn_example41Eigenfun (α : ℝ) :
    (example41Eigenfun α : ℝ → ℂ) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator fun x ↦ 2 * Complex.exp (I * α) * (1 - (x : ℂ)) :=
  (memLp_example41EigenfunFn α).coeFn_toLp

private lemma setIntegral_mul_example41Pot (k : ℂ) (s : Set ℝ) (f : ℝ → ℂ) :
    ∫ y in s, f y * (example41Pot k : ℝ → ℂ) y = ∫ y in Ioo (0 : ℝ) 1 ∩ s, f y * k := by
  have hcongr : ∫ y in s, f y * (example41Pot k : ℝ → ℂ) y =
      ∫ y in s, (Ioo (0 : ℝ) 1).indicator (fun y ↦ f y * k) y :=
    integral_congr_ae (ae_restrict_of_ae ((coeFn_example41Pot k).mono fun y hy ↦ by
      dsimp only; rw [hy]; by_cases h : y ∈ Ioo (0 : ℝ) 1 <;> simp [h]))
  rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]

private lemma traces_example41 (k : ℂ) (lam : ℝ) :
    (∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (example41Pot k : ℝ → ℂ) y) = 0 ∧
      (∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (example41Pot k : ℝ → ℂ) y) =
        k * ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * y) := by
  refine ⟨?_, ?_⟩
  · rw [setIntegral_mul_example41Pot, show Ioo (0 : ℝ) 1 ∩ Iio 0 = ∅ from by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_Iio, mem_empty_iff_false, iff_false]
      intro hy; linarith [hy.1.1, hy.2], setIntegral_empty]
  · rw [setIntegral_mul_example41Pot, show Ioo (0 : ℝ) 1 ∩ Ioi 0 = Ioo 0 1 from
      inter_eq_left.2 fun _ hy ↦ hy.1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const, mul_comm]

private lemma exp_I_alpha_cancel (α : ℝ) :
    Complex.exp (-I * α) * (-I * (2 * I * Complex.exp (I * α))) = 2 := by
  calc Complex.exp (-I * α) * (-I * (2 * I * Complex.exp (I * α)))
      = -2 * (I * I) * (Complex.exp (I * α) * Complex.exp (-I * α)) := by ring
    _ = 2 := by rw [Complex.I_mul_I, exp_mul_exp_neg]; ring

/-- Explicit eigenfunction verification for `example41Eigenfun α` at `k = 2 i e^{iα}`. -/
theorem example41Eigenfun_mem_domain_and_apply (α : ℝ) :
    example41Eigenfun α ≠ 0 ∧
      ∃ hdom : example41Eigenfun α ∈
          (singleMomentum (example41Pot (2 * I * Complex.exp (I * α))) α).domain,
        singleMomentum (example41Pot (2 * I * Complex.exp (I * α))) α
          ⟨example41Eigenfun α, hdom⟩ = 0 := by
  let k₀ : ℂ := 2 * I * Complex.exp (I * α)
  have hcand : singleEigenCandidateL1 (example41Pot k₀) 0 = example41EigenfunFn α := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [singleEigenCandidateL1_def, ite_eq_right (not_lt.2 hx.le), ite_eq_left hx,
        setIntegral_mul_example41Pot, show Ioo (0 : ℝ) 1 ∩ Iio x = ∅ from by
          ext y; simp only [mem_inter_iff, mem_Ioo, mem_Iio, mem_empty_iff_false, iff_false]
          intro hy; linarith [hy.1.1, hy.2],
        setIntegral_empty, mul_zero, example41EigenfunFn,
        indicator_of_notMem (s := Ioo (0 : ℝ) 1) (fun hm ↦ not_lt_of_gt hm.1 hx)]
    · simp [singleEigenCandidateL1_def, example41EigenfunFn]
    · rw [singleEigenCandidateL1_def, ite_eq_left hx, setIntegral_mul_example41Pot,
        example41EigenfunFn]
      rcases lt_or_ge x 1 with hx1 | hx1
      · have hinter : Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
          ext y; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
          exact ⟨fun hy ↦ ⟨hy.2, hy.1.2⟩, fun hy ↦ ⟨⟨hx.trans hy.1, hy.2⟩, hy.1⟩⟩
        rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le,
          intervalIntegral.integral_mul_const, indicator_of_mem (s := Ioo (0 : ℝ) 1) ⟨hx, hx1⟩,
          show (∫ y in x..1, Complex.exp (-I * ((0 : ℝ) : ℂ) * ((x : ℂ) - y))) = 1 - (x : ℂ)
            by simp]
        dsimp only [k₀]
        linear_combination -2 * Complex.exp (I * α) * (1 - (x : ℂ)) * Complex.I_mul_I
      · rw [show Ioo (0 : ℝ) 1 ∩ Ioi x = ∅ from by
            ext y; simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false]
            intro hy; linarith [hy.1.2, hy.2],
          setIntegral_empty, mul_zero,
          indicator_of_notMem (s := Ioo (0 : ℝ) 1) (fun hm ↦ not_lt_of_ge hx1 hm.2)]
  have hf₀ : MemLp (singleEigenCandidateL1 (example41Pot k₀) 0) 2 volume :=
    hcand ▸ memLp_example41EigenfunFn α
  have htoLp : hf₀.toLp (singleEigenCandidateL1 (example41Pot k₀) 0) = example41Eigenfun α :=
    Lp.ext (hf₀.coeFn_toLp.trans
      ((EventuallyEq.of_eq hcand).trans (coeFn_example41Eigenfun α).symm))
  obtain ⟨hLm, hLp⟩ := traces_example41 k₀ 0
  have hint1 : (∫ y in (0 : ℝ)..1, Complex.exp (I * ((0 : ℝ) : ℂ) * y)) = 1 := by simp
  have hnorm : IsSingleNormalizedEigenfun (example41Pot k₀) α 0
      (hf₀.toLp (singleEigenCandidateL1 (example41Pot k₀) 0)) := by
    refine isSingleNormalizedEigenfun_toLp_of_integrable (integrable_example41Pot k₀) hf₀ ?_ ?_
    · rw [hLm, hLp, hint1, mul_one, mul_zero, zero_add]; exact exp_I_alpha_cancel α
    · rw [hLm, hLp, hint1, mul_one, mul_zero, zero_sub, htoLp, ← integral_mul_star_eq_inner]
      have hae : (fun x : ℝ ↦ (example41Eigenfun α : ℝ → ℂ) x *
            star ((example41Pot k₀ : ℝ → ℂ) x)) =ᵐ[volume]
          (Ioo (0 : ℝ) 1).indicator (fun x ↦ (-4 * I) * (1 - (x : ℂ))) := by
        filter_upwards [coeFn_example41Eigenfun α, coeFn_example41Pot k₀] with x h1 h2; rw [h1, h2]
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]; dsimp only [k₀]
          rw [star_mul, star_mul, star_ofNat, Complex.star_def, Complex.conj_I,
            ← Complex.star_def, star_exp_I_mul]
          linear_combination (-4 * I * (1 - (x : ℂ))) * exp_mul_exp_neg I α
        · simp [hx]
      have hint_half : (∫ x in (0 : ℝ)..1, (1 - (x : ℂ))) = 1 / 2 := by
        have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - (s : ℂ) ^ 2 / 2) (1 - (t : ℂ)) t :=
          (hasDerivAt_id t).ofReal_comp.sub
            ((((hasDerivAt_id t).ofReal_comp.pow 2).div_const 2).congr_deriv (by dsimp; ring))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
          ((by fun_prop : Continuous fun x : ℝ ↦ (1 : ℂ) - x).intervalIntegrable 0 1)]; norm_num
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, hint_half]
      dsimp only [k₀]; rw [exp_I_alpha_cancel α]; linear_combination -2 * Complex.I_mul_I
  rw [htoLp] at hnorm
  obtain ⟨hne, hdom, heig⟩ := singleEigen_mem_domain_and_apply hnorm
  exact ⟨hne, hdom, by simpa using heig⟩

/-- **Example `4.1` (`λ = 0` criterion, `paper_DN_en_05.tex` line 858)**:
`0 ∈ (singleMomentum (example41Pot k) α).pointSpectrum ↔ k = 2 * I * Complex.exp (I * α)`. -/
theorem zero_mem_pointSpectrum_example41Pot_iff (k : ℂ) (α : ℝ) :
    (0 : ℂ) ∈ (singleMomentum (example41Pot k) α).pointSpectrum ↔
      k = 2 * I * Complex.exp (I * α) := by
  constructor
  · intro hz
    have hz0 : ((0 : ℝ) : ℂ) ∈ (singleMomentum (example41Pot k) α).pointSpectrum := by
      simpa using hz
    obtain ⟨_, hsum, _⟩ :=
      (mem_pointSpectrum_singleMomentum_iff_of_integrable (integrable_example41Pot k) α 0).1 hz0
    obtain ⟨hLm, hLp⟩ := traces_example41 k 0
    rw [hLm, hLp, show (∫ y in (0 : ℝ)..1, Complex.exp (I * ((0 : ℝ) : ℂ) * y)) = 1 by simp,
      mul_one, mul_zero, zero_add] at hsum
    calc k = -(I * I) * (Complex.exp (I * α) * Complex.exp (-I * α)) * k := by
            rw [Complex.I_mul_I, exp_mul_exp_neg]; ring
      _ = I * Complex.exp (I * α) * (Complex.exp (-I * α) * (-I * k)) := by ring
      _ = 2 * I * Complex.exp (I * α) := by rw [hsum]; ring
  · rintro rfl
    obtain ⟨hne, hdom, heig⟩ := example41Eigenfun_mem_domain_and_apply α
    exact ⟨⟨example41Eigenfun α, hdom⟩, hne, by simpa using heig⟩

/-- **Example `4.1` (uniqueness of `λ = 0`, `paper_DN_en_05.tex` lines 858–863)**:
for `k = 2 i e^{iα}`, `(singleMomentum (example41Pot k) α).pointSpectrum = {0}`. -/
theorem pointSpectrum_example41Pot (α : ℝ) :
    (singleMomentum (example41Pot (2 * I * Complex.exp (I * α))) α).pointSpectrum = {0} := by
  let k₀ : ℂ := 2 * I * Complex.exp (I * α)
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨(zero_mem_pointSpectrum_example41Pot_iff k₀ α).2 rfl, fun z hz ↦ ?_⟩
  let lam : ℝ := z.re
  have hz_eq : z = (lam : ℂ) := eq_ofReal_re_of_mem_pointSpectrum hz
  rw [hz_eq] at hz ⊢
  by_contra hne0
  have hlam : lam ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
  obtain ⟨_, hsum, _⟩ := (mem_pointSpectrum_singleMomentum_iff_of_integrable
    (integrable_example41Pot k₀) α lam).1 hz
  obtain ⟨hLm, hLp⟩ := traces_example41 k₀ lam
  rw [hLm, hLp, mul_zero, zero_add, show Complex.exp (-I * α) *
      (-I * (k₀ * ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * y))) =
      (Complex.exp (-I * α) * (-I * k₀)) * ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * y)
    by ring, exp_I_alpha_cancel α] at hsum
  have hint_one : (∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * y)) = 1 := by
    linear_combination hsum / 2
  have hnz : I * (lam : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.2 hlam)
  have hftc : (∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * y)) =
      (Complex.exp (I * (lam : ℂ)) - 1) / (I * (lam : ℂ)) := by
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (lam : ℂ) * s) / (I * (lam : ℂ)))
        (Complex.exp (I * (lam : ℂ) * t)) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ I * (lam : ℂ) * (s : ℂ)) (I * (lam : ℂ)) t :=
        ((hasDerivAt_id t).ofReal_comp.const_mul (I * (lam : ℂ))).congr_deriv (by simp)
      exact ((h0.cexp).div_const (I * (lam : ℂ))).congr_deriv (by field_simp [hnz])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((contDiff_ePos lam).continuous.intervalIntegrable 0 1)]; simp [sub_div]
  rw [hftc, div_eq_one_iff_eq hnz] at hint_one
  let θ : ℝ := lam / 2
  have hθ0 : θ ≠ 0 := div_ne_zero hlam two_ne_zero
  have hsin : Complex.exp (I * (θ : ℂ)) - Complex.exp (-I * (θ : ℂ)) = 2 * I * Real.sin θ := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, show -I * (θ : ℂ) = (-(θ : ℂ)) * I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]; ring
  have hshift : Complex.exp (I * (θ : ℂ)) - Complex.exp (-I * (θ : ℂ)) =
      I * (lam : ℂ) * Complex.exp (-I * (θ : ℂ)) := by
    rw [← hint_one, sub_mul, one_mul, ← Complex.exp_add]; congr 2; dsimp [θ]; push_cast; ring
  have hnorm_eq : ‖(2 : ℂ) * I * (Real.sin θ : ℂ)‖ =
      ‖I * (lam : ℂ) * Complex.exp (-I * (θ : ℂ))‖ := by rw [← hsin, hshift]
  have hL : ‖(2 : ℂ) * I * (Real.sin θ : ℂ)‖ = 2 * |Real.sin θ| := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hR : ‖I * (lam : ℂ) * Complex.exp (-I * (θ : ℂ))‖ = 2 * |θ| := by
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, show (-I * (θ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
      show lam = 2 * θ by dsimp [θ]; ring, abs_mul, abs_of_pos two_pos]
  linarith [hL.symm.trans (hnorm_eq.trans hR), Real.abs_sin_lt_abs hθ0]

end Example41

/-! ### Example 4.2 and Erratum E5: exponential potential on `(0, ∞)` -/

section Example42

private def example42PotFn (k : ℂ) (γ x : ℝ) : ℂ :=
  if 0 < x then k * Complex.exp (-(1 + I * (γ : ℂ)) * (x : ℂ)) else 0

private lemma norm_example42PotFn (k : ℂ) (γ x : ℝ) :
    ‖example42PotFn k γ x‖ = (Ioi (0 : ℝ)).indicator (fun t ↦ ‖k‖ * Real.exp (-t)) x := by
  dsimp only [example42PotFn]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, indicator_of_mem (mem_Ioi.2 hx), norm_mul, Complex.norm_exp,
      show (-(1 + I * (γ : ℂ)) * (x : ℂ)).re = -x by simp]
  · simp [hx]

private lemma measurable_example42PotFn (k : ℂ) (γ : ℝ) : Measurable (example42PotFn k γ) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma memLp_example42PotFn (k : ℂ) (γ : ℝ) : MemLp (example42PotFn k γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (measurable_example42PotFn k γ).aestronglyMeasurable).2
    ?_
  refine (IntegrableOn.integrable_indicator
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (‖k‖ ^ 2))
    measurableSet_Ioi).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_example42PotFn]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 hx), mul_pow,
      ← Real.exp_nat_mul]; ring_nf
  · simp [hx]

/-- Exponential potential `v(x) = θ(x) k e^{-(1 + i γ) x}` of Example `4.2`
(`paper_DN_en_05.tex` line 865). -/
def example42Pot (k : ℂ) (γ : ℝ) : L2Real :=
  (memLp_example42PotFn k γ).toLp (example42PotFn k γ)

/-- Almost-everywhere evaluation of `example42Pot k γ`. -/
theorem coeFn_example42Pot (k : ℂ) (γ : ℝ) :
    (example42Pot k γ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then k * Complex.exp (-(1 + I * (γ : ℂ)) * (x : ℂ)) else 0 :=
  (memLp_example42PotFn k γ).coeFn_toLp

/-- `example42Pot k γ` is integrable on `ℝ`. -/
theorem integrable_example42Pot (k : ℂ) (γ : ℝ) :
    Integrable (example42Pot k γ : ℝ → ℂ) volume := by
  refine ((integrable_norm_iff (measurable_example42PotFn k γ).aestronglyMeasurable).1 <|
    (IntegrableOn.integrable_indicator
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ‖k‖)
      measurableSet_Ioi).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [norm_example42PotFn]; ring_nf)).congr (coeFn_example42Pot k γ).symm

/-- Repaired eigenfunction `ψ_γ(x) = θ(x)(-i k e^{-(1 + i γ) x}) = (-i) • example42Pot k γ` for
Example `4.2` (`paper_DN_en_05.tex` line 870; see Erratum E5). -/
def example42Eigenfun (k : ℂ) (γ : ℝ) : L2Real := (-I) • example42Pot k γ

/-- Definitional unfolding of `example42Eigenfun`. -/
theorem example42Eigenfun_def (k : ℂ) (γ : ℝ) :
    example42Eigenfun k γ = (-I) • example42Pot k γ := by rfl

/-- Almost-everywhere evaluation of `example42Eigenfun k γ`. -/
theorem coeFn_example42Eigenfun (k : ℂ) (γ : ℝ) :
    (example42Eigenfun k γ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then -I * k * Complex.exp (-(1 + I * (γ : ℂ)) * (x : ℂ)) else 0 := by
  rw [example42Eigenfun_def]
  filter_upwards [Lp.coeFn_smul (-I) (example42Pot k γ), coeFn_example42Pot k γ] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]; split_ifs <;> ring

private lemma one_add_I_mul_ofReal_ne_zero (r : ℝ) : (1 : ℂ) + I * (r : ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg Complex.re h

private lemma integral_Ioi_example42 (k : ℂ) (γ lam x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Ioi x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) *
        (example42Pot k γ : ℝ → ℂ) y) =
      (k / (1 + I * ((γ - lam : ℝ) : ℂ))) * Complex.exp (-(1 + I * (γ : ℂ)) * (x : ℂ)) := by
  let μ : ℂ := -(1 : ℂ) - I * ((γ - lam : ℝ) : ℂ)
  have hμ_re : μ.re < 0 := by dsimp [μ]; norm_num
  have hμ_neg : -μ = 1 + I * ((γ - lam : ℝ) : ℂ) := by dsimp [μ]; ring
  have hae : (fun y : ℝ ↦ Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) *
        (example42Pot k γ : ℝ → ℂ) y) =ᵐ[volume.restrict (Ioi x)]
      fun y : ℝ ↦ (k * Complex.exp (-I * (lam : ℂ) * x)) * Complex.exp (μ * y) := by
    filter_upwards [ae_restrict_of_ae (coeFn_example42Pot k γ), ae_restrict_mem measurableSet_Ioi]
      with y hy (hyx : x < y)
    rw [hy, ite_eq_left (hx.trans_lt hyx)]
    calc Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) *
            (k * Complex.exp (-(1 + I * (γ : ℂ)) * y))
        = k * (Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) *
            Complex.exp (-(1 + I * (γ : ℂ)) * y)) := by ring
      _ = (k * Complex.exp (-I * (lam : ℂ) * x)) * Complex.exp (μ * y) := by
            rw [mul_assoc k, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; dsimp [μ]; push_cast; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi hμ_re x]
  calc k * Complex.exp (-I * (lam : ℂ) * x) * (-Complex.exp (μ * x) / μ)
      = (k / -μ) * (Complex.exp (-I * (lam : ℂ) * x) * Complex.exp (μ * x)) := by
          rw [neg_div, div_neg, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = (k / (1 + I * ((γ - lam : ℝ) : ℂ))) * Complex.exp (-(1 + I * (γ : ℂ)) * x) := by
          rw [hμ_neg, ← Complex.exp_add]; congr 2; dsimp [μ]; push_cast; ring

private lemma singleEigenCandidateL1_example42Pot (k : ℂ) (γ lam x : ℝ) :
    singleEigenCandidateL1 (example42Pot k γ) lam x =
      example42PotFn (-I * k / (1 + I * ((γ - lam : ℝ) : ℂ))) γ x := by
  dsimp only [example42PotFn]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [singleEigenCandidateL1_def, ite_eq_right (not_lt.2 hx.le), ite_eq_left hx,
      ite_eq_right (not_lt.2 hx.le)]
    have hae : (fun y : ℝ ↦ Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - y)) *
          (example42Pot k γ : ℝ → ℂ) y) =ᵐ[volume.restrict (Iio x)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [ae_restrict_of_ae (coeFn_example42Pot k γ),
        ae_restrict_mem measurableSet_Iio] with y hy (hyx : y < x)
      rw [hy, ite_eq_right (not_lt.2 (hyx.trans hx).le), mul_zero]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero, mul_zero]
  · simp [singleEigenCandidateL1_def]
  · rw [singleEigenCandidateL1_def, ite_eq_left hx, ite_eq_left hx,
      integral_Ioi_example42 k γ lam x hx.le]; ring

private lemma traces_example42 (k : ℂ) (γ lam : ℝ) :
    (∫ y in Iio (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (example42Pot k γ : ℝ → ℂ) y) = 0 ∧
      (∫ y in Ioi (0 : ℝ), Complex.exp (I * (lam : ℂ) * y) * (example42Pot k γ : ℝ → ℂ) y) =
        k / (1 + I * ((γ - lam : ℝ) : ℂ)) := by
  refine ⟨?_, by simpa [sub_eq_add_neg] using integral_Ioi_example42 k γ lam 0 le_rfl⟩
  have hae : (fun y : ℝ ↦ Complex.exp (I * (lam : ℂ) * y) * (example42Pot k γ : ℝ → ℂ) y) =ᵐ[
      volume.restrict (Iio 0)] fun _ ↦ (0 : ℂ) := by
    filter_upwards [ae_restrict_of_ae (coeFn_example42Pot k γ),
      ae_restrict_mem measurableSet_Iio] with y hy (hy0 : y < 0)
    rw [hy, ite_eq_right (not_lt.2 hy0.le), mul_zero]
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

private lemma inner_self_example42Pot (k : ℂ) (γ : ℝ) :
    ⟪example42Pot k γ, example42Pot k γ⟫_ℂ = ((‖k‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [← integral_mul_star_eq_inner]
  have hae : (fun x : ℝ ↦ (example42Pot k γ : ℝ → ℂ) x * star ((example42Pot k γ : ℝ → ℂ) x)) =ᵐ[
      volume] fun x : ℝ ↦ (((Ioi (0 : ℝ)).indicator
        (fun t ↦ ‖k‖ ^ 2 * Real.exp (-2 * t)) x : ℝ) : ℂ) := by
    filter_upwards [coeFn_example42Pot k γ] with x hx; rw [hx]
    by_cases hgt : 0 < x
    · rw [ite_eq_left hgt, indicator_of_mem (mem_Ioi.2 hgt), Complex.star_def, Complex.mul_conj',
        norm_mul, Complex.norm_exp, show (-(1 + I * (γ : ℂ)) * (x : ℂ)).re = -x by simp,
        ← Complex.ofReal_pow, mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf
    · simp [hgt]
  rw [integral_congr_ae hae, integral_complex_ofReal,
    MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; congr 1; norm_num; ring

/-- Repaired eigenfunction verification for `example42Eigenfun (2 * I * e^{iα}) γ` (`λ = γ`). -/
theorem example42Eigenfun_mem_domain_and_apply (α γ : ℝ) :
    example42Eigenfun (2 * I * Complex.exp (I * α)) γ ≠ 0 ∧
      ∃ hdom : example42Eigenfun (2 * I * Complex.exp (I * α)) γ ∈
          (singleMomentum (example42Pot (2 * I * Complex.exp (I * α)) γ) α).domain,
        singleMomentum (example42Pot (2 * I * Complex.exp (I * α)) γ) α
          ⟨example42Eigenfun (2 * I * Complex.exp (I * α)) γ, hdom⟩ =
          (γ : ℂ) • example42Eigenfun (2 * I * Complex.exp (I * α)) γ := by
  let k₀ : ℂ := 2 * I * Complex.exp (I * α)
  have hcand : singleEigenCandidateL1 (example42Pot k₀ γ) γ = example42PotFn (-I * k₀) γ := by
    ext x; rw [singleEigenCandidateL1_example42Pot]; simp
  have hf₀ : MemLp (singleEigenCandidateL1 (example42Pot k₀ γ) γ) 2 volume :=
    hcand ▸ memLp_example42PotFn (-I * k₀) γ
  have htoLp : hf₀.toLp (singleEigenCandidateL1 (example42Pot k₀ γ) γ) = example42Eigenfun k₀ γ :=
    Lp.ext <| by
      filter_upwards [hf₀.coeFn_toLp, coeFn_example42Eigenfun k₀ γ] with x h1 h2
      rw [h1, hcand, h2]; rfl
  obtain ⟨hLm, hLp⟩ := traces_example42 k₀ γ γ
  have hnorm_k₀ : ‖k₀‖ = 2 := by
    dsimp only [k₀]; rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_exp,
      show (I * (α : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
  have hnorm : IsSingleNormalizedEigenfun (example42Pot k₀ γ) α γ
      (hf₀.toLp (singleEigenCandidateL1 (example42Pot k₀ γ) γ)) :=
    isSingleNormalizedEigenfun_toLp_of_integrable (integrable_example42Pot k₀ γ) hf₀
      (by rw [hLm, hLp, sub_self, Complex.ofReal_zero, mul_zero, add_zero, div_one, zero_add]
          exact exp_I_alpha_cancel α)
      (by rw [hLm, hLp, sub_self, Complex.ofReal_zero, mul_zero, add_zero, div_one, zero_sub,
            htoLp, example42Eigenfun_def, inner_smul_right, inner_self_example42Pot, hnorm_k₀,
            exp_I_alpha_cancel α]
          push_cast; linear_combination -2 * Complex.I_mul_I)
  rw [htoLp] at hnorm; exact singleEigen_mem_domain_and_apply hnorm

/-- **Example `4.2` (`paper_DN_en_05.tex` lines 865–873)**: for `k = 2 i e^{iα}`,
`(singleMomentum (example42Pot k γ) α).pointSpectrum = {(γ : ℂ)}`. -/
theorem pointSpectrum_example42Pot (α γ : ℝ) :
    (singleMomentum (example42Pot (2 * I * Complex.exp (I * α)) γ) α).pointSpectrum =
      {(γ : ℂ)} := by
  let k₀ : ℂ := 2 * I * Complex.exp (I * α)
  ext z; rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    let lam : ℝ := z.re
    have hz_eq : z = (lam : ℂ) := eq_ofReal_re_of_mem_pointSpectrum hz
    rw [hz_eq] at hz ⊢
    obtain ⟨_, hsum, _⟩ := (mem_pointSpectrum_singleMomentum_iff_of_integrable
      (integrable_example42Pot k₀ γ) α lam).1 hz
    obtain ⟨hLm, hLp⟩ := traces_example42 k₀ γ lam
    rw [hLm, hLp, mul_zero, zero_add, show Complex.exp (-I * α) *
        (-I * (k₀ / (1 + I * ((γ - lam : ℝ) : ℂ)))) =
        (Complex.exp (-I * α) * (-I * k₀)) / (1 + I * ((γ - lam : ℝ) : ℂ)) by ring,
      exp_I_alpha_cancel α, div_eq_iff (one_add_I_mul_ofReal_ne_zero (γ - lam))] at hsum
    have h0 : I * ((γ - lam : ℝ) : ℂ) = 0 := by linear_combination -hsum / 2
    have hre : γ - lam = 0 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left I_ne_zero)
    exact congrArg Complex.ofReal (sub_eq_zero.1 hre).symm
  · rintro rfl
    obtain ⟨hne, hdom, heig⟩ := example42Eigenfun_mem_domain_and_apply α γ
    exact ⟨⟨example42Eigenfun k₀ γ, hdom⟩, hne, heig⟩

/-- Literal printed formula `θ(x)(-i k e^{-x})` from `paper_DN_en_05.tex` line 865 (omitting the
oscillatory factor `e^{-i γ x}`; equals `example42Eigenfun k 0`). -/
def example42PrintedEigenfun (k : ℂ) : L2Real := example42Eigenfun k 0

/-- Definitional unfolding of `example42PrintedEigenfun`. -/
theorem example42PrintedEigenfun_def (k : ℂ) :
    example42PrintedEigenfun k = example42Eigenfun k 0 := by rfl

/-- Almost-everywhere evaluation of `example42PrintedEigenfun k`. -/
theorem coeFn_example42PrintedEigenfun (k : ℂ) :
    (example42PrintedEigenfun k : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then -I * k * Complex.exp (-(x : ℂ)) else 0 := by
  rw [example42PrintedEigenfun_def]
  filter_upwards [coeFn_example42Eigenfun k 0] with x hx; rw [hx]; simp

/-- **Erratum E5 counterexample**: at `γ = 1`, `α = 0`, `k = 2 i`, the literal printed formula
`example42PrintedEigenfun (2 * I)` (`x > 0 ↦ 2 e^{-x}`) is NOT an eigenfunction of
`singleMomentum (example42Pot (2 * I) 1) 0` for eigenvalue `1`. -/
theorem example42_printed_eigenfun_counterexample :
    ¬ ∃ hdom : example42PrintedEigenfun (2 * I) ∈
        (singleMomentum (example42Pot (2 * I) 1) 0).domain,
      singleMomentum (example42Pot (2 * I) 1) 0 ⟨example42PrintedEigenfun (2 * I), hdom⟩ =
        (1 : ℂ) • example42PrintedEigenfun (2 * I) := by
  let k₀ : ℂ := 2 * I * Complex.exp (I * ((0 : ℝ) : ℂ))
  have hk0 : (2 : ℂ) * I = k₀ := by simp [k₀]
  rw [hk0]; rintro ⟨hdom₀, heig₀⟩
  obtain ⟨hne₁, hdom₁, heig₁⟩ := example42Eigenfun_mem_domain_and_apply 0 1
  rw [Complex.ofReal_one] at heig₁
  obtain ⟨c, hc⟩ := eq_smul_of_singleMomentum_eigenfun hne₁ heig₁ heig₀
  have hval : example42PrintedEigenfun k₀ = c • example42Eigenfun k₀ 1 := congrArg Subtype.val hc
  rw [← hk0] at hval
  let f₀ : ℝ → ℂ := fun x ↦ 2 * Complex.exp (-(x : ℂ))
  let f₁ : ℝ → ℂ := fun x ↦ c * (2 * Complex.exp (-(1 + I) * (x : ℂ)))
  have hae : f₀ =ᵐ[volume.restrict (Icc 0 (Real.pi + 1))] f₁ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae (coeFn_example42PrintedEigenfun (2 * I)),
      ae_restrict_of_ae (Lp.coeFn_smul c (example42Eigenfun (2 * I) 1)),
      ae_restrict_of_ae (coeFn_example42Eigenfun (2 * I) 1),
      ae_restrict_mem measurableSet_Ioo] with x hx₀ hsc hx₁ hxI
    have h0eq : (example42PrintedEigenfun (2 * I) : ℝ → ℂ) x =
        (c • example42Eigenfun (2 * I) 1 : L2Real) x := by rw [hval]
    rw [hx₀, hsc, Pi.smul_apply, smul_eq_mul, hx₁] at h0eq
    simp only [hxI.1, ↓reduceIte, Complex.ofReal_one, mul_one] at h0eq
    have h2 : -I * (2 * I) = (2 : ℂ) := by linear_combination -2 * Complex.I_mul_I
    rw [h2] at h0eq; exact h0eq
  have hcont₀ : ContinuousOn f₀ (Icc 0 (Real.pi + 1)) :=
    (continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).continuousOn
  have hcont₁ : ContinuousOn f₁ (Icc 0 (Real.pi + 1)) :=
    (continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by positivity : (0 : ℝ) ≠ Real.pi + 1)
    hae hcont₀ hcont₁
  have hat0 := heq ⟨le_rfl, by positivity⟩
  dsimp only [f₀, f₁] at hat0
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hat0
  have hc1 : c = 1 := by linear_combination -hat0 / 2
  have hat_pi := heq ⟨Real.pi_pos.le, by linarith⟩
  dsimp only [f₀, f₁] at hat_pi
  rw [hc1, one_mul, show -(1 + I) * (Real.pi : ℂ) = -(Real.pi : ℂ) - (Real.pi : ℂ) * I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one] at hat_pi
  exact Complex.exp_ne_zero (-(Real.pi : ℂ)) (by linear_combination hat_pi / 4)

end Example42

end

end Papers.arxiv_2312_15775
