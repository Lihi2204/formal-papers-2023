module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral PDE Reduction, Integrating Factor, and Exact Duhamel Formula

Formalization of Section 2.2 ("Pseudo-Spectral Version of Conservative Equations") of
Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares (`arXiv:2305.08998`):

1. **Box Fourier integral transform on `(0, L)^d`**: unnormalized periodic-box integral transform
   `boxFourierIntegral`, exact volume scaling to `PeriodicBox.boxFourierCoeff`, zero-mode
   recovery, Hermitian conjugation symmetry for real fields, and linearity.
2. **Spatial derivative and Laplacian spectral diagonalization**: exact Fourier multipliers
   `I * PeriodicBox.freq (fun _ ↦ L) m j` and `-PeriodicBox.freqSq (fun _ ↦ L) m` for smooth
   periodic fields and their iterates via `PeriodicBox.boxFourierCoeff_fderiv_single_of_periodic`.
3. **Normalization and wavenumber-grid discrepancy**: exact computation showing that pairing the
   continuous box Fourier integral with the `N^{-d}` discrete inverse Fourier sum
   `paperDiscreteInvFourier` yields `(L / N)^d` on the constant `1` field (with 2D and 1D
   witnesses), and demonstrating that the `(N + 1)`-st endpoint wavenumber `2π N / L` aliases
   with the zero mode on an `N`-point uniform grid.
4. **General poly-Laplacian PDE spectral reduction**: transformation of
   `∂_t η = ∑_{α=0}^A cL α Δ^α η + ∑_{β=0}^B cN β Δ^β (f_β(η))` into a decoupled modal ODE
   in Fourier space, plus conservative zero-mode invariance when `cL 0 = 0` and `cN 0 = 0`.
5. **Modal ODE, integrating factor, and Duhamel variation-of-constants equivalence**:
   pure-linear exponential solution, pointwise integrating-factor equivalence, full two-way
   Duhamel formula, Lipschitz uniqueness, and equivalence with
   `NumericalAnalysis.IsSemilinearMatrixODESolution` on `1 × 1` real scalar modes.

## Main declarations

* `Papers.arxiv_2305_08998.boxFourierIntegral`,
  `boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff`, `boxFourierIntegral_zero`,
  `boxFourierIntegral_neg`, `boxFourierIntegral_add`, `boxFourierIntegral_smul`.
* `Papers.arxiv_2305_08998.boxLaplacian`, `boxFourierIntegral_partialDeriv`,
  `boxFourierIntegral_iteratedPartial`, `boxFourierIntegral_laplacian`,
  `boxFourierIntegral_iteratedLaplacian`.
* `Papers.arxiv_2305_08998.paperDiscreteInvFourier`, `erratum5_ft_ift_const_one_mismatch`,
  `erratum5_ft_ift_const_one_witness_2d`, `erratum5_ft_ift_const_one_witness_1d`,
  `erratum5_endpoint_wavenumber_alias`, `erratum5_endpoint_boxChar_alias`.
* `Papers.arxiv_2305_08998.polyLaplacianLinearSymbol`, `polyLaplacianNonlinearSymbol`,
  `polyLaplacian_spectral_ode`, `polyLaplacian_zeroMode_const`.
* `Papers.arxiv_2305_08998.IsModalODESolution`, `hasDerivAt_integratingFactor_iff`,
  `pure_linear_modal_solution_iff`, `pure_linear_modal_integratingFactor_const`,
  `isModalODESolution_iff_duhamel`, `modal_duhamel_uniqueness_of_lipschitz`,
  `modal_to_semilinearMatrixODE_bridge`.

## Source correspondence

* `main.tex` (Section 2.2):
  * `\label{eq:general_conservative_nonlinear_equation}`, lines 142–150:
    `boxFourierIntegral`, `boxFourierIntegral_partialDeriv`, `boxFourierIntegral_iteratedPartial`,
    `boxFourierIntegral_laplacian`, `boxFourierIntegral_iteratedLaplacian`.
  * `\label{eq:general_model_ft}`: `polyLaplacianLinearSymbol`, `polyLaplacianNonlinearSymbol`,
    `polyLaplacian_spectral_ode`, `polyLaplacian_zeroMode_const`.
  * `\label{eq:integrating_factor}`: `IsModalODESolution`, `pure_linear_modal_solution_iff`,
    `hasDerivAt_integratingFactor_iff`.
  * `\label{eq:general_formula}`: `isModalODESolution_iff_duhamel`,
    `modal_duhamel_uniqueness_of_lipschitz`, `modal_to_semilinearMatrixODE_bridge`.

## Formalization Notes

In `main.tex` (lines 143–149), the continuous integral forward
Fourier transform `\int_{L^d} \eta(r, t) e^{-i k \cdot r} dr` is paired with the discrete
inverse transform `(1 / N^d) \sum_k \tilde{\eta}_k(t) e^{i k \cdot r}`, which maps the constant
function `1` to `(L / N)^d` rather than `1` whenever `L ≠ N`
(`erratum5_ft_ift_const_one_mismatch`), and the `N + 1` wavenumbers `{0, 2π/L, ..., 2π N/L}`
duplicate the `0`-mode character at the endpoint `2π N / L` on the `N`-point uniform grid
(`erratum5_endpoint_wavenumber_alias`).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2305_08998

/-! ### 1. Box Fourier Integral Transform on `(0, L)^d` -/

section BoxFourierIntegral

variable {d : ℕ}

private theorem integrableOn_boxDomain_of_continuous {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) {f : (Fin d → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
  by_cases hL : 0 < L
  · let K : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 L
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ⊆ K := by
      intro x hx j _
      exact Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub
  · have hempty :
        PeriodicBox.boxDomain (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) = ∅ ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inr rfl
      · left
        ext x
        simp only [PeriodicBox.mem_boxDomain, Set.mem_empty_iff_false, iff_false, not_forall,
          not_and]
        refine ⟨⟨0, hd⟩, fun h0 ↦ ?_⟩
        linarith
    rcases hempty with hD | rfl
    · rw [hD]; exact integrableOn_empty
    · exact (hf.continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ _)

private theorem integrableOn_boxChar_mul (L : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume)
    (m : Fin d → ℤ) :
    IntegrableOn
      (fun x ↦ (f x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x))
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
  have hfc : IntegrableOn (fun x ↦ (f x : ℂ))
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have hcont : Continuous fun x ↦
      starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) :=
    Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m)
  have hmul : IntegrableOn
      (fun x ↦ starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) * (f x : ℂ))
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
    refine hfc.bdd_mul (c := 1) hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Complex.norm_conj, PeriodicBox.norm_boxChar]
  exact hmul.congr (Eventually.of_forall fun x ↦ mul_comm _ _)

private theorem integrableOn_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {s : Set (Fin d → ℝ)} (I : Finset ι) (F : ι → (Fin d → ℝ) → E)
    (hF : ∀ i ∈ I, IntegrableOn (F i) s volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, F i x) s volume := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a I, F i x) =
        fun x ↦ F a x + ∑ i ∈ I, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsplit]
    exact (hF a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Unnormalized continuous box Fourier transform on `(0, L)^d`:
`∫ x in (0, L)^d, f x * conj (boxChar 0 L m x)`. -/
noncomputable def boxFourierIntegral (L : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℤ) : ℂ :=
  ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
    (f x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)

/-- Definitional formula for `boxFourierIntegral`. -/
theorem boxFourierIntegral_def (L : ℝ) (f : (Fin d → ℝ) → ℝ) :
    boxFourierIntegral L f = fun m ↦
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        (f x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) :=
  rfl

/-- Evaluation formula for `boxFourierIntegral`. -/
@[simp, grind =]
theorem boxFourierIntegral_apply (L : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℤ) :
    boxFourierIntegral L f m =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        (f x : ℂ) * PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) (-m) x := by
  simp only [boxFourierIntegral, PeriodicBox.starRingEnd_boxChar]

/-- Relation between `boxFourierIntegral` and the normalized `PeriodicBox.boxFourierCoeff` on
`(0, L)^d` for `0 < L`. -/
theorem boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff {L : ℝ} (hL : 0 < L)
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℤ) :
    boxFourierIntegral L f m =
      (L : ℂ) ^ d * PeriodicBox.boxFourierCoeff 0 (fun _ ↦ L) (fun x ↦ (f x : ℂ)) m := by
  have hsub : (fun i : Fin d ↦ L - (0 : Fin d → ℝ) i) = fun _ ↦ L := by
    ext i; simp
  have hvol : PeriodicBox.boxVol (fun i : Fin d ↦ L - (0 : Fin d → ℝ) i) = L ^ d := by
    rw [hsub, PeriodicBox.boxVol_eq_prod (fun _ ↦ hL)]
    simp
  have ha0 : (0 : Fin d → ℝ) = fun _ ↦ 0 := rfl
  rw [boxFourierIntegral, PeriodicBox.boxFourierCoeff_def, hvol, ha0, Complex.ofReal_pow]
  have hL_ne : (L : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.2 hL.ne')
  rw [← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]

/-- The zero-frequency mode of `boxFourierIntegral` equals the spatial integral over `(0, L)^d`. -/
theorem boxFourierIntegral_zero (L : ℝ) (f : (Fin d → ℝ) → ℝ) :
    boxFourierIntegral L f 0 =
      ((∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), f x : ℝ) : ℂ) := by
  simp only [boxFourierIntegral_apply, neg_zero, PeriodicBox.boxChar_zero, mul_one]
  exact integral_ofReal

/-- Hermitian conjugation symmetry of `boxFourierIntegral` for real-valued fields. -/
theorem boxFourierIntegral_neg (L : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℤ) :
    boxFourierIntegral L f (-m) = star (boxFourierIntegral L f m) := by
  simp only [boxFourierIntegral_apply, neg_neg, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, PeriodicBox.starRingEnd_boxChar, neg_neg]

/-- Additivity of `boxFourierIntegral` for integrable fields on `(0, L)^d`. -/
theorem boxFourierIntegral_add (L : ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume)
    (hg : IntegrableOn g (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume)
    (m : Fin d → ℤ) :
    boxFourierIntegral L (f + g) m = boxFourierIntegral L f m + boxFourierIntegral L g m := by
  have hf' := integrableOn_boxChar_mul L hf m
  have hg' := integrableOn_boxChar_mul L hg m
  simp only [boxFourierIntegral]
  have hfun :
      (fun x ↦ ((f + g) x : ℂ) *
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)) =
      (fun x ↦ (f x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)) +
        (fun x ↦ (g x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)) := by
    ext x
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
  rw [hfun]
  exact integral_add hf' hg'

/-- Real scalar homogeneity of `boxFourierIntegral`. -/
theorem boxFourierIntegral_smul (L c : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℤ) :
    boxFourierIntegral L (c • f) m = (c : ℂ) * boxFourierIntegral L f m := by
  simp only [boxFourierIntegral]
  have hfun :
      (fun x ↦ ((c • f) x : ℂ) *
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)) =
      fun x ↦ (c : ℂ) • ((f x : ℂ) *
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [hfun, integral_smul, smul_eq_mul]

/-- Finite-sum linearity of `boxFourierIntegral`. -/
theorem boxFourierIntegral_sum {ι : Type*} (L : ℝ) (s : Finset ι) (F : ι → (Fin d → ℝ) → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume)
    (m : Fin d → ℤ) :
    boxFourierIntegral L (fun x ↦ ∑ i ∈ s, F i x) m =
      ∑ i ∈ s, boxFourierIntegral L (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxFourierIntegral_apply]
  | insert a s ha ih =>
    have hFa : IntegrableOn (F a) (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s,
        IntegrableOn (F i) (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntegrableOn (fun x ↦ ∑ i ∈ s, F i x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
      integrableOn_finset_sum s F hFs
    have hsplit : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsplit, boxFourierIntegral_add L hFa hsum_int m, ih hFs, Finset.sum_insert ha]

end BoxFourierIntegral

/-! ### 2. Spatial Derivatives and Laplacian Spectral Diagonalization -/

section SpatialDerivatives

variable {d : ℕ}

private theorem periodic_fderiv_single (L : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (j : Fin d) :
    ∀ x (n : Fin d → ℤ),
      fderiv ℝ f (fun i ↦ x i + (n i : ℝ) * L) (Pi.single j 1) = fderiv ℝ f x (Pi.single j 1) := by
  intro x n
  let shift : Fin d → ℝ := fun i ↦ (n i : ℝ) * L
  have hdiff := (hf.differentiable one_ne_zero (x + shift)).hasFDerivAt
  have hd0 := hdiff.comp x ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y n
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single j 1)

private theorem contDiff_fderiv_single {k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (j : Fin d) :
    ContDiff ℝ k (fun x ↦ fderiv ℝ f x (Pi.single j 1)) := by
  have h1 : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp h1

/-- Classical spatial Laplacian on `Fin d → ℝ`, defined as the sum of pure second coordinate
derivatives `∑ j, ∂_j (∂_j f)`. -/
noncomputable def boxLaplacian (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1)

/-- Definitional formula for `boxLaplacian`. -/
theorem boxLaplacian_def (f : (Fin d → ℝ) → ℝ) :
    boxLaplacian f = fun x ↦
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) :=
  rfl

/-- Evaluation formula for `boxLaplacian`. -/
@[simp, grind =]
theorem boxLaplacian_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    boxLaplacian f x =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) :=
  rfl

private theorem periodic_boxLaplacian (L : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) :
    ∀ x (n : Fin d → ℤ), boxLaplacian f (fun i ↦ x i + (n i : ℝ) * L) = boxLaplacian f x := by
  intro x n
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfj : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single j 1)) :=
    contDiff_fderiv_single (k := 1) hf j
  exact periodic_fderiv_single L hfj (periodic_fderiv_single L h1 hper j) j x n

private theorem contDiff_boxLaplacian {k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 2 : ℕ) f) : ContDiff ℝ k (boxLaplacian f) := by
  have hfn : boxLaplacian f =
      fun x ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) :=
    rfl
  rw [hfn]
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_fderiv_single (k := k)
    (contDiff_fderiv_single (k := k + 1) (by simpa [Nat.add_assoc] using hf) j) j

private theorem contDiff_iterated_boxLaplacian {k n : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 2 * n : ℕ) f) : ContDiff ℝ k (boxLaplacian^[n] f) := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih (contDiff_boxLaplacian (k := k + 2 * n) ?_)
    convert hf using 2

private theorem periodic_iterated_boxLaplacian (L : ℝ) {n : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (2 * n : ℕ) f)
    (hper : ∀ x (k : Fin d → ℤ), f (fun i ↦ x i + (k i : ℝ) * L) = f x) :
    ∀ x (k : Fin d → ℤ),
      boxLaplacian^[n] f (fun i ↦ x i + (k i : ℝ) * L) = boxLaplacian^[n] f x := by
  induction n generalizing f with
  | zero => exact hper
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ 2 * (n + 1) by omega))
    have h2n : ContDiff ℝ (2 * n : ℕ) (boxLaplacian f) :=
      contDiff_boxLaplacian (k := 2 * n) (by convert hf using 2)
    exact ih h2n (periodic_boxLaplacian L h2 hper)

/-- Spectral diagonalization of the `j`-th spatial partial derivative under `boxFourierIntegral`
for `C^1` `L`-periodic functions on `(0, L)^d`. -/
theorem boxFourierIntegral_partialDeriv {L : ℝ} (hL : 0 < L) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x)
    (j : Fin d) (m : Fin d → ℤ) :
    boxFourierIntegral L (fun x ↦ fderiv ℝ f x (Pi.single j 1)) m =
      Complex.I * (PeriodicBox.freq (fun _ ↦ L) m j : ℂ) * boxFourierIntegral L f m := by
  have hfc : ContDiff ℝ 1 (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hperc : ∀ x (n : Fin d → ℤ),
      ((fun y ↦ (f y : ℂ)) (fun i ↦ x i + (n i : ℝ) * (L - 0))) = (f x : ℂ) := by
    intro x n; simp only [sub_zero]; exact congrArg Complex.ofReal (hper x n)
  have hibp := PeriodicBox.boxFourierCoeff_fderiv_single_of_periodic
    (a := fun _ : Fin d ↦ (0 : ℝ)) (b := fun _ ↦ L) (fun _ ↦ hL) hfc hperc j m
  have hf_eq : (fun x ↦ fderiv ℝ (fun y ↦ (f y : ℂ)) x (Pi.single j 1)) =
      fun x ↦ ((fderiv ℝ f x (Pi.single j 1) : ℝ) : ℂ) := by
    ext x
    have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hf.differentiable one_ne_zero x).hasFDerivAt)
    simpa [Function.comp_def] using DFunLike.congr_fun hfd.fderiv (Pi.single j 1)
  have hsub : (fun _ : Fin d ↦ L - (0 : ℝ)) = fun _ ↦ L := by simp
  rw [hf_eq, hsub] at hibp
  rw [boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff hL,
    boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff hL]
  change (L : ℂ) ^ d * PeriodicBox.boxFourierCoeff (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L)
      (fun x ↦ ((fderiv ℝ f x (Pi.single j 1) : ℝ) : ℂ)) m = _
  have ha0 : (0 : Fin d → ℝ) = fun _ ↦ 0 := rfl
  rw [hibp, ha0]
  ring

/-- Spectral diagonalization of the `α`-th iterated directional partial derivative under
`boxFourierIntegral` for `C^α` `L`-periodic functions on `(0, L)^d`. -/
theorem boxFourierIntegral_iteratedPartial {L : ℝ} (hL : 0 < L) {f : (Fin d → ℝ) → ℝ}
    (α : ℕ) (hf : ContDiff ℝ α f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x)
    (j : Fin d) (m : Fin d → ℤ) :
    boxFourierIntegral L ((fun g x ↦ fderiv ℝ g x (Pi.single j 1))^[α] f) m =
      (Complex.I * (PeriodicBox.freq (fun _ ↦ L) m j : ℂ)) ^ α * boxFourierIntegral L f m := by
  induction α generalizing f with
  | zero => simp
  | succ α ih =>
    rw [Function.iterate_succ_apply]
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 α)
    have hα : ContDiff ℝ α (fun x ↦ fderiv ℝ f x (Pi.single j 1)) :=
      contDiff_fderiv_single (k := α) hf j
    rw [ih hα (periodic_fderiv_single L h1 hper j), boxFourierIntegral_partialDeriv hL h1 hper j m]
    ring

/-- Equivalence between the `α`-fold iterated directional partial derivative and Mathlib's
`iteratedFDeriv` evaluated on the constant direction tuple `fun _ ↦ Pi.single j 1`. -/
theorem iteratedPartial_eq_iteratedFDeriv {f : (Fin d → ℝ) → ℝ} (α : ℕ) (hf : ContDiff ℝ α f)
    (j : Fin d) (x : Fin d → ℝ) :
    (fun g y ↦ fderiv ℝ g y (Pi.single j 1))^[α] f x =
      iteratedFDeriv ℝ α f x (fun _ ↦ Pi.single j 1) := by
  induction α generalizing f x with
  | zero => simp
  | succ α ih =>
    rw [Function.iterate_succ_apply']
    have hα : ContDiff ℝ α f := hf.of_le (by exact_mod_cast Nat.le_succ α)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ α f) x :=
      ((hf.iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + α ≤ α + 1))).differentiable
        one_ne_zero).differentiableAt
    have hfn : (fun g y ↦ fderiv ℝ g y (Pi.single j 1))^[α] f =
        fun y ↦ iteratedFDeriv ℝ α f y (fun _ ↦ Pi.single j 1) :=
      funext fun y ↦ ih hα y
    rw [hfn, hdiff.iteratedFDeriv_succ_apply_left']
    rfl

/-- Spectral diagonalization of the spatial Laplacian under `boxFourierIntegral` for `C^2`
`L`-periodic functions on `(0, L)^d`. -/
theorem boxFourierIntegral_laplacian {L : ℝ} (hL : 0 < L) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (m : Fin d → ℤ) :
    boxFourierIntegral L
        (fun x ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1))
        m =
      -((PeriodicBox.freqSq (fun _ ↦ L) m : ℝ) : ℂ) * boxFourierIntegral L f m := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hint : ∀ j ∈ Finset.univ, IntegrableOn
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1))
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := fun j _ ↦ by
    have hc : Continuous
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1)) :=
      (contDiff_fderiv_single (k := 0) (contDiff_fderiv_single (k := 1) hf j) j).continuous
    exact integrableOn_boxDomain_of_continuous L hc
  rw [boxFourierIntegral_sum L Finset.univ _ hint m]
  have hterm (j : Fin d) :
      boxFourierIntegral L
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1)) m =
        -((PeriodicBox.freq (fun _ ↦ L) m j : ℂ) ^ 2) * boxFourierIntegral L f m := by
    have hfj : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single j 1)) :=
      contDiff_fderiv_single (k := 1) hf j
    rw [boxFourierIntegral_partialDeriv hL hfj (periodic_fderiv_single L h1 hper j) j m,
      boxFourierIntegral_partialDeriv hL h1 hper j m]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, PeriodicBox.freqSq_def,
    Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]

/-- Spectral diagonalization of the `n`-fold iterated Laplacian `boxLaplacian^[n]` under
`boxFourierIntegral` for `C^{2n}` `L`-periodic functions on `(0, L)^d`. -/
theorem boxFourierIntegral_iteratedLaplacian {L : ℝ} (hL : 0 < L) {f : (Fin d → ℝ) → ℝ}
    (n : ℕ) (hf : ContDiff ℝ (2 * n) f)
    (hper : ∀ x (k : Fin d → ℤ), f (fun i ↦ x i + (k i : ℝ) * L) = f x) (m : Fin d → ℤ) :
    boxFourierIntegral L (boxLaplacian^[n] f) m =
      (-((PeriodicBox.freqSq (fun _ ↦ L) m : ℝ) : ℂ)) ^ n * boxFourierIntegral L f m := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ 2 * (n + 1) by omega))
    have h2n : ContDiff ℝ (2 * n : ℕ) (boxLaplacian f) :=
      contDiff_boxLaplacian (k := 2 * n) (hf.of_le (by push_cast; ring_nf; exact le_rfl))
    rw [ih h2n (periodic_boxLaplacian L h2 hper), boxLaplacian_def,
      boxFourierIntegral_laplacian hL h2 hper m]
    ring

end SpatialDerivatives

/-! ### 3. Discrete/Continuous Fourier Normalization and Endpoint Wavenumber Aliasing -/

section DiscreteNormalizationAndAlias

variable {d : ℕ}

/-- Discrete inverse Fourier sum over mode set `S` with `N^{-d}` normalization on `(0, L)^d`. -/
noncomputable def paperDiscreteInvFourier (L : ℝ) (N : ℕ) (S : Finset (Fin d → ℤ))
    (uHat : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ * ∑ m ∈ S, uHat m * PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x

/-- Definitional formula for `paperDiscreteInvFourier`. -/
theorem paperDiscreteInvFourier_def (L : ℝ) (N : ℕ) (S : Finset (Fin d → ℤ))
    (uHat : (Fin d → ℤ) → ℂ) :
    paperDiscreteInvFourier L N S uHat = fun x ↦
      ((N : ℂ) ^ d)⁻¹ * ∑ m ∈ S, uHat m * PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x :=
  rfl

/-- Evaluation formula for `paperDiscreteInvFourier`. -/
@[simp, grind =]
theorem paperDiscreteInvFourier_apply (L : ℝ) (N : ℕ) (S : Finset (Fin d → ℤ))
    (uHat : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) :
    paperDiscreteInvFourier L N S uHat x =
      ((N : ℂ) ^ d)⁻¹ * ∑ m ∈ S, uHat m * PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x :=
  rfl

/-- Applying `paperDiscreteInvFourier` with `S = {0}` to `boxFourierIntegral L (fun _ ↦ 1)` yields
`(L / N)^d`, which differs from `1` whenever `0 < d` and `L ≠ N`. -/
theorem erratum5_ft_ift_const_one_mismatch {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (x : Fin d → ℝ) :
    paperDiscreteInvFourier L N {0} (boxFourierIntegral L (fun _ ↦ 1)) x =
      ((L / N : ℝ) : ℂ) ^ d ∧
    (0 < d → L ≠ (N : ℝ) →
      paperDiscreteInvFourier L N {0} (boxFourierIntegral L (fun _ ↦ 1)) x ≠ 1) := by
  have hvol :
      (volume (PeriodicBox.boxDomain (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L))).toReal = L ^ d := by
    rw [PeriodicBox.volume_boxDomain (fun _ ↦ hL)]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.toReal_ofReal (pow_nonneg hL.le d)
  have hzero : boxFourierIntegral L (fun _ : Fin d → ℝ ↦ (1 : ℝ)) 0 = (L : ℂ) ^ d := by
    rw [boxFourierIntegral_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hvol,
      Complex.ofReal_pow]
  have heq : paperDiscreteInvFourier L N {0} (boxFourierIntegral L (fun _ : Fin d → ℝ ↦ 1)) x =
      ((L / N : ℝ) : ℂ) ^ d := by
    simp only [paperDiscreteInvFourier_apply, Finset.sum_singleton, PeriodicBox.boxChar_zero,
      mul_one, hzero]
    rw [Complex.ofReal_div, div_pow]
    push_cast
    ring
  refine ⟨heq, fun hd hLN ↦ ?_⟩
  rw [heq, ← Complex.ofReal_pow]
  intro h1
  have hr : (L / (N : ℝ)) ^ d = 1 := Complex.ofReal_injective h1
  have hq : L / (N : ℝ) = 1 :=
    (pow_eq_one_iff_of_nonneg (div_nonneg hL.le (Nat.cast_nonneg N)) hd.ne').1 hr
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  exact hLN (by rwa [div_eq_one_iff_eq hN0] at hq)

/-- Concrete 2D parameter witness (`d = 2`, `L = 16π`, `N = 256`) for
`erratum5_ft_ift_const_one_mismatch`. -/
theorem erratum5_ft_ift_const_one_witness_2d (x : Fin 2 → ℝ) :
    paperDiscreteInvFourier (16 * Real.pi) 256 {0}
        (boxFourierIntegral (16 * Real.pi) (fun _ ↦ 1)) x =
      ((16 * Real.pi / 256 : ℝ) : ℂ) ^ 2 ∧
    paperDiscreteInvFourier (16 * Real.pi) 256 {0}
        (boxFourierIntegral (16 * Real.pi) (fun _ ↦ 1)) x ≠ 1 := by
  have hL : 0 < 16 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hN : 0 < (256 : ℕ) := by norm_num
  have hLN : 16 * Real.pi ≠ ((256 : ℕ) : ℝ) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    norm_num
    linarith
  have hm := erratum5_ft_ift_const_one_mismatch hL hN x
  exact ⟨by simpa using hm.1, by simpa using hm.2 (by norm_num) hLN⟩

/-- Concrete 1D parameter witness (`d = 1`, `L = 2π`, `N = 4`) for
`erratum5_ft_ift_const_one_mismatch`. -/
theorem erratum5_ft_ift_const_one_witness_1d (x : Fin 1 → ℝ) :
    paperDiscreteInvFourier (2 * Real.pi) 4 {0}
        (boxFourierIntegral (2 * Real.pi) (fun _ ↦ 1)) x =
      ((2 * Real.pi / 4 : ℝ) : ℂ) ^ 1 ∧
    paperDiscreteInvFourier (2 * Real.pi) 4 {0}
        (boxFourierIntegral (2 * Real.pi) (fun _ ↦ 1)) x ≠ 1 := by
  have hL : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hN : 0 < (4 : ℕ) := by norm_num
  have hLN : 2 * Real.pi ≠ ((4 : ℕ) : ℝ) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    norm_num
    linarith
  have hm := erratum5_ft_ift_const_one_mismatch hL hN x
  exact ⟨by simpa using hm.1, by simpa using hm.2 (by norm_num) hLN⟩

/-- On the uniform grid `x_j = j * L / N`, the `(N + 1)`-st endpoint wavenumber `k_N = 2π N / L`
evaluates to `1` and collides identically with the `0` mode. -/
theorem erratum5_endpoint_wavenumber_alias {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (j : ℤ) :
    Complex.exp
        (Complex.I * (((2 * Real.pi * (N : ℝ) / L) * ((j : ℝ) * L / (N : ℝ)) : ℝ) : ℂ)) =
      1 ∧
    (1 : ℂ) = Complex.exp (Complex.I * (((0 : ℝ) * ((j : ℝ) * L / (N : ℝ)) : ℝ) : ℂ)) := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have harg : (2 * Real.pi * (N : ℝ) / L) * ((j : ℝ) * L / (N : ℝ)) = (j : ℝ) * (2 * Real.pi) := by
    field_simp [hL_ne, hN_ne]
  refine ⟨?_, by simp⟩
  rw [harg]
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

/-- Multi-dimensional `PeriodicBox.boxChar` endpoint-mode collision on the uniform grid: mode
`fun _ ↦ (N : ℤ)` equals the `0` mode at every grid point `x_j = fun i ↦ (j i : ℝ) * L / N`. -/
theorem erratum5_endpoint_boxChar_alias {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (j : Fin d → ℤ) :
    PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ (N : ℤ))
        (fun i ↦ (j i : ℝ) * L / (N : ℝ)) =
      PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) 0 (fun i ↦ (j i : ℝ) * L / (N : ℝ)) := by
  rw [PeriodicBox.boxChar_zero, PeriodicBox.boxChar_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum :
      (∑ i : Fin d, PeriodicBox.freq (fun _ ↦ L - 0) (fun _ ↦ (N : ℤ)) i *
        ((j i : ℝ) * L / (N : ℝ) - 0)) =
      ((∑ i : Fin d, j i : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL' : 0 < L - (0 : ℝ) := by linarith
    rw [PeriodicBox.freq_of_pos hL', sub_zero]
    field_simp [hL.ne', hN_ne]
    push_cast
    ring
  rw [hsum]
  convert Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin d, j i) using 2
  push_cast
  ring

end DiscreteNormalizationAndAlias

/-! ### 4. General Poly-Laplacian PDE Spectral Reduction -/

section PolyLaplacianPDE

variable {d : ℕ}

/-- Linear Fourier symbol `∑_{α=0}^A cL(α) (-k^2)^α` associated with `∑_{α=0}^A cL(α) Δ^α`. -/
def polyLaplacianLinearSymbol (A : ℕ) (cL : ℕ → ℝ) (kSq : ℝ) : ℝ :=
  ∑ α ∈ Finset.range (A + 1), cL α * (-kSq) ^ α

/-- Definitional formula for `polyLaplacianLinearSymbol`. -/
theorem polyLaplacianLinearSymbol_def (A : ℕ) (cL : ℕ → ℝ) :
    polyLaplacianLinearSymbol A cL = fun kSq ↦
      ∑ α ∈ Finset.range (A + 1), cL α * (-kSq) ^ α :=
  rfl

/-- Evaluation formula for `polyLaplacianLinearSymbol`. -/
@[simp, grind =]
theorem polyLaplacianLinearSymbol_apply (A : ℕ) (cL : ℕ → ℝ) (kSq : ℝ) :
    polyLaplacianLinearSymbol A cL kSq = ∑ α ∈ Finset.range (A + 1), cL α * (-kSq) ^ α :=
  rfl

/-- Nonlinear Fourier forcing symbol `∑_{β=0}^B cN(β) (-k^2)^β \hat{f}_β` associated with
`∑_{β=0}^B cN(β) Δ^β (f_β(η))`. -/
def polyLaplacianNonlinearSymbol (B : ℕ) (cN : ℕ → ℝ) (kSq : ℝ) (fHat : ℕ → ℂ) : ℂ :=
  ∑ β ∈ Finset.range (B + 1), (cN β : ℂ) * ((-kSq : ℝ) : ℂ) ^ β * fHat β

/-- Definitional formula for `polyLaplacianNonlinearSymbol`. -/
theorem polyLaplacianNonlinearSymbol_def (B : ℕ) (cN : ℕ → ℝ) (kSq : ℝ) :
    polyLaplacianNonlinearSymbol B cN kSq = fun fHat ↦
      ∑ β ∈ Finset.range (B + 1), (cN β : ℂ) * ((-kSq : ℝ) : ℂ) ^ β * fHat β :=
  rfl

/-- Evaluation formula for `polyLaplacianNonlinearSymbol`. -/
@[simp, grind =]
theorem polyLaplacianNonlinearSymbol_apply (B : ℕ) (cN : ℕ → ℝ) (kSq : ℝ) (fHat : ℕ → ℂ) :
    polyLaplacianNonlinearSymbol B cN kSq fHat =
      ∑ β ∈ Finset.range (B + 1), (cN β : ℂ) * ((-kSq : ℝ) : ℂ) ^ β * fHat β :=
  rfl

/-- When `cL 0 = 0` (conservative linear part), the linear Fourier symbol vanishes at `k^2 = 0`. -/
theorem polyLaplacianLinearSymbol_zero (A : ℕ) {cL : ℕ → ℝ} (hc0 : cL 0 = 0) :
    polyLaplacianLinearSymbol A cL 0 = 0 := by
  rw [polyLaplacianLinearSymbol_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  cases α with
  | zero => simp [hc0]
  | succ α => simp

/-- When `cN 0 = 0` (conservative nonlinear part), the nonlinear Fourier symbol vanishes at
`k^2 = 0`. -/
theorem polyLaplacianNonlinearSymbol_zero (B : ℕ) {cN : ℕ → ℝ} (hc0 : cN 0 = 0) (fHat : ℕ → ℂ) :
    polyLaplacianNonlinearSymbol B cN 0 fHat = 0 := by
  rw [polyLaplacianNonlinearSymbol_apply]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  cases β with
  | zero => simp [hc0]
  | succ β => simp

private theorem hasDerivAt_boxFourierIntegral_of_contDiff_one {L : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 1 (Function.uncurry η))
    (t₀ : ℝ) (m : Fin d → ℤ) :
    HasDerivAt (fun t ↦ boxFourierIntegral L (η t) m)
      (boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t₀) m) t₀ := by
  let D : Set (Fin d → ℝ) := PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)
  let μ : Measure (Fin d → ℝ) := volume.restrict D
  have : IsFiniteMeasure μ := PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ hL)
  let F : ℝ → (Fin d → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (η t x) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  let F' : ℝ → (Fin d → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t) *
      starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  have hderiv_eq (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ η τ x) (fderiv ℝ (Function.uncurry η) (t, x) (1, 0)) t := by
    have h1 := (hη.differentiable one_ne_zero (t, x)).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, (0 : Fin d → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact h1.comp_hasDerivAt t h2
  have hdt_val (t : ℝ) (x : Fin d → ℝ) :
      deriv (fun τ ↦ η τ x) t = fderiv ℝ (Function.uncurry η) (t, x) (1, 0) :=
    (hderiv_eq t x).deriv
  have hcont_dt : Continuous fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun τ ↦ η τ p.2) p.1 := by
    simp_rw [hdt_val]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
      (hη.continuous_fderiv one_ne_zero)
  let K : Set (ℝ × (Fin d → ℝ)) :=
    Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ.pi (fun _ ↦ Set.Icc 0 L)
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_ne : K.Nonempty :=
    ⟨(t₀, 0), ⟨by linarith, by linarith⟩, fun _ _ ↦ ⟨le_rfl, hL.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hcont_dt.norm.continuousOn
  let M : ℝ := ‖deriv (fun τ ↦ η τ p₀.2) p₀.1‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      ((Complex.continuous_ofReal.comp (hη.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))).mul
        (Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ :=
    integrableOn_boxChar_mul L
      (integrableOn_boxDomain_of_continuous L (hη.continuous.comp
        ((continuous_const (y := t₀)).prodMk continuous_id))) m
  have hF'_cont : Continuous (F' t₀) := by
    have h1 : Continuous fun x : Fin d → ℝ ↦ Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t₀) :=
      Complex.continuous_ofReal.comp
        (hcont_dt.comp ((continuous_const (y := t₀)).prodMk continuous_id))
    have h2 : Continuous fun x : Fin d → ℝ ↦
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) :=
      Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m)
    exact h1.mul h2
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := hF'_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain _ _)] with x hx t ht
    have hpt : (t, x) ∈ K := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      refine ⟨⟨by linarith, by linarith⟩, fun j _ ↦ ?_⟩
      exact Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    have hnorm : ‖F' t x‖ = ‖deriv (fun τ ↦ η τ x) t‖ := by
      dsimp only [F']
      rw [norm_mul, Complex.norm_conj, PeriodicBox.norm_boxChar, mul_one]
      exact Complex.norm_real _
    rw [hnorm]
    exact hp₀ hpt
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (F · x) (F' t x) t := by
    refine Eventually.of_forall fun x t _ ↦ ?_
    have hcx : HasDerivAt (fun τ ↦ Complex.ofRealCLM (η τ x))
        (Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hderiv_eq t x).congr_deriv (hdt_val t x).symm)
    exact hcx.mul_const (starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff).2
  dsimp only [boxFourierIntegral]
  exact hmain

/-- Spectral reduction of the general conservative poly-Laplacian PDE to a modal ODE in Fourier
space (`eq:general_model_ft`): if `∂_t η = ∑_{α=0}^A cL α Δ^α η + ∑_{β=0}^B cN β Δ^β (f_β(η))`,
then `d/dt boxFourierIntegral L (η t) m` equals
`polyLaplacianLinearSymbol * boxFourierIntegral L (η t₀) m + polyLaplacianNonlinearSymbol`. -/
theorem polyLaplacian_spectral_ode {L : ℝ} (hL : 0 < L) (A B : ℕ)
    (cL cN : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {η : ℝ → (Fin d → ℝ) → ℝ} {t₀ : ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ContDiff ℝ (2 * max A B) (η t₀))
    (hper : ∀ x (n : Fin d → ℤ), η t₀ (fun i ↦ x i + (n i : ℝ) * L) = η t₀ x)
    (hf_x : ∀ β ≤ B, ContDiff ℝ (2 * β) (f β))
    (hpde : ∀ x : Fin d → ℝ,
      deriv (fun τ ↦ η τ x) t₀ =
        ∑ α ∈ Finset.range (A + 1), cL α * boxLaplacian^[α] (η t₀) x +
        ∑ β ∈ Finset.range (B + 1), cN β * boxLaplacian^[β] (fun y ↦ f β (η t₀ y)) x)
    (m : Fin d → ℤ) :
    HasDerivAt (fun t ↦ boxFourierIntegral L (η t) m)
      ((polyLaplacianLinearSymbol A cL (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
          boxFourierIntegral L (η t₀) m +
        polyLaplacianNonlinearSymbol B cN (PeriodicBox.freqSq (fun _ ↦ L) m)
          (fun β ↦ boxFourierIntegral L (fun x ↦ f β (η t₀ x)) m))
      t₀ := by
  have hderiv := hasDerivAt_boxFourierIntegral_of_contDiff_one hL hη_t t₀ m
  have hfun_eq : (fun x ↦ deriv (fun τ ↦ η τ x) t₀) =
      (fun x ↦ ∑ α ∈ Finset.range (A + 1), cL α * boxLaplacian^[α] (η t₀) x) +
      (fun x ↦ ∑ β ∈ Finset.range (B + 1),
        cN β * boxLaplacian^[β] (fun y ↦ f β (η t₀ y)) x) :=
    funext hpde
  have hL_reg (α : ℕ) (hα : α ∈ Finset.range (A + 1)) : ContDiff ℝ (2 * α) (η t₀) := by
    have hα' : α ≤ A := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα)
    exact hη_x.of_le (by exact_mod_cast (by omega : 2 * α ≤ 2 * max A B))
  have hN_reg (β : ℕ) (hβ : β ∈ Finset.range (B + 1)) :
      ContDiff ℝ (2 * β) (fun y ↦ f β (η t₀ y)) := by
    have hβ' : β ≤ B := Nat.lt_succ_iff.1 (Finset.mem_range.1 hβ)
    have hηβ : ContDiff ℝ (2 * β) (η t₀) :=
      hη_x.of_le (by exact_mod_cast (by omega : 2 * β ≤ 2 * max A B))
    exact (hf_x β hβ').comp hηβ
  have hN_per (β : ℕ) :
      ∀ x (n : Fin d → ℤ), f β (η t₀ (fun i ↦ x i + (n i : ℝ) * L)) = f β (η t₀ x) :=
    fun x n ↦ congrArg (f β) (hper x n)
  have hL_int (α : ℕ) (hα : α ∈ Finset.range (A + 1)) :
      IntegrableOn (fun x ↦ cL α * boxLaplacian^[α] (η t₀) x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_boxDomain_of_continuous L <|
      continuous_const.mul
        (contDiff_iterated_boxLaplacian (k := 0) (by simpa using hL_reg α hα)).continuous
  have hN_int (β : ℕ) (hβ : β ∈ Finset.range (B + 1)) :
      IntegrableOn (fun x ↦ cN β * boxLaplacian^[β] (fun y ↦ f β (η t₀ y)) x)
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_boxDomain_of_continuous L <|
      continuous_const.mul
        (contDiff_iterated_boxLaplacian (k := 0) (by simpa using hN_reg β hβ)).continuous
  have hL_sum_int : IntegrableOn
      (fun x ↦ ∑ α ∈ Finset.range (A + 1), cL α * boxLaplacian^[α] (η t₀) x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_finset_sum (Finset.range (A + 1)) _ hL_int
  have hN_sum_int : IntegrableOn
      (fun x ↦ ∑ β ∈ Finset.range (B + 1), cN β * boxLaplacian^[β] (fun y ↦ f β (η t₀ y)) x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_finset_sum (Finset.range (B + 1)) _ hN_int
  refine hderiv.congr_deriv ?_
  rw [hfun_eq, boxFourierIntegral_add L hL_sum_int hN_sum_int m,
    boxFourierIntegral_sum L (Finset.range (A + 1)) _ hL_int m,
    boxFourierIntegral_sum L (Finset.range (B + 1)) _ hN_int m]
  have hL_eval :
      ∑ α ∈ Finset.range (A + 1),
          boxFourierIntegral L (fun x ↦ cL α * boxLaplacian^[α] (η t₀) x) m =
        (polyLaplacianLinearSymbol A cL (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
          boxFourierIntegral L (η t₀) m := by
    have hterm (α : ℕ) (hα : α ∈ Finset.range (A + 1)) :
        boxFourierIntegral L (fun x ↦ cL α * boxLaplacian^[α] (η t₀) x) m =
          (cL α : ℂ) * (-((PeriodicBox.freqSq (fun _ ↦ L) m : ℝ) : ℂ)) ^ α *
            boxFourierIntegral L (η t₀) m := by
      change boxFourierIntegral L (cL α • boxLaplacian^[α] (η t₀)) m = _
      rw [boxFourierIntegral_smul, boxFourierIntegral_iteratedLaplacian hL α (hL_reg α hα) hper m,
        mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, polyLaplacianLinearSymbol_apply,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
  have hN_eval :
      ∑ β ∈ Finset.range (B + 1),
          boxFourierIntegral L (fun x ↦ cN β * boxLaplacian^[β] (fun y ↦ f β (η t₀ y)) x) m =
        polyLaplacianNonlinearSymbol B cN (PeriodicBox.freqSq (fun _ ↦ L) m)
          (fun β ↦ boxFourierIntegral L (fun x ↦ f β (η t₀ x)) m) := by
    rw [polyLaplacianNonlinearSymbol_apply]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    change boxFourierIntegral L (cN β • boxLaplacian^[β] (fun y ↦ f β (η t₀ y))) m = _
    rw [boxFourierIntegral_smul,
      boxFourierIntegral_iteratedLaplacian hL β (hN_reg β hβ) (hN_per β) m, mul_assoc]
    simp only [Complex.ofReal_neg]
  rw [hL_eval, hN_eval]

/-- Conservative zero-mode invariance: when `cL 0 = 0` and `cN 0 = 0`, the zero-frequency
Fourier integral `boxFourierIntegral L (η t) 0` (the total spatial integral of `η(t, ·)`) is
constant in time along any smooth periodic solution of the poly-Laplacian PDE. -/
theorem polyLaplacian_zeroMode_const {L : ℝ} (hL : 0 < L) (A B : ℕ)
    (cL cN : ℕ → ℝ) (hcL0 : cL 0 = 0) (hcN0 : cN 0 = 0) (f : ℕ → ℝ → ℝ)
    {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ (2 * max A B) (η t))
    (hper : ∀ t x (n : Fin d → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hf_x : ∀ β ≤ B, ContDiff ℝ (2 * β) (f β))
    (hpde : ∀ t (x : Fin d → ℝ),
      deriv (fun τ ↦ η τ x) t =
        ∑ α ∈ Finset.range (A + 1), cL α * boxLaplacian^[α] (η t) x +
        ∑ β ∈ Finset.range (B + 1), cN β * boxLaplacian^[β] (fun y ↦ f β (η t y)) x)
    (t₁ t₂ : ℝ) :
    boxFourierIntegral L (η t₁) 0 = boxFourierIntegral L (η t₂) 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ ↦ boxFourierIntegral L (η τ) 0) 0 t := fun t ↦ by
    have hs := polyLaplacian_spectral_ode hL A B cL cN f hη_t (hη_x t) (hper t) hf_x (hpde t) 0
    rw [PeriodicBox.freqSq_zero, polyLaplacianLinearSymbol_zero A hcL0,
      polyLaplacianNonlinearSymbol_zero B hcN0, Complex.ofReal_zero, zero_mul, add_zero] at hs
    exact hs
  exact is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- Concrete intended-domain non-vacuity witness for `polyLaplacian_spectral_ode`: the 2D heat
mode `η(t, x) = exp(-k₀² t) cos(2π x₀ / L)` (`A = 1`, `cL = ![0, 1]`, `B = 0`, `cN = 0`)
satisfies all hypotheses of `polyLaplacian_spectral_ode` and evolves by `HasDerivAt`. -/
theorem polyLaplacian_heat_mode_witness {L : ℝ} (hL : 0 < L) (m : Fin 2 → ℤ) (t₀ : ℝ) :
    let k₀ : ℝ := 2 * Real.pi / L
    let η : ℝ → (Fin 2 → ℝ) → ℝ := fun t x ↦ Real.exp (-(k₀ ^ 2) * t) * Real.cos (k₀ * x 0)
    let cL : ℕ → ℝ := fun α ↦ if α = 1 then 1 else 0
    HasDerivAt (fun t ↦ boxFourierIntegral L (η t) m)
      ((polyLaplacianLinearSymbol 1 cL (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
        boxFourierIntegral L (η t₀) m)
      t₀ := by
  intro k₀ η cL
  have hη_un : ContDiff ℝ ∞ (Function.uncurry η) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (-(k₀ ^ 2) * p.1)) :=
      (contDiff_const.mul contDiff_fst).exp
    have hproj : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp
        contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.cos (k₀ * p.2 0)) :=
      (contDiff_const.mul hproj).cos
    exact h1.mul h2
  have hη_t : ContDiff ℝ 1 (Function.uncurry η) := hη_un.of_le (by simp)
  have hη_x : ContDiff ℝ (2 * max 1 0) (η t₀) :=
    (hη_un.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hper : ∀ x (n : Fin 2 → ℤ), η t₀ (fun i ↦ x i + (n i : ℝ) * L) = η t₀ x := by
    intro x n
    simp only [η]
    congr 1
    have harg : k₀ * (x 0 + (n 0 : ℝ) * L) = k₀ * x 0 + (n 0 : ℤ) * (2 * Real.pi) := by
      dsimp only [k₀]; field_simp [hL.ne']
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hpde : ∀ x : Fin 2 → ℝ,
      deriv (fun τ ↦ η τ x) t₀ =
        ∑ α ∈ Finset.range 2, cL α * boxLaplacian^[α] (η t₀) x +
        ∑ β ∈ Finset.range 1, (0 : ℝ) * boxLaplacian^[β] (fun y ↦ (0 : ℝ)) x := by
    intro x
    have hdt : HasDerivAt (fun τ ↦ η τ x) (-(k₀ ^ 2) * η t₀ x) t₀ := by
      have h := (((hasDerivAt_id t₀).const_mul (-(k₀ ^ 2))).exp).mul_const
        (Real.cos (k₀ * x 0))
      convert h using 1
      · ext τ; simp [η]
      · simp [η]; ring
    have hlap : boxLaplacian (η t₀) x = -(k₀ ^ 2) * η t₀ x := by
      have hfd1 (j : Fin 2) (y : Fin 2 → ℝ) :
          fderiv ℝ (η t₀) y (Pi.single j 1) =
            if j = 0 then
              -(k₀ * Real.exp (-(k₀ ^ 2) * t₀) * Real.sin (k₀ * y 0))
            else 0 := by
        have hlin : HasFDerivAt (fun z : Fin 2 → ℝ ↦ k₀ * z 0)
            (k₀ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) y :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.const_mul
            k₀
        have hcos := (Real.hasDerivAt_cos (k₀ * y 0)).hasFDerivAt.comp y hlin
        have hηy := hcos.const_mul (Real.exp (-(k₀ ^ 2) * t₀))
        fin_cases j
        · have hval := DFunLike.congr_fun hηy.fderiv (Pi.single (0 : Fin 2) 1)
          dsimp only [Function.comp_def] at hval
          change fderiv ℝ (η t₀) y (Pi.single (0 : Fin 2) 1) =
            if (0 : Fin 2) = 0 then
              -(k₀ * Real.exp (-(k₀ ^ 2) * t₀) * Real.sin (k₀ * y 0))
            else 0
          simp only [η]
          rw [hval]
          simp only [smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, ↓reduceIte]
          ring
        · have hval := DFunLike.congr_fun hηy.fderiv (Pi.single (1 : Fin 2) 1)
          simpa [η] using hval
      have hfd2 (j : Fin 2) :
          fderiv ℝ (fun y ↦ fderiv ℝ (η t₀) y (Pi.single j 1)) x (Pi.single j 1) =
            if j = 0 then -(k₀ ^ 2) * η t₀ x else 0 := by
        simp_rw [hfd1 j]
        fin_cases j
        · change fderiv ℝ (fun y : Fin 2 → ℝ ↦
              -(k₀ * Real.exp (-(k₀ ^ 2) * t₀) * Real.sin (k₀ * y 0))) x (Pi.single 0 1) =
            -(k₀ ^ 2) * η t₀ x
          have hlin : HasFDerivAt (fun z : Fin 2 → ℝ ↦ k₀ * z 0)
              (k₀ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
              0).hasFDerivAt.const_mul k₀
          have hsin := (Real.hasDerivAt_sin (k₀ * x 0)).hasFDerivAt.comp x hlin
          have hneg := hsin.const_mul (-k₀ * Real.exp (-(k₀ ^ 2) * t₀))
          have hval := DFunLike.congr_fun hneg.fderiv (Pi.single 0 1)
          dsimp only [Function.comp_def] at hval
          simp_rw [← neg_mul]
          rw [hval]
          simp only [η, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one]
          ring
        · simp
      rw [boxLaplacian_apply, Fin.sum_univ_two, hfd2 0, hfd2 1]
      simp
    rw [hdt.deriv, Finset.sum_range_succ, Finset.sum_range_one, Function.iterate_one, hlap]
    simp [cL]
  have hs := polyLaplacian_spectral_ode hL 1 0 cL (fun _ ↦ 0) (fun _ _ ↦ 0)
    hη_t hη_x hper (fun _ _ ↦ contDiff_const) hpde m
  simpa [polyLaplacianNonlinearSymbol_apply] using hs

end PolyLaplacianPDE

/-! ### 5. Modal ODE, Integrating Factor, Exact Duhamel Formula, and Matrix Bridge -/

section ModalDuhamel

/-- Classical modal ODE solution predicate `u'(t) = L_op * u(t) + N_op(t)` on `ℝ`. -/
def IsModalODESolution (L_op : ℂ) (N_op : ℝ → ℂ) (u : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (L_op * u t + N_op t) t

/-- Definitional unfolding of `IsModalODESolution`. -/
theorem isModalODESolution_def (L_op : ℂ) (N_op : ℝ → ℂ) (u : ℝ → ℂ) :
    IsModalODESolution L_op N_op u = (∀ t : ℝ, HasDerivAt u (L_op * u t + N_op t) t) :=
  rfl

/-- Characterization of `IsModalODESolution` via pointwise time derivatives. -/
@[simp, grind =]
theorem isModalODESolution_iff {L_op : ℂ} {N_op : ℝ → ℂ} {u : ℝ → ℂ} :
    IsModalODESolution L_op N_op u ↔ ∀ t : ℝ, HasDerivAt u (L_op * u t + N_op t) t :=
  Iff.rfl

private theorem hasDerivAt_cexp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * a)) (a * Complex.exp ((t : ℂ) * a)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * a) a t := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const a
    simpa using h
  exact (Complex.hasDerivAt_exp ((t : ℂ) * a)).scomp t hlin

/-- Integrating-factor derivative identity (`eq:integrating_factor`): differentiating
`s ↦ u s * exp(-s * L_op)` gives `N_op t * exp(-t * L_op)` iff `u'(t) = L_op * u(t) + N_op(t)`. -/
theorem hasDerivAt_integratingFactor_iff (L_op : ℂ) (N_op : ℝ → ℂ) (u : ℝ → ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ u s * Complex.exp (-(s : ℂ) * L_op))
        (N_op t * Complex.exp (-(t : ℂ) * L_op)) t ↔
      HasDerivAt u (L_op * u t + N_op t) t := by
  have hexp_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * L_op))
      ((-L_op) * Complex.exp (-(t : ℂ) * L_op)) t := by
    simpa [neg_mul] using hasDerivAt_cexp_mul (-L_op) t
  have hexp_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * L_op))
      (L_op * Complex.exp ((t : ℂ) * L_op)) t :=
    hasDerivAt_cexp_mul L_op t
  constructor
  · intro hw
    have hprod := hw.mul hexp_pos
    have hu_eq :
        ((fun s : ℝ ↦ u s * Complex.exp (-(s : ℂ) * L_op)) *
          fun s : ℝ ↦ Complex.exp ((s : ℂ) * L_op)) = u := by
      ext s
      dsimp only [Pi.mul_apply]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hu_eq] at hprod
    refine hprod.congr_deriv ?_
    calc
      N_op t * Complex.exp (-(t : ℂ) * L_op) * Complex.exp ((t : ℂ) * L_op) +
          u t * Complex.exp (-(t : ℂ) * L_op) * (L_op * Complex.exp ((t : ℂ) * L_op))
        = N_op t * (Complex.exp (-(t : ℂ) * L_op) * Complex.exp ((t : ℂ) * L_op)) +
            L_op * u t * (Complex.exp (-(t : ℂ) * L_op) * Complex.exp ((t : ℂ) * L_op)) := by
          ring
      _ = L_op * u t + N_op t := by
          rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
          ring
  · intro hu
    refine (hu.mul hexp_neg).congr_deriv ?_
    ring

/-- Analytical solution of the pure linear modal ODE (`N_op = 0`):
`IsModalODESolution L_op 0 u ↔ ∀ t, u t = u 0 * exp(t * L_op)`. -/
theorem pure_linear_modal_solution_iff (L_op : ℂ) (u : ℝ → ℂ) :
    IsModalODESolution L_op 0 u ↔ ∀ t : ℝ, u t = u 0 * Complex.exp ((t : ℂ) * L_op) := by
  constructor
  · intro hu t
    have hconst : ∀ s : ℝ,
        HasDerivAt (fun τ ↦ u τ * Complex.exp (-(τ : ℂ) * L_op)) 0 s := fun s ↦ by
      simpa using (hasDerivAt_integratingFactor_iff L_op 0 u s).2 (hu s)
    have heq := is_const_of_deriv_eq_zero
      (fun s ↦ (hconst s).differentiableAt) (fun s ↦ (hconst s).deriv) t 0
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one] at heq
    calc
      u t = (u t * Complex.exp (-(t : ℂ) * L_op)) * Complex.exp ((t : ℂ) * L_op) := by
            rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = u 0 * Complex.exp ((t : ℂ) * L_op) := by rw [heq]
  · intro hu t
    have hd := (hasDerivAt_cexp_mul L_op t).const_mul (u 0)
    have hd' : HasDerivAt u (u 0 * (L_op * Complex.exp ((t : ℂ) * L_op))) t := by
      convert hd using 1
      exact funext hu
    refine hd'.congr_deriv ?_
    rw [hu t]
    simp only [Pi.zero_apply, add_zero]
    ring

/-- Time-invariance of the integrating-factor product `u t * exp(-t * L_op)` for the pure linear
modal ODE (`N_op = 0`). -/
theorem pure_linear_modal_integratingFactor_const (L_op : ℂ) {u : ℝ → ℂ}
    (hu : IsModalODESolution L_op 0 u) (t : ℝ) :
    u t * Complex.exp (-(t : ℂ) * L_op) = u 0 := by
  rw [(pure_linear_modal_solution_iff L_op u).1 hu t, mul_assoc, ← Complex.exp_add, neg_mul,
    add_neg_cancel, Complex.exp_zero, mul_one]

/-- Exact Duhamel variation-of-constants equivalence (`eq:general_formula`): when `N_op` is
continuous, `IsModalODESolution L_op N_op u` holds iff `u` is continuous and satisfies
`u t = (u t₀ + ∫ τ in 0..(t - t₀), N_op (τ + t₀) * exp(-τ * L_op)) * exp((t - t₀) * L_op)`
for all `t₀, t : ℝ`. -/
theorem isModalODESolution_iff_duhamel (L_op : ℂ) {N_op : ℝ → ℂ} (hN : Continuous N_op)
    (u : ℝ → ℂ) :
    IsModalODESolution L_op N_op u ↔
      (Continuous u ∧ ∀ t₀ t : ℝ,
        u t = (u t₀ + ∫ τ in (0 : ℝ)..(t - t₀),
          N_op (τ + t₀) * Complex.exp (-(τ : ℂ) * L_op)) *
          Complex.exp (((t - t₀ : ℝ) : ℂ) * L_op)) := by
  have hexp_neg_cont : Continuous fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * L_op) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
  constructor
  · intro hu
    refine ⟨Differentiable.continuous fun t ↦ (hu t).differentiableAt, fun t₀ t ↦ ?_⟩
    let F : ℝ → ℂ := fun τ ↦ u (τ + t₀) * Complex.exp (-(τ : ℂ) * L_op)
    let g : ℝ → ℂ := fun τ ↦ N_op (τ + t₀) * Complex.exp (-(τ : ℂ) * L_op)
    have hF_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) (t - t₀), HasDerivAt F (g τ) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun s ↦ u (s + t₀)) (L_op * u (τ + t₀) + N_op (τ + t₀)) τ :=
        (hu (τ + t₀)).comp_add_const τ t₀
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * L_op))
          ((-L_op) * Complex.exp (-(τ : ℂ) * L_op)) τ := by
        simpa [neg_mul] using hasDerivAt_cexp_mul (-L_op) τ
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g]
      ring
    have hg_cont : Continuous g :=
      (hN.comp (continuous_id.add continuous_const)).mul hexp_neg_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.intervalIntegrable 0 (t - t₀))
    have hF0 : F 0 = u t₀ := by simp [F]
    have hF1 : F (t - t₀) = u t * Complex.exp (-((t - t₀ : ℝ) : ℂ) * L_op) := by
      dsimp only [F]
      rw [sub_add_cancel]
    rw [hftc, hF1, hF0, add_sub_cancel, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
      Complex.exp_zero, mul_one]
  · rintro ⟨_, hduh⟩ t
    let g : ℝ → ℂ := fun τ ↦ N_op τ * Complex.exp (-(τ : ℂ) * L_op)
    have hg_cont : Continuous g := hN.mul hexp_neg_cont
    have hu_eq : u = fun s ↦
        (u 0 + ∫ τ in (0 : ℝ)..s, g τ) * Complex.exp ((s : ℂ) * L_op) := by
      ext s
      simpa [g, sub_zero, add_zero] using hduh 0 s
    have hI_deriv : HasDerivAt (fun s ↦ u 0 + ∫ τ in (0 : ℝ)..s, g τ) (g t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add (u 0)
    rw [hu_eq]
    refine (hI_deriv.mul (hasDerivAt_cexp_mul L_op t)).congr_deriv ?_
    have hg_mul : g t * Complex.exp ((t : ℂ) * L_op) = N_op t := by
      dsimp only [g]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    calc
      g t * Complex.exp ((t : ℂ) * L_op) +
          (u 0 + ∫ τ in (0 : ℝ)..t, g τ) * (L_op * Complex.exp ((t : ℂ) * L_op))
        = N_op t + L_op * ((u 0 + ∫ τ in (0 : ℝ)..t, g τ) * Complex.exp ((t : ℂ) * L_op)) := by
          rw [hg_mul]; ring
      _ = L_op * ((u 0 + ∫ τ in (0 : ℝ)..t, g τ) * Complex.exp ((t : ℂ) * L_op)) + N_op t := by
          ring

/-- Global uniqueness of solutions to the modal ODE `u'(t) = L_op * u(t) + N(t, u(t))` when
`N(t, ·)` is uniformly Lipschitz in `u`. -/
theorem modal_duhamel_uniqueness_of_lipschitz {L_op : ℂ} {N : ℝ → ℂ → ℂ} {K : ℝ≥0}
    (hLip : ∀ t : ℝ, LipschitzWith K (N t)) {u v : ℝ → ℂ}
    (hu : IsModalODESolution L_op (fun t ↦ N t (u t)) u)
    (hv : IsModalODESolution L_op (fun t ↦ N t (v t)) v)
    {t₀ : ℝ} (heq : u t₀ = v t₀) :
    u = v := by
  let V : ℝ → ℂ → ℂ := fun t z ↦ L_op * z + N t z
  have hV_lip : ∀ t : ℝ, LipschitzOnWith (‖L_op‖₊ + K) (V t) Set.univ := fun t ↦ by
    refine (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_).lipschitzOnWith
    have hN := (hLip t).dist_le_mul z₁ z₂
    calc
      dist (V t z₁) (V t z₂) = ‖L_op * (z₁ - z₂) + (N t z₁ - N t z₂)‖ := by
          rw [dist_eq_norm]; congr 1; simp only [V]; ring
      _ ≤ ‖L_op * (z₁ - z₂)‖ + ‖N t z₁ - N t z₂‖ := norm_add_le _ _
      _ = ‖L_op‖ * dist z₁ z₂ + dist (N t z₁) (N t z₂) := by
          rw [norm_mul, dist_eq_norm, dist_eq_norm]
      _ ≤ ‖L_op‖ * dist z₁ z₂ + (K : ℝ) * dist z₁ z₂ := by gcongr
      _ = ((‖L_op‖₊ + K : ℝ≥0) : ℝ) * dist z₁ z₂ := by
          push_cast; ring
  exact ODE_solution_unique_univ hV_lip
    (fun t ↦ ⟨hu t, trivial⟩) (fun t ↦ ⟨hv t, trivial⟩) heq

/-- Bridge between scalar real modal ODEs and `NumericalAnalysis.IsSemilinearMatrixODESolution`
on `1 × 1` matrices. -/
theorem modal_to_semilinearMatrixODE_bridge (L_op : ℝ) (N_op : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsModalODESolution (L_op : ℂ) (fun t ↦ (N_op t (u t) : ℂ)) (fun t ↦ (u t : ℂ)) ↔
      NumericalAnalysis.IsSemilinearMatrixODESolution
        (Matrix.of fun _ _ : Fin 1 ↦ L_op) (fun t v _ ↦ N_op t (v 0)) (fun t _ ↦ u t) := by
  rw [isModalODESolution_iff, NumericalAnalysis.isSemilinearMatrixODESolution_iff]
  constructor
  · intro hu t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu t)
    refine hre.congr_deriv ?_
    simp [Matrix.mulVec, dotProduct]
  · intro hu t
    have h0 := (hasDerivAt_pi.1 (hu t)) 0
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h0
    refine hc.congr_deriv ?_
    simp [Matrix.mulVec, dotProduct]

/-- Non-degenerate witness for `isModalODESolution_iff_duhamel`: `u(t) = 1 - exp(-t)` solves
`u'(t) = -u(t) + 1` (`L_op = -1`, `N_op = 1`) and satisfies the exact Duhamel integral formula. -/
theorem modal_duhamel_witness (t₀ t : ℝ) :
    let u : ℝ → ℂ := fun s ↦ 1 - Complex.exp (-(s : ℂ))
    IsModalODESolution (-1 : ℂ) (fun _ ↦ (1 : ℂ)) u ∧
      u t = (u t₀ + ∫ τ in (0 : ℝ)..(t - t₀),
        (1 : ℂ) * Complex.exp (-(τ : ℂ) * (-1 : ℂ))) *
        Complex.exp (((t - t₀ : ℝ) : ℂ) * (-1 : ℂ)) := by
  intro u
  have hsol : IsModalODESolution (-1 : ℂ) (fun _ ↦ (1 : ℂ)) u := fun s ↦ by
    have hce := hasDerivAt_cexp_mul (-1 : ℂ) s
    have hsub : HasDerivAt (fun τ : ℝ ↦ (1 : ℂ) - Complex.exp (-(τ : ℂ)))
        (0 - (-1 : ℂ) * Complex.exp (-(s : ℂ))) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 : ℂ) - Complex.exp ((τ : ℂ) * (-1 : ℂ)))
          (0 - (-1 : ℂ) * Complex.exp ((s : ℂ) * (-1 : ℂ))) s :=
        (hasDerivAt_const s (1 : ℂ)).sub hce
      simpa only [mul_neg, mul_one, neg_mul] using h1
    refine hsub.congr_deriv ?_
    simp only [u]
    ring
  exact ⟨hsol, ((isModalODESolution_iff_duhamel (-1 : ℂ) continuous_const u).1 hsol).2 t₀ t⟩

end ModalDuhamel

end Papers.arxiv_2305_08998
