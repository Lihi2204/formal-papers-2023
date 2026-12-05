module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import PaperLib.Analysis.Distribution.OneDimDistribution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Partial Fourier Transforms and Smooth Calculus on $\mathbb{T}^m \times \mathbb{R}^n$

This module formalizes the foundational carriers, Haar–Lebesgue volume, partial Fourier transforms
on $L^1(\mathbb{T}^m \times \mathbb{R}^n)$, and smooth coordinate partial derivatives on
$\mathbb{T}^m \times \mathbb{R}^n$, where $\mathbb{T}^m = (\mathbb{R} / 2\pi\mathbb{Z})^m$:

1. **Canonical carriers, quotient projection, and product Haar–Lebesgue volume**:
   `Torus m` (`Fin m → AddCircle (2 * Real.pi)`), `Euclid n` (`EuclideanSpace ℝ (Fin n)`),
   the $2\pi\mathbb{Z}^m$-periodic open quotient projection `torusMk : (Fin m → ℝ) → Torus m`,
   the identity `volume (univ : Set (Torus m)) = (2π)^m`, and cube/interval integral bridges
   identifying $\int_{\mathbb{T}^m} g(t)\,dt$ with $\int_{[0, 2\pi]^m} g([s])\,ds$.
2. **Fourier characters and partial Fourier transforms on $L^1(\mathbb{T}^m \times \mathbb{R}^n)$**:
   `torusChar`, `euclidChar`, `partialFourierRn`, `partialFourierTorus`, and `mixedPartialFourier`,
   their Fubini composition and cube-integral identities, slice integrability of
   $\widehat{f}(\cdot, \xi) \in L^1(\mathbb{T}^m)$ and
   $\widehat{f}(k, \cdot) \in L^1(\mathbb{R}^n)$,
   continuity and $L^\infty$ boundedness of $\widehat{\widehat{f}}(k, \cdot)$ together with a
   concrete counterexample showing $\widehat{\widehat{f}}(k, \cdot) \notin L^1(\mathbb{R}^n)$ in
   general for $f \in L^1(\mathbb{T}^1 \times \mathbb{R})$, and the $L^1$ norm bounds.
3. **Smoothness and coordinate partial derivatives**:
   `IsSmoothTorusEuclid` (with manifold bridge `contMDiff_iff_isSmoothTorusEuclid_one`), intrinsic
   coordinate partial derivatives `pderivT`, `pderivX`, and `partialDerivTorusEuclid`, multi-index
   lengths `multiIndexLen`, Euclidean monomials `euclidMonomial`, and directional derivative bounds.

## Main declarations

* `Papers.«arxiv-2306.15578».Torus`, `Papers.«arxiv-2306.15578».Euclid`,
  `Papers.«arxiv-2306.15578».torusMk`
* `Papers.«arxiv-2306.15578».torusChar`, `Papers.«arxiv-2306.15578».euclidChar`,
  `Papers.«arxiv-2306.15578».partialFourierRn`, `Papers.«arxiv-2306.15578».partialFourierTorus`,
  `Papers.«arxiv-2306.15578».mixedPartialFourier`,
  `Papers.«arxiv-2306.15578».not_integrable_mixedPartialFourier_expIndicator`
* `Papers.«arxiv-2306.15578».IsSmoothTorusEuclid`, `Papers.«arxiv-2306.15578».pderivT`,
  `Papers.«arxiv-2306.15578».pderivX`, `Papers.«arxiv-2306.15578».partialDerivTorusEuclid`,
  `Papers.«arxiv-2306.15578».multiIndexLen`, `Papers.«arxiv-2306.15578».euclidMonomial`

## Source correspondence

* Section 2, lines 107–131 of `main_atual.tex`:
  * Partial Fourier transforms and $L^1$ properties (lines 109–130):
    `partialFourierRn`, `partialFourierTorus`, `mixedPartialFourier`,
    `integrable_partialFourierRn_torus`, `integrable_partialFourierTorus_euclid`,
    `continuous_mixedPartialFourier`, `memLp_top_mixedPartialFourier`,
    `norm_partialFourierRn_le`, `norm_partialFourierTorus_le`, `norm_mixedPartialFourier_le`.

### Notes on source conventions

* In `arXiv:2306.15578` (`main_atual.tex`, line 123), for
  $f \in L^1(\mathbb{T}^m \times \mathbb{R}^n)$ the text states
  $\widehat{\widehat{f}}(k, \cdot) \in L^1(\mathbb{R}^n)$ for every $k \in \mathbb{Z}^m$.
  While $\widehat{f}(\cdot, \xi) \in L^1(\mathbb{T}^m)$ and
  $\widehat{f}(k, \cdot) \in L^1(\mathbb{R}^n)$ hold by Fubini's theorem, the mixed transform
  $\widehat{\widehat{f}}(k, \cdot)$ is in general only continuous and bounded
  ($L^\infty(\mathbb{R}^n)$), not $L^1(\mathbb{R}^n)$: see
  `not_integrable_mixedPartialFourier_expIndicator` for the explicit counterexample
  $f(t, x) = \mathbf{1}_{(0, \infty)}(x) e^{-x}$ on $\mathbb{T}^1 \times \mathbb{R}$, where
  $\widehat{\widehat{f}}(0, \xi) = (1 + i\xi)^{-1} \notin L^1(\mathbb{R})$.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold NNReal Real

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The $m$-dimensional torus $\mathbb{T}^m = (\mathbb{R} / 2\pi\mathbb{Z})^m$. -/
abbrev Torus (m : ℕ) : Type := Fin m → AddCircle (2 * Real.pi)

/-- The $n$-dimensional Euclidean space $\mathbb{R}^n$ with standard $L^2$ inner product and
norm. -/
abbrev Euclid (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical $2\pi\mathbb{Z}^m$-periodic quotient projection `(Fin m → ℝ) → Torus m`. -/
@[expose] def torusMk {m : ℕ} (t : Fin m → ℝ) : Torus m :=
  fun i ↦ (t i : AddCircle (2 * Real.pi))

theorem torusMk_def {m : ℕ} (t : Fin m → ℝ) :
    torusMk t = fun i ↦ (t i : AddCircle (2 * Real.pi)) := rfl

@[simp, grind =]
theorem torusMk_apply {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    torusMk t i = (t i : AddCircle (2 * Real.pi)) := rfl

@[simp]
theorem torusMk_zero (m : ℕ) : torusMk (0 : Fin m → ℝ) = 0 := by ext i; simp

@[simp]
theorem torusMk_add {m : ℕ} (s t : Fin m → ℝ) :
    torusMk (s + t) = torusMk s + torusMk t := by ext i; simp [QuotientAddGroup.mk_add]

@[continuity, fun_prop]
theorem continuous_torusMk {m : ℕ} : Continuous (torusMk (m := m)) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply i)

@[fun_prop]
theorem measurable_torusMk {m : ℕ} : Measurable (torusMk (m := m)) :=
  continuous_torusMk.measurable

theorem surjective_torusMk {m : ℕ} : Function.Surjective (torusMk (m := m)) := fun z ↦
  ⟨fun i ↦ (z i).out, by ext i; simp⟩

theorem isOpenQuotientMap_torusMk {m : ℕ} : IsOpenQuotientMap (torusMk (m := m)) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

private theorem coe_int_mul_two_pi_eq_zero (k : ℤ) :
    ((k : ℝ) * (2 * Real.pi) : AddCircle (2 * Real.pi)) = 0 := by
  rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]

theorem torusMk_add_int_mul_two_pi {m : ℕ} (t : Fin m → ℝ) (k : Fin m → ℤ) :
    torusMk (t + fun i ↦ (k i : ℝ) * (2 * Real.pi)) = torusMk t := by
  ext i; simp only [torusMk_apply, Pi.add_apply]
  rw [QuotientAddGroup.mk_add, coe_int_mul_two_pi_eq_zero (k i), add_zero]

theorem torusMk_eq_torusMk_iff {m : ℕ} {t₁ t₂ : Fin m → ℝ} :
    torusMk t₁ = torusMk t₂ ↔ ∀ i : Fin m, ∃ k : ℤ, t₁ i - t₂ i = (k : ℝ) * (2 * Real.pi) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : ((t₁ i - t₂ i : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact congr_fun h i
    rw [AddCircle.coe_eq_zero_iff] at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
  · ext i; obtain ⟨k, hk⟩ := h i
    rw [torusMk_apply, torusMk_apply, show t₁ i = t₂ i + (k : ℝ) * (2 * Real.pi) by linarith,
      QuotientAddGroup.mk_add, coe_int_mul_two_pi_eq_zero k, add_zero]

theorem torusMk_update_add {m : ℕ} (τ : Fin m → ℝ) (i : Fin m) (s : ℝ) :
    Function.update (torusMk τ) i (torusMk τ i + (s : AddCircle (2 * Real.pi))) =
      torusMk (Function.update τ i (τ i + s)) := by
  ext j; by_cases hj : j = i
  · subst hj; simp [QuotientAddGroup.mk_add]
  · simp [Function.update_of_ne hj]

/-- The fundamental closed cube $[0, 2\pi]^m \subset \mathbb{R}^m$. -/
@[expose] def torusCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) (2 * Real.pi)

theorem torusCube_def (m : ℕ) :
    torusCube m = Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := rfl

/-- The fundamental half-open cube $(0, 2\pi]^m \subset \mathbb{R}^m$. -/
@[expose] def torusCubeIoc (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)

theorem isCompact_torusCube (m : ℕ) : IsCompact (torusCube m) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem exists_mem_torusCube {m : ℕ} (t : Torus m) :
    ∃ τ ∈ torusCube m, torusMk τ = t := by
  let e := AddCircle.equivIoc (2 * Real.pi) 0
  refine ⟨fun i ↦ (e (t i)).1, fun i _ ↦ ?_, ?_⟩
  · have hmem : (e (t i)).1 ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) := (e (t i)).2
    exact ⟨hmem.1.le, by linarith [hmem.2]⟩
  · ext i; exact e.symm_apply_apply (t i)

@[scoped simp]
theorem volume_torus_univ (m : ℕ) :
    volume (Set.univ : Set (Torus m)) = ENNReal.ofReal ((2 * Real.pi) ^ m) := by
  rw [volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ, ENNReal.ofReal_pow Real.two_pi_pos.le]

@[scoped simp]
theorem volume_real_torus_univ (m : ℕ) :
    volume.real (Set.univ : Set (Torus m)) = (2 * Real.pi) ^ m := by
  rw [measureReal_def, volume_torus_univ, ENNReal.toReal_ofReal (by positivity)]

theorem measurePreserving_torusMk_torusCubeIoc (m : ℕ) :
    MeasurePreserving (torusMk (m := m)) (volume.restrict (torusCubeIoc m)) volume := by
  have h1 : ∀ _ : Fin m, MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) volume := fun _ ↦ by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * Real.pi) 0
  have hpi := MeasureTheory.measurePreserving_pi _ _ h1
  have hvol : Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) =
      (volume : Measure (Fin m → ℝ)).restrict (torusCubeIoc m) := by
    rw [volume_pi, torusCubeIoc, ← Measure.restrict_pi_pi]
  rw [← hvol, volume_pi]; exact hpi

private noncomputable def measurableEquivTorusCubeIocAux (m : ℕ) :
    Torus m ≃ᵐ {s : Fin m → ℝ // ∀ i : Fin m, s i ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi)} :=
  (MeasurableEquiv.piCongrRight fun _ ↦
    AddCircle.measurableEquivIoc (2 * Real.pi) 0).trans MeasurableEquiv.subtypePiEquivPi.symm

attribute [local instance] Measure.Subtype.measureSpace in
private theorem integral_torus_eq_setIntegral_torusCubeIoc {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Torus m → E) :
    ∫ t : Torus m, g t = ∫ s in torusCubeIoc m, g (torusMk s) := by
  let S : Set (Fin m → ℝ) := {s | ∀ i : Fin m, s i ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi)}
  have hS_eq : S = torusCubeIoc m := by ext s; simp [S, torusCubeIoc]
  have hm : MeasurableSet S := hS_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have h1 := integral_map_equiv (μ := (volume : Measure S))
    (measurableEquivTorusCubeIocAux m).symm g
  have hfun : ((measurableEquivTorusCubeIocAux m).symm : S → Torus m) =
      torusMk ∘ Subtype.val := rfl
  have hmap : Measure.map ((measurableEquivTorusCubeIocAux m).symm) (volume : Measure S) =
      volume := by
    rw [hfun, ← Measure.map_map measurable_torusMk measurable_subtype_coe]
    have hsub : Measure.map (Subtype.val : S → Fin m → ℝ) (volume : Measure S) =
        volume.restrict (torusCubeIoc m) := by
      rw [← hS_eq]; exact map_comap_subtype_coe hm volume
    exact (congr_arg (Measure.map torusMk) hsub).trans
      (measurePreserving_torusMk_torusCubeIoc m).map_eq
  rw [hmap] at h1
  rw [h1, ← hS_eq, ← integral_subtype hm]
  rfl

private theorem ae_eq_torusCubeIoc_torusCube (m : ℕ) :
    (torusCubeIoc m : Set (Fin m → ℝ)) =ᵐ[volume] torusCube m := by
  have hsub : torusCubeIoc m ⊆ torusCube m := fun x hx i hi ↦ Set.Ioc_subset_Icc_self (hx i hi)
  have hvol_ioc : volume (torusCubeIoc m) = ENNReal.ofReal ((2 * Real.pi) ^ m) := by
    rw [torusCubeIoc, volume_pi_pi]; simp [Real.volume_Ioc, Real.two_pi_pos.le, ENNReal.ofReal_pow]
  have hvol_icc : volume (torusCube m) = ENNReal.ofReal ((2 * Real.pi) ^ m) := by
    rw [torusCube, volume_pi_pi]; simp [Real.volume_Icc, Real.two_pi_pos.le, ENNReal.ofReal_pow]
  exact MeasureTheory.ae_eq_of_subset_of_measure_ge hsub (by rw [hvol_ioc, hvol_icc])
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet
    (by rw [hvol_icc]; exact ENNReal.ofReal_ne_top)

/-- Integral over `Torus m` equals the integral of the lift over `[0, 2π]^m`. -/
theorem integral_torus_eq_setIntegral_torusCube {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Torus m → E) :
    ∫ t : Torus m, g t = ∫ s in torusCube m, g (torusMk s) := by
  rw [integral_torus_eq_setIntegral_torusCubeIoc,
    setIntegral_congr_set (ae_eq_torusCubeIoc_torusCube m)]

/-! ### Section 2: Fourier characters and partial Fourier transforms on `Torus m × Euclid n` -/

/-- Fourier character $e^{i k \cdot t}$ on `Torus m` for $k \in \mathbb{Z}^m$. -/
@[expose] def torusChar {m : ℕ} (k : Fin m → ℤ) (t : Torus m) : ℂ :=
  ∏ j : Fin m, fourier (k j) (t j)

theorem torusChar_def {m : ℕ} (k : Fin m → ℤ) (t : Torus m) :
    torusChar k t = ∏ j : Fin m, fourier (k j) (t j) := rfl

@[simp, grind =]
theorem torusChar_torusMk {m : ℕ} (k : Fin m → ℤ) (s : Fin m → ℝ) :
    torusChar k (torusMk s) = Complex.exp (Complex.I * ∑ j : Fin m, (k j : ℂ) * (s j : ℂ)) := by
  rw [torusChar_def]
  have hterm : ∀ j : Fin m, fourier (k j) (s j : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * ((k j : ℂ) * (s j : ℂ))) := fun j ↦ by
    rw [fourier_coe_apply]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast; field_simp [hpi]
  simp_rw [torusMk_apply, hterm, ← Complex.exp_sum, Finset.mul_sum]

@[simp]
theorem torusChar_zero_left {m : ℕ} (t : Torus m) : torusChar (0 : Fin m → ℤ) t = 1 := by
  simp [torusChar_def]

@[simp]
theorem torusChar_zero_right {m : ℕ} (k : Fin m → ℤ) : torusChar k (0 : Torus m) = 1 := by
  simp [torusChar_def]

theorem torusChar_add_freq {m : ℕ} (k₁ k₂ : Fin m → ℤ) (t : Torus m) :
    torusChar (k₁ + k₂) t = torusChar k₁ t * torusChar k₂ t := by
  simp only [torusChar_def, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

theorem torusChar_neg_freq {m : ℕ} (k : Fin m → ℤ) (t : Torus m) :
    torusChar (-k) t = conj (torusChar k t) := by
  simp only [torusChar_def, Pi.neg_apply, fourier_neg, map_prod]

@[simp]
theorem norm_torusChar {m : ℕ} (k : Fin m → ℤ) (t : Torus m) : ‖torusChar k t‖ = 1 := by
  rw [torusChar_def, norm_prod]; simp [fourier_apply, Circle.norm_coe]

@[continuity, fun_prop]
theorem continuous_torusChar {m : ℕ} (k : Fin m → ℤ) : Continuous (torusChar k) := by
  unfold torusChar; fun_prop

theorem integral_torusChar {m : ℕ} (k : Fin m → ℤ) :
    ∫ t : Torus m, torusChar k t = if k = 0 then (2 * Real.pi : ℂ) ^ m else 0 := by
  classical
  unfold torusChar
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hfactor : ∀ j : Fin m, ∫ u : AddCircle (2 * Real.pi), fourier (k j) u =
      if k j = 0 then (2 * Real.pi : ℂ) else 0 := fun j ↦ by
    have hc := congr_fun (fourierCoeff_const (T := 2 * Real.pi) (1 : ℂ)) (-k j)
    rw [fourierCoeff, AddCircle.integral_haarAddCircle] at hc
    simp only [neg_neg, smul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    by_cases hkj : k j = 0
    · simp only [hkj, ↓reduceIte, neg_zero, Pi.single_eq_same] at hc ⊢
      exact (inv_mul_eq_iff_eq_mul₀ h2pi).mp hc |>.trans (mul_one _)
    · simp only [hkj, ↓reduceIte, Pi.single_eq_of_ne (neg_ne_zero.mpr hkj)] at hc ⊢
      exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero h2pi)
  simp_rw [hfactor]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ j : Fin m, k j ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Fourier character $e^{i \langle x, \xi \rangle}$ on `Euclid n`. -/
@[expose] def euclidChar {n : ℕ} (ξ x : Euclid n) : ℂ :=
  Complex.exp (Complex.I * (@inner ℝ (Euclid n) _ x ξ : ℂ))

theorem euclidChar_def {n : ℕ} (ξ x : Euclid n) :
    euclidChar ξ x = Complex.exp (Complex.I * (@inner ℝ (Euclid n) _ x ξ : ℂ)) := rfl

theorem euclidChar_apply_sum {n : ℕ} (ξ x : Euclid n) :
    euclidChar ξ x = Complex.exp (Complex.I * ∑ j : Fin n, (x j : ℂ) * (ξ j : ℂ)) := by
  rw [euclidChar_def, PiLp.inner_apply]; congr 2; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

@[simp]
theorem euclidChar_zero_left {n : ℕ} (x : Euclid n) : euclidChar 0 x = 1 := by simp [euclidChar]

@[simp]
theorem euclidChar_zero_right {n : ℕ} (ξ : Euclid n) : euclidChar ξ 0 = 1 := by simp [euclidChar]

theorem euclidChar_neg_left {n : ℕ} (ξ x : Euclid n) :
    euclidChar (-ξ) x = Complex.exp (-Complex.I * (@inner ℝ (Euclid n) _ x ξ : ℂ)) := by
  rw [euclidChar_def, inner_neg_right, Complex.ofReal_neg]; congr 1; ring

theorem euclidChar_symm {n : ℕ} (ξ x : Euclid n) : euclidChar ξ x = euclidChar x ξ := by
  rw [euclidChar_def, euclidChar_def, real_inner_comm]

@[simp]
theorem norm_euclidChar {n : ℕ} (ξ x : Euclid n) : ‖euclidChar ξ x‖ = 1 := by
  rw [euclidChar_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

@[continuity, fun_prop]
theorem continuous_euclidChar_pair {n : ℕ} :
    Continuous (fun p : Euclid n × Euclid n ↦ euclidChar p.1 p.2) :=
  Complex.continuous_exp.comp <|
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst))

@[continuity, fun_prop]
theorem continuous_euclidChar {n : ℕ} (ξ : Euclid n) : Continuous (euclidChar ξ) :=
  continuous_euclidChar_pair.comp (continuous_const.prodMk continuous_id)

@[continuity, fun_prop]
theorem continuous_euclidChar_left {n : ℕ} (x : Euclid n) :
    Continuous (fun ξ : Euclid n ↦ euclidChar ξ x) :=
  continuous_euclidChar_pair.comp (continuous_id.prodMk continuous_const)

theorem torusChar_neg_mul_euclidChar_neg_torusMk {m n : ℕ} (k : Fin m → ℤ)
    (s : Fin m → ℝ) (ξ x : Euclid n) :
    torusChar (-k) (torusMk s) * euclidChar (-ξ) x =
      Complex.exp (-Complex.I *
        ((∑ j : Fin m, (k j : ℝ) * s j : ℝ) + (@inner ℝ (Euclid n) _ x ξ : ℝ))) := by
  rw [torusChar_torusMk, euclidChar_neg_left, ← Complex.exp_add]; congr 1; push_cast
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring

/-- Partial Fourier transform in the Euclidean variable:
$\mathcal{F}_{\mathbb{R}^n}(f)(t, \xi) = \int_{\mathbb{R}^n} f(t, x) e^{-i x \cdot \xi}\,dx$. -/
@[expose] def partialFourierRn {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (t : Torus m) (ξ : Euclid n) : ℂ :=
  ∫ x : Euclid n, f (t, x) * euclidChar (-ξ) x

theorem partialFourierRn_def {m n : ℕ} (f : Torus m × Euclid n → ℂ) (t : Torus m)
    (ξ : Euclid n) :
    partialFourierRn f t ξ = ∫ x : Euclid n, f (t, x) * euclidChar (-ξ) x := rfl

/-- Partial Fourier transform in the torus variable:
$\mathcal{F}_{\mathbb{T}^m}(f)(k, x) =
(2\pi)^{-m} \int_{\mathbb{T}^m} f(t, x) e^{-i k \cdot t}\,dt$. -/
@[expose] def partialFourierTorus {m n : ℕ} (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ)
    (x : Euclid n) : ℂ :=
  ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t : Torus m, f (t, x) * torusChar (-k) t

theorem partialFourierTorus_def {m n : ℕ} (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ)
    (x : Euclid n) :
    partialFourierTorus f k x =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t : Torus m, f (t, x) * torusChar (-k) t := rfl

theorem partialFourierTorus_eq_setIntegral_torusCube {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (k : Fin m → ℤ) (x : Euclid n) :
    partialFourierTorus f k x =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ *
        ∫ s in torusCube m,
          f (torusMk s, x) * Complex.exp (-Complex.I * ∑ j : Fin m, (k j : ℂ) * (s j : ℂ)) := by
  rw [partialFourierTorus_def, integral_torus_eq_setIntegral_torusCube]; congr 2; ext s
  rw [torusChar_torusMk]; congr 2
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring

/-- Mixed partial Fourier transform:
$\widehat{\widehat{f}}(k, \xi) = (2\pi)^{-m} \int_{\mathbb{T}^m} \int_{\mathbb{R}^n}
f(t, x) e^{-i(k \cdot t + x \cdot \xi)}\,dx\,dt$. -/
@[expose] def mixedPartialFourier {m n : ℕ} (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ)
    (ξ : Euclid n) : ℂ :=
  ((2 * Real.pi : ℂ) ^ m)⁻¹ *
    ∫ t : Torus m, ∫ x : Euclid n, f (t, x) * (torusChar (-k) t * euclidChar (-ξ) x)

theorem mixedPartialFourier_def {m n : ℕ} (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ)
    (ξ : Euclid n) :
    mixedPartialFourier f k ξ =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ *
        ∫ t : Torus m, ∫ x : Euclid n, f (t, x) * (torusChar (-k) t * euclidChar (-ξ) x) := rfl

theorem mixedPartialFourier_eq_partialFourierTorus_partialFourierRn {m n : ℕ}
    (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ) (ξ : Euclid n) :
    mixedPartialFourier f k ξ =
      partialFourierTorus (fun p ↦ partialFourierRn f p.1 p.2) k ξ := by
  rw [mixedPartialFourier_def, partialFourierTorus_def]; congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [partialFourierRn_def, ← integral_mul_const]; congr 1; ext x; ring

theorem mixedPartialFourier_eq_setIntegral_torusCube {m n : ℕ}
    (f : Torus m × Euclid n → ℂ) (k : Fin m → ℤ) (ξ : Euclid n) :
    mixedPartialFourier f k ξ =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ *
        ∫ s in torusCube m, ∫ x : Euclid n,
          f (torusMk s, x) *
            Complex.exp (-Complex.I *
              ((∑ j : Fin m, (k j : ℝ) * s j : ℝ) + (@inner ℝ (Euclid n) _ x ξ : ℝ))) := by
  rw [mixedPartialFourier_def, integral_torus_eq_setIntegral_torusCube]; congr 1
  refine setIntegral_congr_fun (isCompact_torusCube m).measurableSet fun s _ ↦ ?_
  congr 1; ext x; rw [torusChar_neg_mul_euclidChar_neg_torusMk]

theorem mixedPartialFourier_eq_integral_prod {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (k : Fin m → ℤ) (ξ : Euclid n) :
    mixedPartialFourier f k ξ =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ *
        ∫ p : Torus m × Euclid n, f p * (torusChar (-k) p.1 * euclidChar (-ξ) p.2) := by
  have hint : Integrable (fun p : Torus m × Euclid n ↦
      f p * (torusChar (-k) p.1 * euclidChar (-ξ) p.2)) :=
    hf.mul_bdd (c := 1) (((continuous_torusChar (-k)).comp continuous_fst |>.mul
      ((continuous_euclidChar (-ξ)).comp continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp)
  rw [mixedPartialFourier_def, Measure.volume_eq_prod (Torus m) (Euclid n),
    ← MeasureTheory.integral_prod _ hint]

theorem mixedPartialFourier_eq_integral_partialFourierTorus {m n : ℕ}
    {f : Torus m × Euclid n → ℂ} (hf : Integrable f) (k : Fin m → ℤ) (ξ : Euclid n) :
    mixedPartialFourier f k ξ =
      ∫ x : Euclid n, partialFourierTorus f k x * euclidChar (-ξ) x := by
  have hint : Integrable (fun p : Torus m × Euclid n ↦
      f p * (torusChar (-k) p.1 * euclidChar (-ξ) p.2)) :=
    hf.mul_bdd (c := 1) (((continuous_torusChar (-k)).comp continuous_fst |>.mul
      ((continuous_euclidChar (-ξ)).comp continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp)
  rw [mixedPartialFourier_eq_integral_prod hf, Measure.volume_eq_prod (Torus m) (Euclid n),
    MeasureTheory.integral_prod_symm _ hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [partialFourierTorus_def, mul_assoc, ← integral_mul_const]; congr 2; ext t; ring

theorem norm_partialFourierRn_le {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (t : Torus m) (ξ : Euclid n) :
    ‖partialFourierRn f t ξ‖ ≤ ∫ x : Euclid n, ‖f (t, x)‖ := by
  rw [partialFourierRn_def]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_mul, norm_euclidChar, mul_one])

theorem norm_partialFourierTorus_le {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (k : Fin m → ℤ) (x : Euclid n) :
    ‖partialFourierTorus f k x‖ ≤ ((2 * Real.pi) ^ m)⁻¹ * ∫ t : Torus m, ‖f (t, x)‖ := by
  rw [partialFourierTorus_def, norm_mul, norm_inv, norm_pow, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [norm_mul, norm_torusChar, mul_one])

theorem norm_mixedPartialFourier_le {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (k : Fin m → ℤ) (ξ : Euclid n) :
    ‖mixedPartialFourier f k ξ‖ ≤
      ((2 * Real.pi) ^ m)⁻¹ * ∫ p : Torus m × Euclid n, ‖f p‖ := by
  rw [mixedPartialFourier_eq_integral_prod hf, norm_mul, norm_inv, norm_pow,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [norm_mul, norm_mul, norm_torusChar, norm_euclidChar, mul_one, mul_one])

theorem ae_integrable_euclid_slice {m n : ℕ} {f : Torus m × Euclid n → ℂ} (hf : Integrable f) :
    ∀ᵐ t : Torus m, Integrable (fun x : Euclid n ↦ f (t, x)) := hf.prod_right_ae

theorem ae_integrable_torus_slice {m n : ℕ} {f : Torus m × Euclid n → ℂ} (hf : Integrable f) :
    ∀ᵐ x : Euclid n, Integrable (fun t : Torus m ↦ f (t, x)) := hf.prod_left_ae

theorem integrable_partialFourierRn_torus {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (ξ : Euclid n) :
    Integrable (fun t : Torus m ↦ partialFourierRn f t ξ) :=
  (hf.mul_bdd (c := 1) ((continuous_euclidChar (-ξ)).comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simp)).integral_prod_left

theorem integrable_partialFourierTorus_euclid {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (k : Fin m → ℤ) :
    Integrable (fun x : Euclid n ↦ partialFourierTorus f k x) :=
  (hf.mul_bdd (c := 1) ((continuous_torusChar (-k)).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simp)).integral_prod_right.const_mul (((2 * Real.pi : ℂ) ^ m)⁻¹)

theorem continuous_mixedPartialFourier {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (k : Fin m → ℤ) :
    Continuous (fun ξ : Euclid n ↦ mixedPartialFourier f k ξ) := by
  rw [funext (mixedPartialFourier_eq_integral_prod hf k)]
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated ?_ ?_ hf.norm ?_)
  · intro ξ
    exact hf.aestronglyMeasurable.mul
      (((continuous_torusChar (-k)).comp continuous_fst |>.mul
        ((continuous_euclidChar (-ξ)).comp continuous_snd)).aestronglyMeasurable)
  · intro ξ
    exact ae_of_all _ fun p ↦ by
      rw [norm_mul, norm_mul, norm_torusChar, norm_euclidChar, mul_one, mul_one]
  · exact ae_of_all _ fun p ↦ continuous_const.mul
      (continuous_const.mul ((continuous_euclidChar_left p.2).comp continuous_neg))

theorem memLp_top_mixedPartialFourier {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : Integrable f) (k : Fin m → ℤ) :
    MemLp (fun ξ : Euclid n ↦ mixedPartialFourier f k ξ) ⊤ volume :=
  memLp_top_of_bound (continuous_mixedPartialFourier hf k).aestronglyMeasurable
    (((2 * Real.pi) ^ m)⁻¹ * ∫ p : Torus m × Euclid n, ‖f p‖)
    (ae_of_all _ (norm_mixedPartialFourier_le hf k))

/-- Explicit $L^1$ test function $f(t, x) = \mathbf{1}_{(0, \infty)}(x_0) e^{-x_0}$ on
$\mathbb{T}^1 \times \mathbb{R}$ witnessing
$\widehat{\widehat{f}}(0, \cdot) \notin L^1(\mathbb{R})$. -/
@[expose] def expIndicatorTorusEuclid (p : Torus 1 × Euclid 1) : ℂ :=
  if 0 < p.2 0 then (Real.exp (-p.2 0) : ℂ) else 0

theorem integrable_expIndicatorTorusEuclid : Integrable expIndicatorTorusEuclid := by
  let g : Euclid 1 → ℂ := fun x ↦ if 0 < x 0 then (Real.exp (-x 0) : ℂ) else 0
  have hg_real : Integrable (fun r : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun u ↦ (Real.exp (-u) : ℂ)) r) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact Complex.ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi (0 : ℝ))
  have hg : Integrable g volume := by
    have hcomp := (EuclideanSpace.finOneEquivReal_measurePreserving.integrable_comp_emb
      EuclideanSpace.finOneEquivReal.toHomeomorph.measurableEmbedding).mpr hg_real
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, g, EuclideanSpace.finOneEquivReal_apply]
    by_cases hx : 0 < x 0 <;> simp [hx]
  rw [Measure.volume_eq_prod (Torus 1) (Euclid 1)]
  refine ((integrable_const (1 : ℂ)).mul_prod hg).congr (ae_of_all _ fun p ↦ ?_)
  simp [expIndicatorTorusEuclid, g]

theorem mixedPartialFourier_expIndicatorTorusEuclid_zero (ξ : Euclid 1) :
    mixedPartialFourier expIndicatorTorusEuclid 0 ξ = (1 + Complex.I * (ξ 0 : ℂ))⁻¹ := by
  rw [mixedPartialFourier_def]
  have hinner : ∀ t : Torus 1,
      ∫ x : Euclid 1, expIndicatorTorusEuclid (t, x) * (torusChar (-0) t * euclidChar (-ξ) x) =
        (1 + Complex.I * (ξ 0 : ℂ))⁻¹ := fun t ↦ by
    simp only [neg_zero, torusChar_zero_left, one_mul]
    have heq := EuclideanSpace.finOneEquivReal.symm.measurePreserving.integral_comp
      EuclideanSpace.finOneEquivReal.symm.toHomeomorph.measurableEmbedding
      (fun x : Euclid 1 ↦ expIndicatorTorusEuclid (t, x) * euclidChar (-ξ) x)
    rw [← heq]
    have hfun : (fun r : ℝ ↦ expIndicatorTorusEuclid (t, EuclideanSpace.finOneEquivReal.symm r) *
        euclidChar (-ξ) (EuclideanSpace.finOneEquivReal.symm r)) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun r : ℝ ↦ Complex.exp ((-(1 + Complex.I * (ξ 0 : ℂ))) * (r : ℂ))) := by
      ext r
      have hcoord : (EuclideanSpace.finOneEquivReal.symm r : Euclid 1) 0 = r := by simp
      by_cases hr : 0 < r
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr)]
        dsimp only [expIndicatorTorusEuclid]
        rw [hcoord, ite_eq_left_iff.mpr fun h ↦ (h hr).elim, euclidChar_apply_sum,
          Fin.sum_univ_one, hcoord]
        have hneg : (((-ξ) : Euclid 1) 0 : ℂ) = -(ξ 0 : ℂ) := by simp
        rw [hneg, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
        congr 1; ring
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr)]
        dsimp only [expIndicatorTorusEuclid]
        rw [hcoord, ite_eq_right_iff.mpr fun h ↦ (hr h).elim, zero_mul]
    rw [hfun, integral_indicator measurableSet_Ioi]
    have hre : (-(1 + Complex.I * (ξ 0 : ℂ))).re < 0 := by simp
    rw [integral_exp_mul_complex_Ioi hre 0]
    have hne : (1 : ℂ) + Complex.I * (ξ 0 : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hne]
  simp_rw [hinner, integral_const, volume_real_torus_univ, pow_one, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-- Counterexample to $\widehat{\widehat{f}}(k, \cdot) \in L^1(\mathbb{R}^n)$:
`expIndicatorTorusEuclid` lies in $L^1(\mathbb{T}^1 \times \mathbb{R})$, yet its mixed partial
Fourier transform at $k = 0$ is not integrable on $\mathbb{R}$. -/
theorem not_integrable_mixedPartialFourier_expIndicator :
    Integrable expIndicatorTorusEuclid ∧
      ¬ Integrable (fun ξ : Euclid 1 ↦ mixedPartialFourier expIndicatorTorusEuclid 0 ξ) := by
  refine ⟨integrable_expIndicatorTorusEuclid, fun hint ↦ ?_⟩
  have hint_norm : Integrable (fun ξ : Euclid 1 ↦ ‖(1 + Complex.I * (ξ 0 : ℂ))⁻¹‖) volume := by
    simpa only [mixedPartialFourier_expIndicatorTorusEuclid_zero] using hint.norm
  have hint_real : Integrable (fun r : ℝ ↦ ‖(1 + Complex.I * (r : ℂ))⁻¹‖) volume := by
    have := (EuclideanSpace.finOneEquivReal.symm.measurePreserving.integrable_comp_emb
      EuclideanSpace.finOneEquivReal.symm.toHomeomorph.measurableEmbedding).mpr hint_norm
    simpa [Function.comp_def] using this
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioi 1) volume := by
    refine (hint_real.integrableOn (s := Set.Ioi 1)).const_mul 2 |>.mono'
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.rpow_neg_one, norm_inv]
    have hnorm_le : ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ ≤ 2 * r := by
      calc ‖(1 : ℂ) + Complex.I * (r : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (r : ℂ)‖ := norm_add_le _ _
        _ = 1 + r := by simp [abs_of_pos hr0]
        _ ≤ 2 * r := by linarith [show 1 < r from hr]
    have hpos : 0 < ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ :=
      norm_pos_iff.mpr fun h0 ↦ by have := congr_arg Complex.re h0; simp at this
    rw [show 2 * ‖(1 : ℂ) + Complex.I * (r : ℂ)‖⁻¹ = 2 / ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ from
      (div_eq_mul_inv _ _).symm, inv_eq_one_div]
    exact (div_le_div_iff₀ hr0 hpos).mpr (by linarith)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) hint_rpow

/-! ### Section 3: Smoothness, coordinate partial derivatives, and `TorusEuclidSchwartz` -/

/-- Periodic lift of $f : \mathbb{T}^m \times \mathbb{R}^n \to \mathbb{C}$ to
$\mathbb{R}^m \times \mathbb{R}^n$. -/
@[expose] def liftTorusEuclid {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (p : (Fin m → ℝ) × Euclid n) : ℂ := f (torusMk p.1, p.2)

@[simp, grind =]
theorem liftTorusEuclid_apply {m n : ℕ} (f : Torus m × Euclid n → ℂ)
    (τ : Fin m → ℝ) (x : Euclid n) :
    liftTorusEuclid f (τ, x) = f (torusMk τ, x) := rfl

/-- Smoothness (`C^∞`) on `Torus m × Euclid n` via `ContDiff ℝ ∞` of `liftTorusEuclid`. -/
@[expose] def IsSmoothTorusEuclid {m n : ℕ} (f : Torus m × Euclid n → ℂ) : Prop :=
  ContDiff ℝ ∞ (liftTorusEuclid f)

theorem isSmoothTorusEuclid_def {m n : ℕ} (f : Torus m × Euclid n → ℂ) :
    IsSmoothTorusEuclid f ↔ ContDiff ℝ ∞ (liftTorusEuclid f) := Iff.rfl

@[simp, grind =]
theorem isSmoothTorusEuclid_iff {m n : ℕ} {f : Torus m × Euclid n → ℂ} :
    IsSmoothTorusEuclid f ↔
      ContDiff ℝ ∞ (fun p : (Fin m → ℝ) × Euclid n ↦ f (torusMk p.1, p.2)) := Iff.rfl

theorem IsSmoothTorusEuclid.continuous {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) : Continuous f :=
  ((isOpenQuotientMap_torusMk.prodMap IsOpenQuotientMap.id).isQuotientMap).continuous_iff.mpr
    (ContDiff.continuous hf)

theorem IsSmoothTorusEuclid.zero {m n : ℕ} :
    IsSmoothTorusEuclid (0 : Torus m × Euclid n → ℂ) := contDiff_const

theorem IsSmoothTorusEuclid.add {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid (f + g) := ContDiff.add hf hg

theorem IsSmoothTorusEuclid.sub {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid (f - g) := ContDiff.sub hf hg

theorem IsSmoothTorusEuclid.neg {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) : IsSmoothTorusEuclid (-f) := ContDiff.neg hf

theorem IsSmoothTorusEuclid.mul {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid (f * g) := ContDiff.mul hf hg

theorem IsSmoothTorusEuclid.smul {m n : ℕ} {f : Torus m × Euclid n → ℂ} (c : ℂ)
    (hf : IsSmoothTorusEuclid f) : IsSmoothTorusEuclid (c • f) := ContDiff.const_smul c hf

/-- Manifold bridge on $\mathbb{T}^1 \times \mathbb{R}$: `IsSmoothTorusEuclid f` is equivalent to
manifold smoothness `ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Euclid 1)) 𝓘(ℝ, ℂ) ∞`. -/
theorem contMDiff_iff_isSmoothTorusEuclid_one (f : Torus 1 × Euclid 1 → ℂ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Euclid 1)) 𝓘(ℝ, ℂ) ∞
        (fun q : AddCircle (2 * Real.pi) × Euclid 1 ↦ f (fun _ ↦ q.1, q.2)) ↔
      IsSmoothTorusEuclid f := by
  let π₁ : ℝ × Euclid 1 → AddCircle (2 * Real.pi) × Euclid 1 :=
    Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) id
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × Euclid 1) (𝓘(ℝ).prod 𝓘(ℝ, Euclid 1)) ∞ π₁ := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorph.prodMap (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞)
      (Diffeomorph.refl 𝓘(ℝ, Euclid 1) (Euclid 1) ∞).isLocalDiffeomorph
  have hsurj : Function.Surjective π₁ :=
    QuotientAddGroup.mk_surjective.prodMap Function.surjective_id
  rw [← hloc.contMDiff_comp_iff hsurj le_rfl, contMDiff_iff_contDiff]
  let e : ((Fin 1 → ℝ) × Euclid 1) ≃L[ℝ] (ℝ × Euclid 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Euclid 1))
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · have hcomp : liftTorusEuclid f =
        ((fun q : AddCircle (2 * Real.pi) × Euclid 1 ↦ f (fun _ ↦ q.1, q.2)) ∘ π₁) ∘ ⇑e := by
      ext ⟨τ, x⟩
      have hτ : (fun _ : Fin 1 ↦ (τ 0 : AddCircle (2 * Real.pi))) = torusMk τ := by
        ext i; fin_cases i; rfl
      simpa [liftTorusEuclid, π₁, e] using congr_arg (fun z ↦ f (z, x)) hτ.symm
    rw [isSmoothTorusEuclid_def, hcomp]; exact h.comp e.contDiff
  · have hcomp : ((fun q : AddCircle (2 * Real.pi) × Euclid 1 ↦ f (fun _ ↦ q.1, q.2)) ∘ π₁) =
        liftTorusEuclid f ∘ ⇑e.symm := by ext ⟨r, x⟩; rfl
    rw [hcomp]; exact ContDiff.comp hf e.symm.contDiff

/-- Smoothness (`C^∞`) on `Torus m` via `ContDiff ℝ ∞` of the periodic lift. -/
@[expose] def IsSmoothTorus {m : ℕ} (φ : Torus m → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun s : Fin m → ℝ ↦ φ (torusMk s))

@[simp, grind =]
theorem isSmoothTorus_iff {m : ℕ} {φ : Torus m → ℂ} :
    IsSmoothTorus φ ↔ ContDiff ℝ ∞ (fun s : Fin m → ℝ ↦ φ (torusMk s)) := Iff.rfl

theorem IsSmoothTorus.continuous {m : ℕ} {φ : Torus m → ℂ} (hφ : IsSmoothTorus φ) :
    Continuous φ :=
  isOpenQuotientMap_torusMk.isQuotientMap.continuous_iff.mpr (ContDiff.continuous hφ)

theorem isSmoothTorus_torusChar {m : ℕ} (k : Fin m → ℤ) : IsSmoothTorus (torusChar k) := by
  rw [isSmoothTorus_iff, funext (torusChar_torusMk k)]
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) j))

/-- The $i$-th standard basis direction in the torus covering space
$\mathbb{R}^m \times \mathbb{R}^n$. -/
@[expose] def torusCoverBasis {m n : ℕ} (i : Fin m) : (Fin m → ℝ) × Euclid n := (Pi.single i 1, 0)

/-- The $j$-th standard basis direction in the Euclidean factor of
$\mathbb{R}^m \times \mathbb{R}^n$. -/
@[expose] def euclidCoverBasis {m n : ℕ} (j : Fin n) : (Fin m → ℝ) × Euclid n :=
  (0, EuclideanSpace.single j 1)

theorem torusCoverBasis_def {m n : ℕ} (i : Fin m) :
    torusCoverBasis (m := m) (n := n) i = (Pi.single i 1, 0) := rfl

theorem euclidCoverBasis_def {m n : ℕ} (j : Fin n) :
    euclidCoverBasis (m := m) (n := n) j = (0, EuclideanSpace.single j 1) := rfl

/-- Intrinsic torus partial derivative $\partial_{t_i} g$ on `Torus m × Euclid n`. -/
@[expose] def pderivT {m n : ℕ} (i : Fin m) (g : Torus m × Euclid n → ℂ)
    (p : Torus m × Euclid n) : ℂ :=
  deriv (fun s : ℝ ↦ g (Function.update p.1 i (p.1 i + (s : AddCircle (2 * Real.pi))), p.2)) 0

theorem pderivT_def {m n : ℕ} (i : Fin m) (g : Torus m × Euclid n → ℂ)
    (p : Torus m × Euclid n) :
    pderivT i g p =
      deriv (fun s : ℝ ↦
        g (Function.update p.1 i (p.1 i + (s : AddCircle (2 * Real.pi))), p.2)) 0 := rfl

/-- Intrinsic Euclidean partial derivative $\partial_{x_j} g$ on `Torus m × Euclid n`. -/
@[expose] def pderivX {m n : ℕ} (j : Fin n) (g : Torus m × Euclid n → ℂ)
    (p : Torus m × Euclid n) : ℂ :=
  deriv (fun s : ℝ ↦ g (p.1, p.2 + s • EuclideanSpace.single j 1)) 0

theorem pderivX_def {m n : ℕ} (j : Fin n) (g : Torus m × Euclid n → ℂ)
    (p : Torus m × Euclid n) :
    pderivX j g p = deriv (fun s : ℝ ↦ g (p.1, p.2 + s • EuclideanSpace.single j 1)) 0 := rfl

theorem liftTorusEuclid_pderivT_eq_fderiv {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (i : Fin m) (p : (Fin m → ℝ) × Euclid n) :
    liftTorusEuclid (pderivT i g) p = fderiv ℝ (liftTorusEuclid g) p (torusCoverBasis i) := by
  rcases p with ⟨τ, x⟩; rw [liftTorusEuclid_apply, pderivT_def]
  have hcurve : (fun s : ℝ ↦
      g (Function.update (torusMk τ) i (torusMk τ i + (s : AddCircle (2 * Real.pi))), x)) =
      fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • torusCoverBasis i) := by
    ext s; rw [torusMk_update_add]
    have hpt : ((τ, x) + s • torusCoverBasis (n := n) i) = (Function.update τ i (τ i + s), x) := by
      refine Prod.ext (funext fun k ↦ ?_) (by simp [torusCoverBasis])
      by_cases hk : k = i
      · subst hk; simp [torusCoverBasis]
      · simp [torusCoverBasis, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
    rw [hpt, liftTorusEuclid_apply]
  rw [hcurve]
  have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x))
      ((τ, x) + (0 : ℝ) • torusCoverBasis (n := n) i) := by
    simpa using ((ContDiff.differentiable hg (by simp)) (τ, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • torusCoverBasis (n := n) i)
      (torusCoverBasis i) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (torusCoverBasis (n := n) i)).const_add (τ, x)
  exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv

theorem liftTorusEuclid_pderivX_eq_fderiv {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (j : Fin n) (p : (Fin m → ℝ) × Euclid n) :
    liftTorusEuclid (pderivX j g) p = fderiv ℝ (liftTorusEuclid g) p (euclidCoverBasis j) := by
  rcases p with ⟨τ, x⟩; rw [liftTorusEuclid_apply, pderivX_def]
  have hcurve : (fun s : ℝ ↦ g (torusMk τ, x + s • EuclideanSpace.single j 1)) =
      fun s : ℝ ↦ liftTorusEuclid g ((τ, x) + s • euclidCoverBasis j) := by
    ext s
    have hpt : ((τ, x) + s • euclidCoverBasis (m := m) j) =
        (τ, x + s • EuclideanSpace.single j 1) := by simp [euclidCoverBasis]
    rw [hpt, liftTorusEuclid_apply]
  rw [hcurve]
  have h1 : HasFDerivAt (liftTorusEuclid g) (fderiv ℝ (liftTorusEuclid g) (τ, x))
      ((τ, x) + (0 : ℝ) • euclidCoverBasis (m := m) j) := by
    simpa using ((ContDiff.differentiable hg (by simp)) (τ, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ (τ, x) + s • euclidCoverBasis (m := m) j)
      (euclidCoverBasis j) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (euclidCoverBasis (m := m) j)).const_add (τ, x)
  exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv

theorem IsSmoothTorusEuclid.pderivT {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (i : Fin m) : IsSmoothTorusEuclid (pderivT i g) := by
  rw [isSmoothTorusEuclid_def, funext (liftTorusEuclid_pderivT_eq_fderiv hg i)]
  exact (ContDiff.fderiv_right hg le_rfl).clm_apply contDiff_const

theorem IsSmoothTorusEuclid.pderivX {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (j : Fin n) : IsSmoothTorusEuclid (pderivX j g) := by
  rw [isSmoothTorusEuclid_def, funext (liftTorusEuclid_pderivX_eq_fderiv hg j)]
  exact (ContDiff.fderiv_right hg le_rfl).clm_apply contDiff_const

@[simp]
theorem pderivT_zero {m n : ℕ} (i : Fin m) :
    pderivT i (0 : Torus m × Euclid n → ℂ) = 0 := by ext p; simp [pderivT_def]

@[simp]
theorem pderivX_zero {m n : ℕ} (j : Fin n) :
    pderivX j (0 : Torus m × Euclid n → ℂ) = 0 := by ext p; simp [pderivX_def]

@[simp]
theorem pderivT_neg {m n : ℕ} (f : Torus m × Euclid n → ℂ) (i : Fin m) :
    pderivT i (-f) = -pderivT i f := by ext p; simp [pderivT_def]

@[simp]
theorem pderivX_neg {m n : ℕ} (f : Torus m × Euclid n → ℂ) (j : Fin n) :
    pderivX j (-f) = -pderivX j f := by ext p; simp [pderivX_def]

/-- Direction list in $\mathbb{R}^m \times \mathbb{R}^n$ corresponding to torus multi-index
$\alpha$. -/
@[expose] def coverDirListT {m n : ℕ} (α : Fin m → ℕ) : List ((Fin m → ℝ) × Euclid n) :=
  (List.finRange m).flatMap fun i ↦ List.replicate (α i) (torusCoverBasis i)

/-- Direction list in $\mathbb{R}^m \times \mathbb{R}^n$ corresponding to Euclidean multi-index
$\beta$. -/
@[expose] def coverDirListX {m n : ℕ} (β : Fin n → ℕ) : List ((Fin m → ℝ) × Euclid n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (β j) (euclidCoverBasis j)

/-- Combined direction list in $\mathbb{R}^m \times \mathbb{R}^n$ corresponding to
$(\alpha, \beta)$. -/
@[expose] def coverDirList {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) :
    List ((Fin m → ℝ) × Euclid n) :=
  coverDirListT α ++ coverDirListX β

theorem coverDirListT_def {m n : ℕ} (α : Fin m → ℕ) :
    coverDirListT (m := m) (n := n) α =
      (List.finRange m).flatMap fun i ↦ List.replicate (α i) (torusCoverBasis i) := rfl

theorem coverDirListX_def {m n : ℕ} (β : Fin n → ℕ) :
    coverDirListX (m := m) (n := n) β =
      (List.finRange n).flatMap fun j ↦ List.replicate (β j) (euclidCoverBasis j) := rfl

theorem coverDirList_def {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) :
    coverDirList (m := m) (n := n) α β = coverDirListT α ++ coverDirListX β := rfl

/-- Iterated torus partial derivative $\partial_t^\alpha g$ on `Torus m × Euclid n`. -/
@[expose] def partialDerivTorus {m n : ℕ} (α : Fin m → ℕ) (g : Torus m × Euclid n → ℂ) :
    Torus m × Euclid n → ℂ :=
  (List.finRange m).foldr (fun i h ↦ (pderivT i)^[α i] h) g

/-- Iterated Euclidean partial derivative $\partial_x^\beta g$ on `Torus m × Euclid n`. -/
@[expose] def partialDerivEuclid {m n : ℕ} (β : Fin n → ℕ) (g : Torus m × Euclid n → ℂ) :
    Torus m × Euclid n → ℂ :=
  (List.finRange n).foldr (fun j h ↦ (pderivX j)^[β j] h) g

/-- Mixed multi-index partial derivative $\partial_t^\alpha \partial_x^\beta g$ on
`Torus m × Euclid n`. -/
@[expose] def partialDerivTorusEuclid {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (g : Torus m × Euclid n → ℂ) : Torus m × Euclid n → ℂ :=
  partialDerivTorus α (partialDerivEuclid β g)

theorem partialDerivTorusEuclid_def {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (g : Torus m × Euclid n → ℂ) :
    partialDerivTorusEuclid α β g = partialDerivTorus α (partialDerivEuclid β g) := rfl

private theorem iterate_pderivT_eq_iteratedFDerivAlong {m n : ℕ} (i : Fin m) (r : ℕ)
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid ((pderivT i)^[r] g) ∧
      liftTorusEuclid ((pderivT i)^[r] g) =
        TauCeti.iteratedFDerivAlong ℝ (List.replicate r (torusCoverBasis i))
          (liftTorusEuclid g) := by
  induction r with
  | zero => exact ⟨hg, by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.pderivT i, funext fun p ↦ by
      rw [liftTorusEuclid_pderivT_eq_fderiv ih.1 i p, ih.2, List.replicate_succ,
        TauCeti.iteratedFDerivAlong_cons_apply]⟩

private theorem iterate_pderivX_eq_iteratedFDerivAlong {m n : ℕ} (j : Fin n) (r : ℕ)
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid ((pderivX j)^[r] g) ∧
      liftTorusEuclid ((pderivX j)^[r] g) =
        TauCeti.iteratedFDerivAlong ℝ (List.replicate r (euclidCoverBasis j))
          (liftTorusEuclid g) := by
  induction r with
  | zero => exact ⟨hg, by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.pderivX j, funext fun p ↦ by
      rw [liftTorusEuclid_pderivX_eq_fderiv ih.1 j p, ih.2, List.replicate_succ,
        TauCeti.iteratedFDerivAlong_cons_apply]⟩

private theorem foldr_pderivT_eq_iteratedFDerivAlong {m n : ℕ} (l : List (Fin m))
    (α : Fin m → ℕ) {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid (l.foldr (fun i h ↦ (pderivT i)^[α i] h) g) ∧
      liftTorusEuclid (l.foldr (fun i h ↦ (pderivT i)^[α i] h) g) =
        TauCeti.iteratedFDerivAlong ℝ
          (l.flatMap fun i ↦ List.replicate (α i) (torusCoverBasis i))
          (liftTorusEuclid g) := by
  induction l with
  | nil => exact ⟨hg, by simp⟩
  | cons i ls ih =>
    have hstep := iterate_pderivT_eq_iteratedFDerivAlong i (α i) ih.1
    refine ⟨hstep.1, ?_⟩
    simp only [List.foldr_cons, List.flatMap_cons, TauCeti.iteratedFDerivAlong_append]
    rw [hstep.2, ih.2]

private theorem foldr_pderivX_eq_iteratedFDerivAlong {m n : ℕ} (l : List (Fin n))
    (β : Fin n → ℕ) {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g) :
    IsSmoothTorusEuclid (l.foldr (fun j h ↦ (pderivX j)^[β j] h) g) ∧
      liftTorusEuclid (l.foldr (fun j h ↦ (pderivX j)^[β j] h) g) =
        TauCeti.iteratedFDerivAlong ℝ
          (l.flatMap fun j ↦ List.replicate (β j) (euclidCoverBasis j))
          (liftTorusEuclid g) := by
  induction l with
  | nil => exact ⟨hg, by simp⟩
  | cons j ls ih =>
    have hstep := iterate_pderivX_eq_iteratedFDerivAlong j (β j) ih.1
    refine ⟨hstep.1, ?_⟩
    simp only [List.foldr_cons, List.flatMap_cons, TauCeti.iteratedFDerivAlong_append]
    rw [hstep.2, ih.2]

theorem IsSmoothTorusEuclid.partialDerivTorusEuclid {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    IsSmoothTorusEuclid (partialDerivTorusEuclid α β g) :=
  (foldr_pderivT_eq_iteratedFDerivAlong (List.finRange m) α
    (foldr_pderivX_eq_iteratedFDerivAlong (List.finRange n) β hg).1).1

theorem liftTorusEuclid_partialDerivTorusEuclid {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    liftTorusEuclid (partialDerivTorusEuclid α β g) =
      TauCeti.iteratedFDerivAlong ℝ (coverDirList α β) (liftTorusEuclid g) := by
  have hx := foldr_pderivX_eq_iteratedFDerivAlong (List.finRange n) β hg
  have ht := foldr_pderivT_eq_iteratedFDerivAlong (List.finRange m) α hx.1
  change liftTorusEuclid ((List.finRange m).foldr (fun i h ↦ (pderivT i)^[α i] h)
    ((List.finRange n).foldr (fun j h ↦ (pderivX j)^[β j] h) g)) = _
  rw [ht.2, hx.2, ← TauCeti.iteratedFDerivAlong_append]; rfl

@[simp, grind =]
theorem partialDerivTorusEuclid_zero_zero {m n : ℕ} (g : Torus m × Euclid n → ℂ) :
    partialDerivTorusEuclid 0 0 g = g := by
  have hT : ∀ (l : List (Fin m)) (h : Torus m × Euclid n → ℂ),
      l.foldr (fun i q ↦ (pderivT i)^[(0 : Fin m → ℕ) i] q) h = h := fun l h ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply, ih]
  have hX : ∀ (l : List (Fin n)) (h : Torus m × Euclid n → ℂ),
      l.foldr (fun j q ↦ (pderivX j)^[(0 : Fin n → ℕ) j] q) h = h := fun l h ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, Pi.zero_apply, Function.iterate_zero_apply, ih]
  change (List.finRange m).foldr _ ((List.finRange n).foldr _ g) = g
  rw [hX, hT]

@[simp]
theorem partialDerivTorusEuclid_zero_fun {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) :
    partialDerivTorusEuclid α β (0 : Torus m × Euclid n → ℂ) = 0 := by
  have hzeroT : ∀ (i : Fin m) (r : ℕ),
      (pderivT i)^[r] (0 : Torus m × Euclid n → ℂ) = 0 := fun i r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, pderivT_zero]
  have hzeroX : ∀ (j : Fin n) (r : ℕ),
      (pderivX j)^[r] (0 : Torus m × Euclid n → ℂ) = 0 := fun j r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, pderivX_zero]
  have hT : ∀ l : List (Fin m),
      l.foldr (fun i q ↦ (pderivT i)^[α i] q) (0 : Torus m × Euclid n → ℂ) = 0 := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, ih, hzeroT]
  have hX : ∀ l : List (Fin n),
      l.foldr (fun j q ↦ (pderivX j)^[β j] q) (0 : Torus m × Euclid n → ℂ) = 0 := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, ih, hzeroX]
  change (List.finRange m).foldr _ ((List.finRange n).foldr _ 0) = 0
  rw [hX, hT]

@[simp]
theorem partialDerivTorusEuclid_neg {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (g : Torus m × Euclid n → ℂ) :
    partialDerivTorusEuclid α β (-g) = -partialDerivTorusEuclid α β g := by
  have hnegT : ∀ (i : Fin m) (r : ℕ) (h : Torus m × Euclid n → ℂ),
      (pderivT i)^[r] (-h) = -(pderivT i)^[r] h := fun i r h ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderivT_neg]
  have hnegX : ∀ (j : Fin n) (r : ℕ) (h : Torus m × Euclid n → ℂ),
      (pderivX j)^[r] (-h) = -(pderivX j)^[r] h := fun j r h ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderivX_neg]
  have hT : ∀ (l : List (Fin m)) (h : Torus m × Euclid n → ℂ),
      l.foldr (fun i q ↦ (pderivT i)^[α i] q) (-h) =
        -l.foldr (fun i q ↦ (pderivT i)^[α i] q) h := fun l h ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih, hnegT]
  have hX : ∀ (l : List (Fin n)) (h : Torus m × Euclid n → ℂ),
      l.foldr (fun j q ↦ (pderivX j)^[β j] q) (-h) =
        -l.foldr (fun j q ↦ (pderivX j)^[β j] q) h := fun l h ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.foldr_cons, List.foldr_cons, ih, hnegX]
  change (List.finRange m).foldr _ ((List.finRange n).foldr _ (-g)) = _
  rw [hX, hT]; rfl

theorem partialDerivTorusEuclid_add {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    partialDerivTorusEuclid α β (f + g) =
      partialDerivTorusEuclid α β f + partialDerivTorusEuclid α β g := by
  ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have h1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid (hf.add hg) α β) (τ, x)
  have hf1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hf α β) (τ, x)
  have hg1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg α β) (τ, x)
  rw [liftTorusEuclid_apply] at h1 hf1 hg1
  have hadd : liftTorusEuclid (f + g) = liftTorusEuclid f + liftTorusEuclid g := rfl
  rw [h1, hadd, TauCeti.iteratedFDerivAlong_add hf hg _ (by simp), Pi.add_apply, ← hf1, ← hg1]
  rfl

theorem partialDerivTorusEuclid_sub {m n : ℕ} {f g : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    partialDerivTorusEuclid α β (f - g) =
      partialDerivTorusEuclid α β f - partialDerivTorusEuclid α β g := by
  rw [sub_eq_add_neg, partialDerivTorusEuclid_add hf hg.neg, partialDerivTorusEuclid_neg,
    ← sub_eq_add_neg]

theorem partialDerivTorusEuclid_smul {m n : ℕ} {f : Torus m × Euclid n → ℂ}
    (hf : IsSmoothTorusEuclid f) (c : ℂ) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    partialDerivTorusEuclid α β (c • f) = c • partialDerivTorusEuclid α β f := by
  ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have h1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid (hf.smul c) α β) (τ, x)
  have hf1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hf α β) (τ, x)
  rw [liftTorusEuclid_apply] at h1 hf1
  have hsmul : liftTorusEuclid (c • f) = c • liftTorusEuclid f := rfl
  rw [h1, hsmul, TauCeti.iteratedFDerivAlong_const_smul hf c _ (by simp), Pi.smul_apply, ← hf1]
  rfl

private lemma count_flatMap_replicate_finRange {k : ℕ} {V : Type*} [DecidableEq V]
    (l : List (Fin k)) (α : Fin k → ℕ) (b : Fin k → V) (v : V) :
    (l.flatMap fun i ↦ List.replicate (α i) (b i)).count v =
      (l.map fun i ↦ if b i = v then α i else 0).sum := by
  induction l with
  | nil => simp
  | cons i ls ih =>
    rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
    by_cases h : b i = v <;> simp [h, List.count_replicate]

private theorem coverDirList_add_perm {m n : ℕ} (α₁ α₂ : Fin m → ℕ) (β₁ β₂ : Fin n → ℕ) :
    (coverDirList (α₁ + α₂) (β₁ + β₂)).Perm (coverDirList α₁ β₁ ++ coverDirList α₂ β₂) := by
  classical
  refine List.perm_iff_count.mpr fun v ↦ ?_
  simp only [coverDirList, coverDirListT, coverDirListX, List.count_append,
    count_flatMap_replicate_finRange]
  have hsum : ∀ {k : ℕ} (l : List (Fin k)) (a₁ a₂ : Fin k → ℕ)
      (b : Fin k → (Fin m → ℝ) × Euclid n),
      (l.map fun i ↦ if b i = v then (a₁ + a₂) i else 0).sum =
        (l.map fun i ↦ if b i = v then a₁ i else 0).sum +
        (l.map fun i ↦ if b i = v then a₂ i else 0).sum := fun l a₁ a₂ b ↦ by
    induction l with
    | nil => simp
    | cons i ls ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
      by_cases h : b i = v <;> simp [h] <;> omega
  rw [hsum (List.finRange m) α₁ α₂, hsum (List.finRange n) β₁ β₂]; omega

/-- Composition / commutativity law for `partialDerivTorusEuclid` on smooth functions. -/
theorem partialDerivTorusEuclid_comp {m n : ℕ} {g : Torus m × Euclid n → ℂ}
    (hg : IsSmoothTorusEuclid g) (α₁ α₂ : Fin m → ℕ) (β₁ β₂ : Fin n → ℕ) :
    partialDerivTorusEuclid α₁ β₁ (partialDerivTorusEuclid α₂ β₂ g) =
      partialDerivTorusEuclid (α₁ + α₂) (β₁ + β₂) g := by
  ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have h2 := hg.partialDerivTorusEuclid α₂ β₂
  have lhs_eq := congr_fun (liftTorusEuclid_partialDerivTorusEuclid h2 α₁ β₁) (τ, x)
  have rhs_eq := congr_fun
    (liftTorusEuclid_partialDerivTorusEuclid hg (α₁ + α₂) (β₁ + β₂)) (τ, x)
  rw [liftTorusEuclid_apply] at lhs_eq rhs_eq
  rw [lhs_eq, rhs_eq, liftTorusEuclid_partialDerivTorusEuclid hg α₂ β₂,
    ← TauCeti.iteratedFDerivAlong_append]
  exact congr_fun
    ((coverDirList_add_perm α₁ α₂ β₁ β₂).symm.iteratedFDerivAlong_eq (ContDiff.of_le hg le_rfl)
      (by simp)) (τ, x)

/-- Length $|\alpha| = \sum_i \alpha_i$ of a multi-index
$\alpha : \mathrm{Fin}\,k \to \mathbb{N}$. -/
@[expose] def multiIndexLen {k : ℕ} (α : Fin k → ℕ) : ℕ := ∑ i : Fin k, α i

@[grind =]
theorem multiIndexLen_def {k : ℕ} (α : Fin k → ℕ) : multiIndexLen α = ∑ i : Fin k, α i := rfl

@[simp]
theorem multiIndexLen_zero (k : ℕ) : multiIndexLen (0 : Fin k → ℕ) = 0 := by simp [multiIndexLen]

theorem multiIndexLen_add {k : ℕ} (α β : Fin k → ℕ) :
    multiIndexLen (α + β) = multiIndexLen α + multiIndexLen β := by
  simp [multiIndexLen, Finset.sum_add_distrib]

/-- Euclidean monomial $x^\gamma = \prod_{j=1}^n x_j^{\gamma_j}$ for $x \in \mathbb{R}^n$. -/
@[expose] def euclidMonomial {n : ℕ} (γ : Fin n → ℕ) (x : Euclid n) : ℝ :=
  ∏ j : Fin n, (x j) ^ (γ j)

theorem euclidMonomial_def {n : ℕ} (γ : Fin n → ℕ) (x : Euclid n) :
    euclidMonomial γ x = ∏ j : Fin n, (x j) ^ (γ j) := rfl

@[simp, grind =]
theorem euclidMonomial_zero {n : ℕ} (x : Euclid n) : euclidMonomial 0 x = 1 := by
  simp [euclidMonomial]

theorem abs_euclidMonomial_le_norm_pow {n : ℕ} (γ : Fin n → ℕ) (x : Euclid n) :
    |euclidMonomial γ x| ≤ ‖x‖ ^ multiIndexLen γ := by
  rw [euclidMonomial_def, Finset.abs_prod, multiIndexLen_def, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j _
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x j) (γ j)

private theorem sum_map_finRange {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  rw [← Fin.sum_ofFn f]; congr 1; exact List.ext_get (by simp) fun i _ _ ↦ by simp

theorem coverDirList_count {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (w : (Fin m → ℝ) × Euclid n) :
    (coverDirList (m := m) (n := n) α β).count w =
      (∑ i : Fin m, if torusCoverBasis (n := n) i = w then α i else 0) +
      (∑ j : Fin n, if euclidCoverBasis (m := m) j = w then β j else 0) := by
  rw [coverDirList_def, List.count_append, coverDirListT_def, coverDirListX_def,
    count_flatMap_replicate_finRange, count_flatMap_replicate_finRange, sum_map_finRange,
    sum_map_finRange]

theorem coverDirList_count_zero_left {m n : ℕ} (β : Fin n → ℕ)
    (w : (Fin m → ℝ) × Euclid n) :
    (coverDirList (m := m) (n := n) 0 β).count w =
      ∑ j : Fin n, if euclidCoverBasis (m := m) j = w then β j else 0 := by
  rw [coverDirList_count]
  have h0 : ∑ i : Fin m, (if torusCoverBasis (n := n) i = w then (0 : Fin m → ℕ) i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp only [Pi.zero_apply]; split_ifs <;> rfl
  rw [h0, zero_add]

theorem coverDirList_length {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) :
    (coverDirList (m := m) (n := n) α β).length = multiIndexLen α + multiIndexLen β := by
  simp only [coverDirList_def, coverDirListT_def, coverDirListX_def, List.length_append,
    List.length_flatMap, List.length_replicate, multiIndexLen_def, sum_map_finRange]

private theorem norm_torusCoverBasis {m n : ℕ} (i : Fin m) :
    ‖torusCoverBasis (n := n) i‖ = 1 := by simp [torusCoverBasis, Pi.norm_single]

private theorem norm_euclidCoverBasis {m n : ℕ} (j : Fin n) :
    ‖euclidCoverBasis (m := m) j‖ = 1 := by simp [euclidCoverBasis]

/-- Norm bound comparing `partialDerivTorusEuclid α β g` with `iteratedFDeriv` of the periodic
lift. -/
theorem norm_partialDerivTorusEuclid_le_iteratedFDeriv {m n : ℕ}
    {g : Torus m × Euclid n → ℂ} (hg : IsSmoothTorusEuclid g)
    (α : Fin m → ℕ) (β : Fin n → ℕ) (τ : Fin m → ℝ) (x : Euclid n) :
    ‖partialDerivTorusEuclid α β g (torusMk τ, x)‖ ≤
      ‖iteratedFDeriv ℝ (multiIndexLen α + multiIndexLen β) (liftTorusEuclid g) (τ, x)‖ := by
  set L := coverDirList (m := m) (n := n) α β
  have h1 := congr_fun (liftTorusEuclid_partialDerivTorusEuclid hg α β) (τ, x)
  rw [liftTorusEuclid_apply] at h1; rw [h1]
  change ‖TauCeti.iteratedFDerivAlong ℝ L (liftTorusEuclid g) (τ, x)‖ ≤ _
  have hval : TauCeti.iteratedFDerivAlong ℝ L (liftTorusEuclid g) (τ, x) =
      iteratedFDeriv ℝ L.length (liftTorusEuclid g) (τ, x) (fun r ↦ L.get r) := by
    conv_lhs => rw [(List.ofFn_get L).symm]
    exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (ContDiff.of_le hg (by simp))
      (fun r ↦ L.get r) (τ, x)
  rw [hval]
  have hnorm_vec : ∀ r : Fin L.length, ‖L.get r‖ ≤ 1 := fun r ↦ by
    have hmem : L.get r ∈ coverDirList (m := m) (n := n) α β := List.get_mem L r
    simp only [coverDirList, coverDirListT, coverDirListX, List.mem_append,
      List.mem_flatMap, List.mem_replicate] at hmem
    rcases hmem with ⟨i, _, _, heq⟩ | ⟨j, _, _, heq⟩
    · rw [heq]; exact (norm_torusCoverBasis i).le
    · rw [heq]; exact (norm_euclidCoverBasis j).le
  have hprod : ∏ r : Fin L.length, ‖L.get r‖ ≤ 1 := by
    calc ∏ r : Fin L.length, ‖L.get r‖ ≤ ∏ _r : Fin L.length, (1 : ℝ) := by
          gcongr with r _; exact hnorm_vec r
      _ = 1 := by simp
  calc ‖iteratedFDeriv ℝ L.length (liftTorusEuclid g) (τ, x) (fun r ↦ L.get r)‖
      ≤ ‖iteratedFDeriv ℝ L.length (liftTorusEuclid g) (τ, x)‖ *
          ∏ r : Fin L.length, ‖L.get r‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ L.length (liftTorusEuclid g) (τ, x)‖ * 1 := by gcongr
    _ = ‖iteratedFDeriv ℝ (multiIndexLen α + multiIndexLen β) (liftTorusEuclid g) (τ, x)‖ := by
        rw [mul_one, coverDirList_length]


end

end Papers.arxiv_2306_15578
