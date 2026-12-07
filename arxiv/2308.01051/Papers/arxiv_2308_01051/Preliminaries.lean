/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobst Ziebell, "$\theta$-splitting
   Densities and Reflection Positivity", arXiv:2308.01051, https://arxiv.org/abs/2308.01051v2,
   DOI: https://doi.org/10.1007/s11005-024-01799-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.TestFunction.StrongDualSuslin
public import PaperLib.Probability.Distributions.NuclearGaussian
public import PaperLib.Probability.Moments.Lukacs
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Preliminaries: Test-Function Spaces, Strong Duals, Suslin Radon Theory, and Schur's Lemma

Foundational setup and Section 2 preliminaries for Ziebell (*$\theta$-splitting Densities and
Reflection Positivity*, `arXiv:2308.01051v2`):

* Ambient Euclidean space-time `SpaceTime d := EuclideanSpace ℝ (Fin (d + 1))` and open
  positive-time half-space `posHalfSpace d` ($\mathbb{R}_{> 0} \times \mathbb{R}^d$).
* Real test-function spaces `TestSpace d` ($\mathcal{D} := \mathcal{D}(\mathbb{R}^{d+1})$) and
  `PosTestSpace d` ($\mathcal{D}_+ := \mathcal{D}(\mathbb{R}_{>0} \times \mathbb{R}^d)$) with their
  canonical LF topologies, together with their strong duals `DistSpace d` ($\mathcal{D}^*_\beta$)
  and `PosDistSpace d` ($(\mathcal{D}_+)^*_\beta$) equipped with their Borel $\sigma$-algebras.
* Canonical continuous linear inclusion `inclPos d : PosTestSpace d →L[ℝ] TestSpace d`,
  continuous restriction map `piPlus d : DistSpace d →L[ℝ] PosDistSpace d` ($\pi_+$), and
  continuous linear time reflections `timeReflectionCLE d`, `thetaTest d`, and `thetaDual d`
  ($\theta$).
* Specializations of Suslin Borel product coincidence (`thm:SouslinBorelProduct`), automatic Radon
  regularity on $\mathcal{D}^*_\beta$, $(\mathcal{D}_+)^*_\beta$, and countable products,
  pushforward Radon preservation, convolution on Suslin locally convex spaces,
  characteristic-function uniqueness and centered Gaussian characteristic formulas, Souslin image
  universal measurability (`thm:SouslinMeasurability`), pushforward null-measurability
  (`cor:PushforwardMeasurability`), and Schur's Hadamard product lemma
  (`lem:PositiveSemidefinitenessPreserving`).

## Main declarations

* `Papers.arxiv_2308_01051.SpaceTime`, `Papers.arxiv_2308_01051.posHalfSpace`,
  `Papers.arxiv_2308_01051.TestSpace`, `Papers.arxiv_2308_01051.PosTestSpace`,
  `Papers.arxiv_2308_01051.DistSpace`, `Papers.arxiv_2308_01051.PosDistSpace`.
* `Papers.arxiv_2308_01051.inclPos`, `Papers.arxiv_2308_01051.piPlus`,
  `Papers.arxiv_2308_01051.timeReflectionCLE`, `Papers.arxiv_2308_01051.thetaTest`,
  `Papers.arxiv_2308_01051.thetaDual`.
* `Papers.arxiv_2308_01051.borel_prod_distSpace`,
  `Papers.arxiv_2308_01051.borel_prod_posDistSpace`,
  `Papers.arxiv_2308_01051.borel_pi_posDistSpace`, `Papers.arxiv_2308_01051.borel_pi_distSpace`,
  `Papers.arxiv_2308_01051.distSpace_innerRegular`,
  `Papers.arxiv_2308_01051.posDistSpace_innerRegular`,
  `Papers.arxiv_2308_01051.regular_map_of_continuous`,
  `Papers.arxiv_2308_01051.ext_of_charFunStrongDual_eval`,
  `Papers.arxiv_2308_01051.centeredGaussian_charFunStrongDual`,
  `Papers.arxiv_2308_01051.nullMeasurableSet_image_of_continuous`,
  `Papers.arxiv_2308_01051.nullMeasurable_of_comp_continuous`,
  `Papers.arxiv_2308_01051.posSemidef_hadamard`.

## Source correspondence

* `document.tex`, Section 2 (`Preliminaries`):
  * Eq. (1) and restriction map $\pi_+$ (`lines 80–88`): `SpaceTime`, `posHalfSpace`,
    `TestSpace`, `PosTestSpace`, `DistSpace`, `PosDistSpace`, `inclPos`, `piPlus`.
  * `\label{thm:SouslinBorelProduct}` (`lines 90–94`): `borel_prod_distSpace`,
    `borel_prod_posDistSpace`, `borel_pi_posDistSpace`, `borel_pi_distSpace`.
  * Radon & convolution & characteristic uniqueness (`lines 96–127`):
    `distSpace_innerRegular`, `posDistSpace_innerRegular`, `regular_map_of_continuous`,
    `ext_of_charFunStrongDual_eval`, `centeredGaussian_charFunStrongDual`.
  * `\label{thm:SouslinMeasurability}` (`lines 129–136`):
    `nullMeasurableSet_image_of_continuous`.
  * `\label{cor:PushforwardMeasurability}` (`lines 138–174`):
    `nullMeasurable_of_comp_continuous`.
  * `\label{lem:PositiveSemidefinitenessPreserving}` (`lines 178–202`):
    `posSemidef_hadamard`.
  * Time reflection $\theta$ (`lines 206–207`): `timeReflectionCLE`, `thetaTest`, `thetaDual`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_01051

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexOrder ContDiffMapSupportedIn Distributions ENNReal Matrix SchwartzMap
  TestFunction Topology

section SpacesAndBorel

/-- Euclidean space-time $\mathbb{R}^{d+1}$ modeled on `EuclideanSpace ℝ (Fin (d + 1))`. -/
abbrev SpaceTime (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- Open positive-time half-space $\mathbb{R}_{>0} \times \mathbb{R}^d \subseteq \mathbb{R}^{d+1}$
consisting of points with strictly positive first coordinate `x 0 > 0`. -/
def posHalfSpace (d : ℕ) : Opens (SpaceTime d) :=
  ⟨{x : SpaceTime d | 0 < x 0}, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)⟩

@[simp, grind =]
theorem mem_posHalfSpace_iff {d : ℕ} {x : SpaceTime d} :
    x ∈ posHalfSpace d ↔ 0 < x 0 :=
  Iff.rfl

/-- Real test-function space $\mathcal{D} := \mathcal{D}(\mathbb{R}^{d+1})$ with its canonical LF
topology. -/
abbrev TestSpace (d : ℕ) : Type :=
  𝓓((⊤ : Opens (SpaceTime d)), ℝ)

/-- Real positive-time test-function space $\mathcal{D}_+ := \mathcal{D}(\mathbb{R}_{>0} \times
\mathbb{R}^d)$ with its canonical LF topology. -/
abbrev PosTestSpace (d : ℕ) : Type :=
  𝓓(posHalfSpace d, ℝ)

/-- Strong dual $\mathcal{D}^*_\beta$ of $\mathcal{D}(\mathbb{R}^{d+1})$. -/
abbrev DistSpace (d : ℕ) : Type :=
  StrongDual ℝ (TestSpace d)

/-- Strong dual $(\mathcal{D}_+)^*_\beta$ of $\mathcal{D}(\mathbb{R}_{>0} \times \mathbb{R}^d)$. -/
abbrev PosDistSpace (d : ℕ) : Type :=
  StrongDual ℝ (PosTestSpace d)

/-- Canonical Borel measurable space on `StrongDual ℝ 𝓓^{n}(Ω, ℝ)`. -/
scoped instance instMeasurableSpaceStrongDualTestFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞} :
    MeasurableSpace (StrongDual ℝ 𝓓^{n}(Ω, ℝ)) :=
  borel _

/-- Canonical `BorelSpace` instance on `StrongDual ℝ 𝓓^{n}(Ω, ℝ)`. -/
scoped instance instBorelSpaceStrongDualTestFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞} :
    BorelSpace (StrongDual ℝ 𝓓^{n}(Ω, ℝ)) :=
  ⟨rfl⟩

/-- Canonical Borel measurable space on `TestFunction Ω ℝ n`. -/
scoped instance instMeasurableSpaceTestFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞} :
    MeasurableSpace 𝓓^{n}(Ω, ℝ) :=
  borel _

/-- Canonical `BorelSpace` instance on `TestFunction Ω ℝ n`. -/
scoped instance instBorelSpaceTestFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞} :
    BorelSpace 𝓓^{n}(Ω, ℝ) :=
  ⟨rfl⟩

/-- Canonical Borel measurable space on `SchwartzMap E ℝ`. -/
scoped instance instMeasurableSpaceSchwartzMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    MeasurableSpace 𝓢(E, ℝ) :=
  borel _

/-- Canonical `BorelSpace` instance on `SchwartzMap E ℝ`. -/
scoped instance instBorelSpaceSchwartzMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    BorelSpace 𝓢(E, ℝ) :=
  ⟨rfl⟩

/-- `BorelSpace` on `PosDistSpace d × PosDistSpace d` via Suslin Borel product coincidence. -/
scoped instance instBorelSpaceProdPosDistSpace (d : ℕ) :
    BorelSpace (PosDistSpace d × PosDistSpace d) :=
  BorelSpace.prod_of_isSuslinSpace

/-- `BorelSpace` on `PosDistSpace d × (PosDistSpace d × PosDistSpace d)`. -/
scoped instance instBorelSpaceProdTriplePosDistSpace (d : ℕ) :
    BorelSpace (PosDistSpace d × (PosDistSpace d × PosDistSpace d)) :=
  BorelSpace.prod_of_isSuslinSpace

/-- `BorelSpace` on `DistSpace d × DistSpace d` via Suslin Borel product coincidence. -/
scoped instance instBorelSpaceProdDistSpace (d : ℕ) :
    BorelSpace (DistSpace d × DistSpace d) :=
  BorelSpace.prod_of_isSuslinSpace

/-- Joint measurability of addition on `StrongDual ℝ 𝓓(Ω, ℝ)` for finite-dimensional `E`. -/
scoped instance instMeasurableAdd₂StrongDualTestFunction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} :
    MeasurableAdd₂ (StrongDual ℝ 𝓓(Ω, ℝ)) := by
  have _ : BorelSpace (StrongDual ℝ 𝓓(Ω, ℝ) × StrongDual ℝ 𝓓(Ω, ℝ)) :=
    BorelSpace.prod_of_isSuslinSpace
  exact ⟨continuous_add.measurable⟩

/-- Joint measurability of addition on `PosDistSpace d × PosDistSpace d`. -/
scoped instance instMeasurableAdd₂ProdPosDistSpace (d : ℕ) :
    MeasurableAdd₂ (PosDistSpace d × PosDistSpace d) := by
  have _ : BorelSpace ((PosDistSpace d × PosDistSpace d) × (PosDistSpace d × PosDistSpace d)) :=
    BorelSpace.prod_of_isSuslinSpace
  exact ⟨continuous_add.measurable⟩

end SpacesAndBorel

section InclusionRestrictionAndReflection

/-- Canonical continuous linear extension-by-zero inclusion $\mathcal{D}_+ \hookrightarrow
\mathcal{D}$. -/
def inclPos (d : ℕ) : PosTestSpace d →L[ℝ] TestSpace d :=
  TestFunction.monoCLM ℝ

@[simp, grind =]
theorem inclPos_apply (d : ℕ) (φ : PosTestSpace d) (x : SpaceTime d) :
    inclPos d φ x = φ x := by
  have htop : (⊤ : ℕ∞) ≤ ⊤ ∧ posHalfSpace d ≤ (⊤ : Opens (SpaceTime d)) :=
    ⟨le_rfl, fun _ _ ↦ trivial⟩
  change ((TestFunction.monoCLM ℝ φ : TestSpace d) : SpaceTime d → ℝ) x = φ x
  rw [TestFunction.monoCLM_apply]
  simp [htop]

/-- `inclPos d` is injective. -/
theorem inclPos_injective (d : ℕ) : Function.Injective (inclPos d) := fun φ ψ h ↦ by
  ext x
  simpa only [inclPos_apply] using DFunLike.congr_fun h x

/-- Outside `posHalfSpace d` (`x 0 ≤ 0`), every extended test function `inclPos d φ` vanishes. -/
theorem inclPos_eq_zero_of_le (d : ℕ) (φ : PosTestSpace d) {x : SpaceTime d} (hx : x 0 ≤ 0) :
    inclPos d φ x = 0 := by
  rw [inclPos_apply]
  exact φ.zero_on_compl (by simp [not_lt.mpr hx])

/-- Continuous linear restriction map $\pi_+ : \mathcal{D}^*_\beta \to (\mathcal{D}_+)^*_\beta$
dual to `inclPos d`. -/
def piPlus (d : ℕ) : DistSpace d →L[ℝ] PosDistSpace d :=
  ContinuousLinearMap.precomp ℝ (inclPos d)

@[simp, grind =]
theorem piPlus_apply (d : ℕ) (T : DistSpace d) (φ : PosTestSpace d) :
    piPlus d T φ = T (inclPos d φ) :=
  rfl

/-- Time reflection $\theta : \mathbb{R}^{d+1} \to \mathbb{R}^{d+1}$ negating the zeroth
coordinate $x_0 \mapsto -x_0$ and fixing all spatial coordinates. -/
def timeReflectionCLE (d : ℕ) : SpaceTime d ≃L[ℝ] SpaceTime d :=
  let e : SpaceTime d →ₗ[ℝ] SpaceTime d :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then -x 0 else x i)
      map_add' := fun x y ↦ by
        ext i
        by_cases hi : i = 0 <;> simp [hi]; ring
      map_smul' := fun c x ↦ by
        ext i
        by_cases hi : i = 0 <;> simp [hi] }
  let eEquiv : SpaceTime d ≃ₗ[ℝ] SpaceTime d :=
    { toLinearMap := e
      invFun := e
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i = 0 <;> simp [e, hi]
      right_inv := fun x ↦ by
        ext i
        by_cases hi : i = 0 <;> simp [e, hi] }
  have hcont : Continuous e := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact (PiLp.continuous_apply 2 _ 0).neg
    · simp only [hi, ↓reduceIte]
      exact PiLp.continuous_apply 2 _ i
  { toLinearEquiv := eEquiv
    continuous_toFun := hcont
    continuous_invFun := hcont }

@[simp, grind =]
theorem timeReflectionCLE_apply_zero (d : ℕ) (x : SpaceTime d) :
    timeReflectionCLE d x 0 = -x 0 := by
  change (if (0 : Fin (d + 1)) = 0 then -x 0 else x 0) = -x 0
  simp

@[simp, grind =]
theorem timeReflectionCLE_apply_of_ne (d : ℕ) (x : SpaceTime d) {i : Fin (d + 1)} (hi : i ≠ 0) :
    timeReflectionCLE d x i = x i := by
  change (if i = 0 then -x 0 else x i) = x i
  simp [hi]

@[simp]
theorem timeReflectionCLE_symm (d : ℕ) :
    (timeReflectionCLE d).symm = timeReflectionCLE d :=
  rfl

@[simp]
theorem timeReflectionCLE_self (d : ℕ) (x : SpaceTime d) :
    timeReflectionCLE d (timeReflectionCLE d x) = x := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

@[simp]
theorem timeReflectionCLE_norm (d : ℕ) (x : SpaceTime d) :
    ‖timeReflectionCLE d x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0 <;> simp [hi]

/-- Time reflection preserves `volume` (`Measure.IsAddHaarMeasure`) on `SpaceTime d`. -/
theorem measure_map_timeReflectionCLE (d : ℕ) :
    (volume : Measure (SpaceTime d)).map (timeReflectionCLE d) = volume := by
  let L : SpaceTime d ≃ₗᵢ[ℝ] SpaceTime d :=
    { toLinearEquiv := (timeReflectionCLE d).toLinearEquiv
      norm_map' := timeReflectionCLE_norm d }
  have hL : (timeReflectionCLE d : SpaceTime d → SpaceTime d) = L := rfl
  rw [hL]
  exact L.measurePreserving.map_eq

/-- Time reflection $\theta : \mathcal{D} \simeq_L \mathcal{D}$ on test functions. -/
def thetaTest (d : ℕ) : TestSpace d ≃L[ℝ] TestSpace d :=
  let fwd : TestSpace d →L[ℝ] TestSpace d :=
    (timeReflectionCLE d).transportTestFunction (mapsTo_univ _ _)
  ContinuousLinearEquiv.equivOfInverse fwd fwd
    (fun φ ↦ by
      ext x
      simp only [fwd, ContinuousLinearEquiv.transportTestFunction_apply, timeReflectionCLE_symm,
        timeReflectionCLE_self])
    (fun φ ↦ by
      ext x
      simp only [fwd, ContinuousLinearEquiv.transportTestFunction_apply, timeReflectionCLE_symm,
        timeReflectionCLE_self])

@[simp, grind =]
theorem thetaTest_apply (d : ℕ) (φ : TestSpace d) (x : SpaceTime d) :
    thetaTest d φ x = φ (timeReflectionCLE d x) := by
  change ((timeReflectionCLE d).transportTestFunction (mapsTo_univ _ _) φ) x =
    φ (timeReflectionCLE d x)
  rw [ContinuousLinearEquiv.transportTestFunction_apply, timeReflectionCLE_symm]

@[simp]
theorem thetaTest_symm (d : ℕ) : (thetaTest d).symm = thetaTest d :=
  rfl

@[simp]
theorem thetaTest_thetaTest (d : ℕ) (φ : TestSpace d) :
    thetaTest d (thetaTest d φ) = φ := by
  ext x
  simp

/-- Continuous linear extension $\theta : \mathcal{D}^*_\beta \simeq_L \mathcal{D}^*_\beta$ of time
reflection to distributions. -/
def thetaDual (d : ℕ) : DistSpace d ≃L[ℝ] DistSpace d :=
  let fwd : DistSpace d →L[ℝ] DistSpace d :=
    ContinuousLinearMap.precomp ℝ (thetaTest d : TestSpace d →L[ℝ] TestSpace d)
  ContinuousLinearEquiv.equivOfInverse fwd fwd
    (fun T ↦ by
      ext φ
      change T (thetaTest d (thetaTest d φ)) = T φ
      simp)
    (fun T ↦ by
      ext φ
      change T (thetaTest d (thetaTest d φ)) = T φ
      simp)

@[simp, grind =]
theorem thetaDual_apply (d : ℕ) (T : DistSpace d) (φ : TestSpace d) :
    thetaDual d T φ = T (thetaTest d φ) :=
  rfl

@[simp]
theorem thetaDual_symm (d : ℕ) : (thetaDual d).symm = thetaDual d :=
  rfl

@[simp]
theorem thetaDual_thetaDual (d : ℕ) (T : DistSpace d) :
    thetaDual d (thetaDual d T) = T := by
  ext φ
  simp

/-- Positively supported test functions vanish when paired with their own time reflections under
Lebesgue measure. -/
theorem thetaTest_inclPos_mul_eq_zero (d : ℕ) (φ ψ : PosTestSpace d) (x : SpaceTime d) :
    thetaTest d (inclPos d φ) x * inclPos d ψ x = 0 := by
  by_cases hx : 0 < x 0
  · have hneg : timeReflectionCLE d x 0 ≤ 0 := by
      rw [timeReflectionCLE_apply_zero]
      linarith
    rw [thetaTest_apply, inclPos_eq_zero_of_le d φ hneg, zero_mul]
  · rw [inclPos_eq_zero_of_le d ψ (not_lt.mp hx), mul_zero]

end InclusionRestrictionAndReflection

section PreliminariesResults

/-- **Borel product coincidence on Suslin spaces**: for any two Suslin spaces `X` and `Y`,
`borel (X × Y)` coincides with the product of `borel X` and `borel Y`. -/
theorem borel_prod_eq (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] :
    borel (X × Y) = @Prod.instMeasurableSpace X Y (borel X) (borel Y) :=
  borel_prod_eq_of_isSuslinSpace X Y

/-- Borel product coincidence on `DistSpace d × DistSpace d`. -/
theorem borel_prod_distSpace (d : ℕ) :
    borel (DistSpace d × DistSpace d) =
      @Prod.instMeasurableSpace (DistSpace d) (DistSpace d) (borel _) (borel _) :=
  borel_prod_eq_of_isSuslinSpace (DistSpace d) (DistSpace d)

/-- Borel product coincidence on `PosDistSpace d × PosDistSpace d`. -/
theorem borel_prod_posDistSpace (d : ℕ) :
    borel (PosDistSpace d × PosDistSpace d) =
      @Prod.instMeasurableSpace (PosDistSpace d) (PosDistSpace d) (borel _) (borel _) :=
  borel_prod_eq_of_isSuslinSpace (PosDistSpace d) (PosDistSpace d)

/-- Countable Borel product coincidence on `ι → DistSpace d`. -/
theorem borel_pi_distSpace (d : ℕ) (ι : Type*) [Countable ι] :
    borel (ι → DistSpace d) =
      @MeasurableSpace.pi ι (fun _ ↦ DistSpace d) (fun _ ↦ borel _) :=
  borel_pi_eq_of_isSuslinSpace ι (fun _ ↦ DistSpace d)

/-- Countable Borel product coincidence on `ι → PosDistSpace d`. -/
theorem borel_pi_posDistSpace (d : ℕ) (ι : Type*) [Countable ι] :
    borel (ι → PosDistSpace d) =
      @MeasurableSpace.pi ι (fun _ ↦ PosDistSpace d) (fun _ ↦ borel _) :=
  borel_pi_eq_of_isSuslinSpace ι (fun _ ↦ PosDistSpace d)

/-- Every finite Borel measure on `DistSpace d` is Radon (inner regular over compact sets). -/
theorem distSpace_innerRegular (d : ℕ) (μ : Measure (DistSpace d)) [IsFiniteMeasure μ] :
    μ.InnerRegular :=
  inferInstance

/-- Every finite Borel measure on `PosDistSpace d` is Radon (inner regular over compact sets). -/
theorem posDistSpace_innerRegular (d : ℕ) (μ : Measure (PosDistSpace d)) [IsFiniteMeasure μ] :
    μ.InnerRegular :=
  inferInstance

/-- Continuous pushforwards preserve Radon regularity into Hausdorff Borel spaces. -/
theorem regular_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] {f : X → Y} (hf : Continuous f) :
    (μ.map f).Regular :=
  Measure.regular_map_of_continuous μ hf

/-- Two finite Borel measures on a Suslin strong dual `StrongDual ℝ E` are equal if and only if
their characteristic functions agree on all evaluation functionals `StrongDual.evalCLM ℝ E φ`. -/
theorem ext_of_charFunStrongDual_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [IsSuslinSpace (StrongDual ℝ E)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {μ ν : Measure (StrongDual ℝ E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ : E,
      charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
        charFunStrongDual ν (StrongDual.evalCLM ℝ E φ)) :
    μ = ν :=
  Measure.ext_of_charFunStrongDual_eval_of_isSuslinSpace hchar

/-- Characteristic function of a centered Gaussian measure evaluated on a test function $\phi$. -/
theorem centeredGaussian_charFunStrongDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [MeasurableSpace (StrongDual ℝ E)]
    [OpensMeasurableSpace (StrongDual ℝ E)] {μ : Measure (StrongDual ℝ E)} [IsCenteredGaussian μ]
    (φ : E) :
    charFunStrongDual μ (StrongDual.evalCLM ℝ E φ) =
      Complex.exp (-((∫ T : StrongDual ℝ E, (T φ) ^ 2 ∂μ : ℝ) : ℂ) / 2) :=
  IsCenteredGaussian.charFunStrongDual_eq (StrongDual.evalCLM ℝ E φ)

/-- **Souslin image measurability**: for any continuous map $f : X \to Y$ from a Suslin Borel space
$X$ to a Hausdorff space $Y$ with measurable open sets, the image $f(B)$ of any Borel set
$B \subseteq X$ is null-measurable with respect to every $s$-finite measure $\mu$ on $Y$. -/
theorem nullMeasurableSet_image_of_continuous {X Y : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : Continuous f) {B : Set X} (hB : MeasurableSet B)
    (μ : Measure Y) [SFinite μ] :
    NullMeasurableSet (f '' B) μ :=
  hB.nullMeasurableSet_image_of_continuous_of_isSuslinSpace hf μ

/-- **Pushforward measurability**: if $p : X \to Y$ is continuous from a Suslin Borel space $X$ to
a Hausdorff space $Y$ with measurable open sets, $\mu$ is an $s$-finite measure on $X$, and
$f \circ p$ is $\mu$-null-measurable into a measurable space $Z$, then $f$ is
$(p_*\mu)$-null-measurable. -/
theorem nullMeasurable_of_comp_continuous {X Y Z : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} [SFinite μ] {p : X → Y}
    (hp : Continuous p) {f : Y → Z} (hf : NullMeasurable (f ∘ p) μ) :
    NullMeasurable f (μ.map p) :=
  NullMeasurable.of_comp_continuous_of_isSuslinSpace hp hf

/-- **Schur's Hadamard product lemma**: the componentwise (Hadamard) product of two positive
semidefinite complex matrices is positive semidefinite. -/
theorem posSemidef_hadamard {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun m n ↦ A m n * B m n).PosSemidef :=
  hA.hadamard hB

end PreliminariesResults

end Papers.arxiv_2308_01051
