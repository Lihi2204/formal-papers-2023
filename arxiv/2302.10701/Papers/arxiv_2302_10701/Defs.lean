module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhi Chen, Weihao Sun, Yingzhen Li,
   Adrian Weller, "Scalable Infomin Learning", arXiv:2302.10701 (v1),
   https://arxiv.org/abs/2302.10701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Definitions for Scalable Infomin Learning

Core mathematical definitions and foundational bounds from Yanzhi Chen, Weihao Sun, Yingzhen Li,
and Adrian Weller, *"Scalable Infomin Learning"* (`arXiv:2302.10701v1`):

1. **Rényi's Maximal Correlation (`renyiMaxCorr`)**: Supremum of Pearson linear correlation
   `ProbabilityTheory.pearsonCorr (h ∘ Z) (g ∘ T) μ` over square-integrable Borel-measurable
   functionals `h` and `g`, together with unit-interval bounds, symmetry, post-processing
   monotonicity, and vanishing under independence.
2. **Sliced Rényi Correlation (`slicedRenyiCorr`)**: Supremum of Pearson linear correlation
   `ProbabilityTheory.pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω))) (fun ω ↦ g (inner ℝ φ (T ω))) μ`
   over unit sphere directions `θ ∈ Metric.sphere 0 1`, `φ ∈ Metric.sphere 0 1` and
   square-integrable non-constant Borel functions `h, g : ℝ → ℝ`.
3. **Polynomial Slice Features and Joint CCA Proxy (`jointSlicedRenyiCorr`)**: Empirical
   multi-slice supremum (`empiricalSlicedRenyiCorr`), `K`-order polynomial slice features
   (`slicePolyFeature`, `evalSlicePoly`, `empiricalPolySlicedRenyiCorr`), and the concatenated
   canonical correlation proxy `jointSlicedRenyiCorr`.
4. **Infomin Learning Objectives and Iterative Updates**: The regularized representation
   learning objective (`infominObjective`), sliced infomin objective (`sliceInfominObjective`), and
   discrete-time update loops (`advInfominRun`, `sliceInfominRun`).

## Main declarations

* `Papers.arxiv_2302_10701.IsNonconstant`: predicate asserting a real function is non-constant.
* `Papers.arxiv_2302_10701.renyiMaxCorr`: Rényi maximal correlation `ρ*(Z, T)`.
* `Papers.arxiv_2302_10701.slicedRenyiCorr`: sliced Rényi correlation `SI(Z; T)`.
* `Papers.arxiv_2302_10701.slicePolyFeature`, `Papers.arxiv_2302_10701.evalSlicePoly`,
  `Papers.arxiv_2302_10701.jointPolyFeature`: `K`-order polynomial slice feature maps.
* `Papers.arxiv_2302_10701.empiricalSlicedRenyiCorr`,
  `Papers.arxiv_2302_10701.empiricalPolySlicedRenyiCorr`,
  `Papers.arxiv_2302_10701.jointSlicedRenyiCorr`: empirical and joint CCA sliced objectives.
* `Papers.arxiv_2302_10701.infominObjective`, `Papers.arxiv_2302_10701.sliceInfominObjective`,
  `Papers.arxiv_2302_10701.advInfominRun`, `Papers.arxiv_2302_10701.sliceInfominRun`:
  infomin learning objectives and iterative training updates.

## Source correspondence

* `sections/background.tex` (Eqs. (1)–(2)): `infominObjective`, `advInfominRun`.
* `sections/methodology.tex` (Eqs. (3)–(7), Algorithms 1–2): `sliceInfominObjective`,
  `slicedRenyiCorr`, `empiricalSlicedRenyiCorr`, `slicePolyFeature`, `evalSlicePoly`,
  `empiricalPolySlicedRenyiCorr`, `jointPolyFeature`, `jointSlicedRenyiCorr`, `advInfominRun`,
  `sliceInfominRun`.
* `sections/experiments.tex` (Eq. (9)): `renyiMaxCorr`, `renyiMaxCorr_comp_left_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_10701

/-! ### 1. Non-Constant Real Test Functions -/

/-- A function `f : ℝ → ℝ` is non-constant if there is no scalar `c : ℝ` such that `f x = c`
for all `x : ℝ`. -/
@[expose] def IsNonconstant (f : ℝ → ℝ) : Prop :=
  ¬ ∃ c : ℝ, ∀ x : ℝ, f x = c

/-- Characterization of `IsNonconstant`. -/
@[simp, grind =]
theorem isNonconstant_iff {f : ℝ → ℝ} :
    IsNonconstant f ↔ ¬ ∃ c : ℝ, ∀ x : ℝ, f x = c :=
  Iff.rfl

/-- Negating a real function preserves `IsNonconstant`. -/
theorem isNonconstant_neg_iff {f : ℝ → ℝ} :
    IsNonconstant (-f) ↔ IsNonconstant f := by
  simp only [isNonconstant_iff, Pi.neg_apply]
  constructor
  · intro h ⟨c, hc⟩
    exact h ⟨-c, fun x ↦ by rw [hc x]⟩
  · intro h ⟨c, hc⟩
    exact h ⟨-c, fun x ↦ by linarith [hc x]⟩

/-- `Real.cos` is non-constant on `ℝ`. -/
theorem isNonconstant_cos : IsNonconstant Real.cos := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have hpi := hc Real.pi
  simp at h0 hpi
  linarith

/-- `Real.sin` is non-constant on `ℝ`. -/
theorem isNonconstant_sin : IsNonconstant Real.sin := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have hpi2 := hc (Real.pi / 2)
  simp at h0 hpi2
  linarith

/-- Right-scaling the argument of a non-constant real function by `r ≠ 0` preserves
`IsNonconstant`. -/
theorem isNonconstant_comp_mul_right {f : ℝ → ℝ} (hf : IsNonconstant f) {r : ℝ} (hr : r ≠ 0) :
    IsNonconstant (fun x : ℝ ↦ f (x * r)) := by
  rintro ⟨c, hc⟩
  refine hf ⟨c, fun y ↦ ?_⟩
  have h := hc (y / r)
  dsimp only at h
  rwa [div_mul_cancel₀ y hr] at h

/-! ### 2. Rényi's Maximal Correlation -/

section RenyiMaxCorr

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω}

/-- The set of Pearson correlations `pearsonCorr (h ∘ Z) (g ∘ T) μ` over Borel-measurable
real-valued functions `h : E → ℝ` and `g : F → ℝ` whose compositions with `Z` and `T` belong to
`L²(μ)`. -/
def renyiCorrSet (Z : Ω → E) (T : Ω → F) (μ : Measure Ω) : Set ℝ :=
  { r : ℝ | ∃ (h : E → ℝ) (g : F → ℝ),
      Measurable h ∧ Measurable g ∧ MemLp (h ∘ Z) 2 μ ∧ MemLp (g ∘ T) 2 μ ∧
        r = pearsonCorr (h ∘ Z) (g ∘ T) μ }

/-- **Rényi's maximal correlation** `ρ*(Z, T)` between random elements `Z : Ω → E` and `T : Ω → F`
under `μ`, defined as the supremum of `pearsonCorr (h ∘ Z) (g ∘ T) μ` over Borel-measurable
functionals `h` and `g` with `h ∘ Z, g ∘ T ∈ L²(μ)`. -/
@[expose] def renyiMaxCorr (Z : Ω → E) (T : Ω → F) (μ : Measure Ω) : ℝ :=
  sSup (renyiCorrSet Z T μ)

/-- Definitional unfolding of `renyiMaxCorr`. -/
theorem renyiMaxCorr_def (Z : Ω → E) (T : Ω → F) (μ : Measure Ω) :
    renyiMaxCorr Z T μ = sSup (renyiCorrSet Z T μ) :=
  rfl

/-- `0` always belongs to `renyiCorrSet Z T μ` (witnessed by zero test functions). -/
theorem zero_mem_renyiCorrSet (Z : Ω → E) (T : Ω → F) (μ : Measure Ω) :
    (0 : ℝ) ∈ renyiCorrSet Z T μ :=
  ⟨(0 : E → ℝ), (0 : F → ℝ), measurable_zero, measurable_zero, MemLp.zero, MemLp.zero,
    (pearsonCorr_zero_left ((0 : F → ℝ) ∘ T) μ).symm⟩

/-- Under a finite measure `μ`, every element of `renyiCorrSet Z T μ` is bounded above by `1`. -/
theorem bddAbove_renyiCorrSet [IsFiniteMeasure μ] (Z : Ω → E) (T : Ω → F) :
    BddAbove (renyiCorrSet Z T μ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨h, g, _, _, hh, hg, rfl⟩
  exact (abs_le.mp (abs_pearsonCorr_le_one hh hg)).2

/-- Rényi maximal correlation is nonnegative under any finite measure. -/
theorem renyiMaxCorr_nonneg [IsFiniteMeasure μ] (Z : Ω → E) (T : Ω → F) :
    0 ≤ renyiMaxCorr Z T μ :=
  le_csSup (bddAbove_renyiCorrSet Z T) (zero_mem_renyiCorrSet Z T μ)

/-- Rényi maximal correlation is at most `1` under any finite measure. -/
theorem renyiMaxCorr_le_one [IsFiniteMeasure μ] (Z : Ω → E) (T : Ω → F) :
    renyiMaxCorr Z T μ ≤ 1 :=
  csSup_le ⟨0, zero_mem_renyiCorrSet Z T μ⟩ fun _ ⟨_, _, _, _, hh, hg, hr⟩ ↦
    hr ▸ (abs_le.mp (abs_pearsonCorr_le_one hh hg)).2

/-- Rényi maximal correlation takes values in `[0, 1]` under any finite measure. -/
theorem renyiMaxCorr_mem_Icc [IsFiniteMeasure μ] (Z : Ω → E) (T : Ω → F) :
    renyiMaxCorr Z T μ ∈ Set.Icc 0 1 :=
  ⟨renyiMaxCorr_nonneg Z T, renyiMaxCorr_le_one Z T⟩

/-- Rényi maximal correlation is symmetric in its two random variables. -/
theorem renyiMaxCorr_comm (Z : Ω → E) (T : Ω → F) (μ : Measure Ω) :
    renyiMaxCorr Z T μ = renyiMaxCorr T Z μ := by
  have hset : renyiCorrSet Z T μ = renyiCorrSet T Z μ := by
    ext r
    constructor <;>
      · rintro ⟨h, g, hh, hg, hhZ, hgT, rfl⟩
        exact ⟨g, h, hg, hh, hgT, hhZ, pearsonCorr_comm _ _ μ⟩
  rw [renyiMaxCorr, renyiMaxCorr, hset]

/-- **Data-processing / post-processing bound**: for any measurable map `F_pred : E → G`,
`renyiMaxCorr (F_pred ∘ Z) T μ ≤ renyiMaxCorr Z T μ`. -/
theorem renyiMaxCorr_comp_left_le {G : Type*} [MeasurableSpace G] [IsFiniteMeasure μ]
    (Z : Ω → E) (T : Ω → F) {F_pred : E → G} (hF : Measurable F_pred) :
    renyiMaxCorr (F_pred ∘ Z) T μ ≤ renyiMaxCorr Z T μ := by
  refine csSup_le ⟨0, zero_mem_renyiCorrSet (F_pred ∘ Z) T μ⟩ ?_
  rintro r ⟨h, g, hh, hg, hhFZ, hgT, rfl⟩
  refine le_csSup (bddAbove_renyiCorrSet Z T) ?_
  refine ⟨h ∘ F_pred, g, hh.comp hF, hg, ?_, hgT, rfl⟩
  simpa [Function.comp_assoc] using hhFZ

/-- If two measurable functionals satisfy `h ∘ Z =ᵐ[μ] g ∘ T` with finite positive variance, then
`renyiMaxCorr Z T μ = 1`. -/
theorem renyiMaxCorr_eq_one_of_ae_eq [IsProbabilityMeasure μ] {Z : Ω → E} {T : Ω → F}
    {h : E → ℝ} {g : F → ℝ} (hh : Measurable h) (hg : Measurable g)
    (hhZ : MemLp (h ∘ Z) 2 μ) (hgT : MemLp (g ∘ T) 2 μ)
    (hVX : 0 < Var[h ∘ Z; μ]) (hVY : 0 < Var[g ∘ T; μ])
    (hae : h ∘ Z =ᵐ[μ] g ∘ T) :
    renyiMaxCorr Z T μ = 1 := by
  refine le_antisymm (renyiMaxCorr_le_one Z T) ?_
  have hcorr : pearsonCorr (h ∘ Z) (g ∘ T) μ = 1 :=
    (pearsonCorr_eq_one_iff hhZ hgT hVX hVY).mpr ⟨1, zero_lt_one, 0, by
      filter_upwards [hae] with ω hω
      linarith⟩
  rw [← hcorr]
  exact le_csSup (bddAbove_renyiCorrSet Z T) ⟨h, g, hh, hg, hhZ, hgT, rfl⟩

/-- Independent random elements have zero Rényi maximal correlation. -/
theorem indepFun_renyiMaxCorr_eq_zero [IsFiniteMeasure μ] {Z : Ω → E} {T : Ω → F}
    (hZT : Z ⟂ᵢ[μ] T) :
    renyiMaxCorr Z T μ = 0 := by
  refine le_antisymm ?_ (renyiMaxCorr_nonneg Z T)
  refine csSup_le ⟨0, zero_mem_renyiCorrSet Z T μ⟩ ?_
  rintro r ⟨h, g, hh, hg, hhZ, hgT, rfl⟩
  exact le_of_eq ((hZT.comp hh hg).pearsonCorr_eq_zero hhZ hgT)

end RenyiMaxCorr

/-! ### 3. Sliced Rényi Correlation -/

section SlicedRenyiCorr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The set of sliced Pearson correlations `pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
(fun ω ↦ g (inner ℝ φ (T ω))) μ` over unit sphere vectors `θ ∈ Metric.sphere 0 1`,
`φ ∈ Metric.sphere 0 1`, and square-integrable non-constant Borel functions `h, g : ℝ → ℝ`. -/
def slicedRenyiCorrSet {D d : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    Set ℝ :=
  { r : ℝ | ∃ (θ : EuclideanSpace ℝ (Fin D)) (φ : EuclideanSpace ℝ (Fin d))
      (h g : ℝ → ℝ),
      θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ∧
      φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      Measurable h ∧ Measurable g ∧
      IsNonconstant h ∧ IsNonconstant g ∧
      MemLp (fun ω ↦ h (inner ℝ θ (Z ω))) 2 μ ∧
      MemLp (fun ω ↦ g (inner ℝ φ (T ω))) 2 μ ∧
      r = pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω))) (fun ω ↦ g (inner ℝ φ (T ω))) μ }

/-- Membership characterization for `slicedRenyiCorrSet`. -/
@[simp]
theorem mem_slicedRenyiCorrSet_iff {D d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {r : ℝ} :
    r ∈ slicedRenyiCorrSet Z T μ ↔
      ∃ (θ : EuclideanSpace ℝ (Fin D)) (φ : EuclideanSpace ℝ (Fin d)) (h g : ℝ → ℝ),
        θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ∧
        φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
        Measurable h ∧ Measurable g ∧
        IsNonconstant h ∧ IsNonconstant g ∧
        MemLp (fun ω ↦ h (inner ℝ θ (Z ω))) 2 μ ∧
        MemLp (fun ω ↦ g (inner ℝ φ (T ω))) 2 μ ∧
        r = pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω))) (fun ω ↦ g (inner ℝ φ (T ω))) μ :=
  Iff.rfl

/-- **Sliced Rényi correlation** `SI(Z; T)` of two Euclidean random vectors `Z` and `T` under `μ`,
defined as the supremum of Pearson correlations `ρ(h(θᵀ Z), g(φᵀ T))` over unit directions
`θ ∈ 𝕊^{D-1}`, `φ ∈ 𝕊^{d-1}` and square-integrable non-constant Borel functions `h, g : ℝ → ℝ`. -/
@[expose] def slicedRenyiCorr {D d : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : ℝ :=
  sSup (slicedRenyiCorrSet Z T μ)

/-- Definitional unfolding of `slicedRenyiCorr`. -/
theorem slicedRenyiCorr_def {D d : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    slicedRenyiCorr Z T μ = sSup (slicedRenyiCorrSet Z T μ) :=
  rfl

/-- Every element of `slicedRenyiCorrSet Z T μ` is bounded above by `1` under a finite measure. -/
theorem bddAbove_slicedRenyiCorrSet {D d : ℕ} [IsFiniteMeasure μ]
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) :
    BddAbove (slicedRenyiCorrSet Z T μ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨_, _, _, _, _, _, _, _, _, _, hhZ, hgT, rfl⟩
  exact (abs_le.mp (abs_pearsonCorr_le_one hhZ hgT)).2

/-- For nonzero dimensions `D` and `d`, `slicedRenyiCorrSet Z T μ` is nonempty for any
`AEMeasurable` random vectors `Z` and `T` (witnessed by standard basis directions and
`Real.sin`). -/
theorem nonempty_slicedRenyiCorrSet {D d : ℕ} [NeZero D] [NeZero d] [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) :
    (slicedRenyiCorrSet Z T μ).Nonempty := by
  let θ₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single 0 1
  let φ₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hθ₀ : θ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (PiLp.norm_single 2 (fun _ : Fin D ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hφ₀ : φ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hmeasZ : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦ Real.sin (inner ℝ θ₀ x)) :=
    Real.measurable_sin.comp (Continuous.measurable (continuous_const.inner continuous_id))
  have hmeasT : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (inner ℝ φ₀ y)) :=
    Real.measurable_sin.comp (Continuous.measurable (continuous_const.inner continuous_id))
  have hhZ : MemLp (fun ω ↦ Real.sin (inner ℝ θ₀ (Z ω))) 2 μ := by
    refine MemLp.of_bound (hmeasZ.comp_aemeasurable hZ).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one (inner ℝ θ₀ (Z ω))
  have hgT : MemLp (fun ω ↦ Real.sin (inner ℝ φ₀ (T ω))) 2 μ := by
    refine MemLp.of_bound (hmeasT.comp_aemeasurable hT).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one (inner ℝ φ₀ (T ω))
  exact ⟨_, θ₀, φ₀, Real.sin, Real.sin, hθ₀, hφ₀, Real.measurable_sin, Real.measurable_sin,
    isNonconstant_sin, isNonconstant_sin, hhZ, hgT, rfl⟩

/-- Sliced Rényi correlation is nonnegative under any finite measure. -/
theorem slicedRenyiCorr_nonneg {D d : ℕ} [IsFiniteMeasure μ]
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ slicedRenyiCorr Z T μ := by
  by_cases hne : (slicedRenyiCorrSet Z T μ).Nonempty
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨θ, φ, h, g, hθ, hφ, hh, hg, hnc_h, hnc_g, hhZ, hgT, rfl⟩ := hr
    have hneg_mem : -pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
        (fun ω ↦ g (inner ℝ φ (T ω))) μ ∈ slicedRenyiCorrSet Z T μ :=
      ⟨θ, φ, -h, g, hθ, hφ, hh.neg, hg, isNonconstant_neg_iff.mpr hnc_h, hnc_g,
        hhZ.neg, hgT, (pearsonCorr_neg_left (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g (inner ℝ φ (T ω))) μ).symm⟩
    have hpos_mem : pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
        (fun ω ↦ g (inner ℝ φ (T ω))) μ ∈ slicedRenyiCorrSet Z T μ :=
      ⟨θ, φ, h, g, hθ, hφ, hh, hg, hnc_h, hnc_g, hhZ, hgT, rfl⟩
    have h1 := le_csSup (bddAbove_slicedRenyiCorrSet Z T) hpos_mem
    have h2 := le_csSup (bddAbove_slicedRenyiCorrSet Z T) hneg_mem
    rw [← slicedRenyiCorr_def] at h1 h2
    linarith
  · rw [slicedRenyiCorr, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Sliced Rényi correlation is at most `1` under any finite measure. -/
theorem slicedRenyiCorr_le_one {D d : ℕ} [IsFiniteMeasure μ]
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) :
    slicedRenyiCorr Z T μ ≤ 1 := by
  by_cases hne : (slicedRenyiCorrSet Z T μ).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨_, _, _, _, _, _, _, _, _, _, hhZ, hgT, rfl⟩
    exact (abs_le.mp (abs_pearsonCorr_le_one hhZ hgT)).2
  · rw [slicedRenyiCorr, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- Sliced Rényi correlation is bounded above by Rényi's maximal correlation `renyiMaxCorr`. -/
theorem slicedRenyiCorr_le_renyiMaxCorr {D d : ℕ} [IsFiniteMeasure μ]
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) :
    slicedRenyiCorr Z T μ ≤ renyiMaxCorr Z T μ := by
  by_cases hne : (slicedRenyiCorrSet Z T μ).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨θ, φ, h, g, _, _, hh, hg, _, _, hhZ, hgT, rfl⟩
    refine le_csSup (bddAbove_renyiCorrSet Z T) ?_
    exact ⟨fun z ↦ h (inner ℝ θ z), fun t ↦ g (inner ℝ φ t),
      hh.comp (Continuous.measurable (continuous_const.inner continuous_id)),
      hg.comp (Continuous.measurable (continuous_const.inner continuous_id)), hhZ, hgT, rfl⟩
  · rw [slicedRenyiCorr, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact renyiMaxCorr_nonneg Z T

/-- Sliced Rényi correlation is symmetric in `Z` and `T`. -/
theorem slicedRenyiCorr_comm {D d : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    slicedRenyiCorr Z T μ = slicedRenyiCorr T Z μ := by
  have hset : slicedRenyiCorrSet Z T μ = slicedRenyiCorrSet T Z μ := by
    ext r
    constructor <;>
      · rintro ⟨θ, φ, h, g, hθ, hφ, hh, hg, hnc_h, hnc_g, hhZ, hgT, rfl⟩
        exact ⟨φ, θ, g, h, hφ, hθ, hg, hh, hnc_g, hnc_h, hgT, hhZ, pearsonCorr_comm _ _ μ⟩
  rw [slicedRenyiCorr, slicedRenyiCorr, hset]

/-- Independent Euclidean random vectors have zero sliced Rényi correlation. -/
theorem indepFun_slicedRenyiCorr_eq_zero {D d : ℕ} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)} (hZT : Z ⟂ᵢ[μ] T) :
    slicedRenyiCorr Z T μ = 0 :=
  le_antisymm ((slicedRenyiCorr_le_renyiMaxCorr Z T).trans (indepFun_renyiMaxCorr_eq_zero hZT).le)
    (slicedRenyiCorr_nonneg Z T)

end SlicedRenyiCorr

/-! ### 4. Polynomial Slice Features, Joint CCA Proxy, and Learning Objectives -/

section PolynomialAndObjectives

/-- Monomial feature `σ(inner ℝ θ z)^k` of degree `k` along slice direction `θ`. -/
@[expose] def slicePolyFeature {D : ℕ} (σ : ℝ → ℝ) (θ z : EuclideanSpace ℝ (Fin D)) (k : ℕ) : ℝ :=
  (σ (inner ℝ θ z)) ^ k

/-- Definitional unfolding of `slicePolyFeature`. -/
theorem slicePolyFeature_def {D : ℕ} (σ : ℝ → ℝ) (θ z : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    slicePolyFeature σ θ z k = (σ (inner ℝ θ z)) ^ k :=
  rfl

/-- Polynomial of degree `K` in `σ(a)` with coefficients `w : Fin (K + 1) → ℝ`:
`∑ k : Fin (K + 1), w k * σ(a)^k`. -/
@[expose] def evalSlicePoly (σ : ℝ → ℝ) (K : ℕ) (w : Fin (K + 1) → ℝ) (a : ℝ) : ℝ :=
  ∑ k : Fin (K + 1), w k * (σ a) ^ (k : ℕ)

/-- Definitional unfolding of `evalSlicePoly`. -/
theorem evalSlicePoly_def (σ : ℝ → ℝ) (K : ℕ) (w : Fin (K + 1) → ℝ) (a : ℝ) :
    evalSlicePoly σ K w a = ∑ k : Fin (K + 1), w k * (σ a) ^ (k : ℕ) :=
  rfl

/-- Concatenated linear-polynomial feature combination across `S` slices `Θ : Fin S → ℝ^D`
and polynomial orders `0, …, K`:
`∑ i : Fin S, ∑ k : Fin (K + 1), w (i, k) * σ(inner ℝ (Θ i) z)^k`. -/
@[expose] def jointPolyFeature {D S : ℕ} (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (w : Fin S × Fin (K + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin S, ∑ k : Fin (K + 1), w (i, k) * slicePolyFeature σ (Θ i) z k

/-- Definitional unfolding of `jointPolyFeature`. -/
theorem jointPolyFeature_def {D S : ℕ} (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (w : Fin S × Fin (K + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    jointPolyFeature σ K Θ w z =
      ∑ i : Fin S, ∑ k : Fin (K + 1), w (i, k) * slicePolyFeature σ (Θ i) z k :=
  rfl

/-- Empirical multi-slice Rényi correlation over `S` sampled directions `Θ` and `Φ`,
testing arbitrary square-integrable Borel functions `h_i, g_j : ℝ → ℝ`. -/
@[expose] def empiricalSlicedRenyiCorr {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ (i j : Fin S) (h g : ℝ → ℝ),
    Measurable h ∧ Measurable g ∧
    MemLp (fun ω ↦ h (inner ℝ (Θ i) (Z ω))) 2 μ ∧
    MemLp (fun ω ↦ g (inner ℝ (Φ j) (T ω))) 2 μ ∧
    r = pearsonCorr (fun ω ↦ h (inner ℝ (Θ i) (Z ω)))
      (fun ω ↦ g (inner ℝ (Φ j) (T ω))) μ }

/-- Definitional unfolding of `empiricalSlicedRenyiCorr`. -/
theorem empiricalSlicedRenyiCorr_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) :
    empiricalSlicedRenyiCorr Θ Φ Z T μ =
      sSup { r : ℝ | ∃ (i j : Fin S) (h g : ℝ → ℝ),
        Measurable h ∧ Measurable g ∧
        MemLp (fun ω ↦ h (inner ℝ (Θ i) (Z ω))) 2 μ ∧
        MemLp (fun ω ↦ g (inner ℝ (Φ j) (T ω))) 2 μ ∧
        r = pearsonCorr (fun ω ↦ h (inner ℝ (Θ i) (Z ω)))
          (fun ω ↦ g (inner ℝ (Φ j) (T ω))) μ } :=
  rfl

/-- Empirical `K`-order polynomial sliced Rényi correlation over `S` sampled directions
`Θ` and `Φ`. -/
@[expose] def empiricalPolySlicedRenyiCorr {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ (i j : Fin S) (w v : Fin (K + 1) → ℝ),
    r = pearsonCorr
      (fun ω ↦ evalSlicePoly σ K w (inner ℝ (Θ i) (Z ω)))
      (fun ω ↦ evalSlicePoly σ K v (inner ℝ (Φ j) (T ω))) μ }

/-- Definitional unfolding of `empiricalPolySlicedRenyiCorr`. -/
theorem empiricalPolySlicedRenyiCorr_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) :
    empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ =
      sSup { r : ℝ | ∃ (i j : Fin S) (w v : Fin (K + 1) → ℝ),
        r = pearsonCorr
          (fun ω ↦ evalSlicePoly σ K w (inner ℝ (Θ i) (Z ω)))
          (fun ω ↦ evalSlicePoly σ K v (inner ℝ (Φ j) (T ω))) μ } :=
  rfl

/-- Joint CCA sliced correlation proxy `SÎ_{Θ, Φ}(Z; T) = sup_{w, v} ρ(wᵀ Z', vᵀ T')` over
concatenated `K`-order polynomial slice features. -/
@[expose] def jointSlicedRenyiCorr {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ (w v : Fin S × Fin (K + 1) → ℝ),
    r = pearsonCorr
      (fun ω ↦ jointPolyFeature σ K Θ w (Z ω))
      (fun ω ↦ jointPolyFeature σ K Φ v (T ω)) μ }

/-- Definitional unfolding of `jointSlicedRenyiCorr`. -/
theorem jointSlicedRenyiCorr_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {D d S : ℕ}
    (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    (Z : Ω → EuclideanSpace ℝ (Fin D)) (T : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) :
    jointSlicedRenyiCorr σ K Θ Φ Z T μ =
      sSup { r : ℝ | ∃ (w v : Fin S × Fin (K + 1) → ℝ),
        r = pearsonCorr
          (fun ω ↦ jointPolyFeature σ K Θ w (Z ω))
          (fun ω ↦ jointPolyFeature σ K Φ v (T ω)) μ } :=
  rfl

/-- General infomin representation learning objective:
`L(f(X); Y) + β * info(f(X); T)`. -/
@[expose] def infominObjective {Enc Data YTarget TTarget : Type*}
    (loss : (Data → YTarget) → ℝ) (info : (Data → TTarget) → ℝ)
    (β : ℝ) (enc : Enc) (evalY : Enc → Data → YTarget) (evalT : Enc → Data → TTarget) : ℝ :=
  loss (evalY enc) + β * info (evalT enc)

/-- Sliced infomin representation learning objective:
`L(f(X); Y) + β * SI(f(X); T)`. -/
@[expose] def sliceInfominObjective {Ω : Type*} {mΩ : MeasurableSpace Ω} {Enc : Type*} {D d : ℕ}
    (loss : Enc → ℝ) (β : ℝ) (rep : Enc → Ω → EuclideanSpace ℝ (Fin D))
    (T : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) (enc : Enc) : ℝ :=
  loss enc + β * slicedRenyiCorr (rep enc) T μ

/-- Discrete-time iterative trajectory of Adversarial Infomin Learning:
at each outer step `l₁ = 0, …, L₁ - 1`, performs `L₂` inner adversary steps `advStep` followed by
one encoder step `encStep`. -/
@[expose] def advInfominRun {Enc Adv : Type*}
    (advStep : Enc → Adv → Adv) (encStep : Adv → Enc → Enc)
    (L₁ L₂ : ℕ) (enc₀ : Enc) (adv₀ : Adv) : Enc × Adv :=
  Nat.iterate
    (fun st : Enc × Adv ↦
      let adv' := Nat.iterate (advStep st.1) L₂ st.2
      (encStep adv' st.1, adv'))
    L₁ (enc₀, adv₀)

/-- Discrete-time iterative trajectory of Slice Infomin Learning:
at each iteration `l = 0, …, L - 1`, computes analytic CCA weights `ccaSolve l enc` and updates
the encoder via `encStep l wv enc`. -/
@[expose] def sliceInfominRun {Enc Weights : Type*}
    (ccaSolve : ℕ → Enc → Weights) (encStep : ℕ → Weights → Enc → Enc)
    (L : ℕ) (enc₀ : Enc) : Enc :=
  (List.range L).foldl (fun enc l ↦ encStep l (ccaSolve l enc) enc) enc₀

/-- Definitional unfolding of `sliceInfominRun`. -/
theorem sliceInfominRun_def {Enc Weights : Type*}
    (ccaSolve : ℕ → Enc → Weights) (encStep : ℕ → Weights → Enc → Enc)
    (L : ℕ) (enc₀ : Enc) :
    sliceInfominRun ccaSolve encStep L enc₀ =
      (List.range L).foldl (fun enc l ↦ encStep l (ccaSolve l enc) enc) enc₀ :=
  rfl

end PolynomialAndObjectives

end Papers.arxiv_2302_10701
