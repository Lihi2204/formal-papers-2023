module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.OrthogonalBergman
public import PaperLib.Analysis.FockSpace.ProductFock
public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.PerelomovUniqueness
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Definitions for Phase Retrieval in Fock Space and Perturbation of Liouville Sets

This module defines the paper-specific predicates, geometric quantities, symmetry classes, and
Gabor/Fock transforms for Philipp Grohs, Lukas Liehr, and Martin Rathmair's
*"Phase retrieval in Fock space and perturbation of Liouville sets"* (`arXiv:2308.00385`,
DOI `10.4171/rmi/1517`), stated directly on canonical `Mathlib` and `PaperLib` carriers
(`Complex.BargmannFockSpace`, `Complex.MultiBargmannFockSpace`, `Complex.multiFockKernel`,
`Complex.IsFockUniquenessSet`, `RKHS.IsSamplingSet`, `Complex.HasBoundedDiskCounts`,
`Complex.lowerBeurlingDensity`, `Complex.upperBeurlingDensity`, `Gabor.PhaseEquiv`,
`Gabor.LpPhaseEquiv`, `Gabor.stft`, `Gabor.bargmannTransformPi`).

## Main declarations

- Phase retrieval and Liouville sets: `IsFockPhaseRetrievalSet`, `IsLiouvilleSet`,
  `IsFockLiouvilleSet`, `IsHalfLiouvilleSet`, `IsQuarterLiouvilleSet`,
  `IsFockHalfLiouvilleSet`, `IsFockQuarterLiouvilleSet`.
- Uniform distribution and density: `IsUniformlyDistributed`, `latticeArea`.
- Closeness and triangle angles: `IsFClose`, `IsUniformlyClose`, `IsDeltaUniformlyClose`,
  `triVertexAngle`, `triMiddleAngle`, `AreNoncollinear`, `AreUniformlyNoncollinear`,
  `IsAngleCondition`.
- Gabor transform and symmetry classes: `gaborTransform`, `IsGaborPhaseRetrievalSet`,
  `realL2`, `evenL2`, `evenRealL2`, `symEven`, `symConj`, `symEvenConj`,
  `rectLatticeMatrix`, `diagSymLatticeMatrix`, `reflectionInvariantLattices`.
- Reproducing kernel distance and directional derivative: `fockKernelDist`,
  `fockKernelDist1`, `dirDeriv`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 1 (`main.tex:97-192`): `IsFockPhaseRetrievalSet`, `IsUniformlyDistributed`,
  `latticeArea`, `IsLiouvilleSet`, `IsFockLiouvilleSet`, `gaborTransform`,
  `IsGaborPhaseRetrievalSet`, `realL2`, `evenRealL2`.
- Section 2.1 (`main.tex:214-243`, `\label{def:f_close}`): `IsFClose`, `IsUniformlyClose`,
  `triMiddleAngle`, `AreNoncollinear`, `AreUniformlyNoncollinear`, `IsAngleCondition`.
- Section 2.5 (`main.tex:349-363`): `rectLatticeMatrix`, `diagSymLatticeMatrix`,
  `reflectionInvariantLattices`.
- Section 4.1 (`main.tex:482-485`): `IsDeltaUniformlyClose`.
- Section 5.2 (`main.tex:726`, `752-755`): `dirDeriv`, `fockKernelDist`, `fockKernelDist1`.
- Section 6.3 (`main.tex:1298-1321`): `symEven`, `symConj`, `symEvenConj`, `evenL2`,
  `IsHalfLiouvilleSet`, `IsQuarterLiouvilleSet`, `IsFockHalfLiouvilleSet`,
  `IsFockQuarterLiouvilleSet`.

## Formalization notes

`IsAngleCondition` avoids `0/0` division at `λ = 0` via the equivalent
multiplicative formulation `‖λ‖ * exp (-β ‖λ‖²) ≤ L * φ(a_λ, b_λ, c_λ)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Phase Retrieval, Liouville Sets, and Uniform Density -/

/-- A subset `U ⊆ ℂ` is a uniqueness set for the phase retrieval problem in
`Complex.BargmannFockSpace α` if whenever `F, H : BargmannFockSpace α` satisfy `‖F u‖ = ‖H u‖`
for all `u ∈ U`, there is a unimodular phase factor `e^{iθ}` with `F = e^{iθ} • H` pointwise. -/
def IsFockPhaseRetrievalSet (α : ℝ) [Fact (0 < α)] (U : Set ℂ) : Prop :=
  ∀ F H : Complex.BargmannFockSpace α,
    (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ)

/-- Definitional equation for `IsFockPhaseRetrievalSet`. -/
theorem isFockPhaseRetrievalSet_def (α : ℝ) [Fact (0 < α)] (U : Set ℂ) :
    IsFockPhaseRetrievalSet α U =
      (∀ F H : Complex.BargmannFockSpace α,
        (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ)) := by rfl

/-- Characterization of `IsFockPhaseRetrievalSet`. -/
@[simp, grind =]
theorem isFockPhaseRetrievalSet_iff {α : ℝ} [Fact (0 < α)] {U : Set ℂ} :
    IsFockPhaseRetrievalSet α U ↔
      ∀ F H : Complex.BargmannFockSpace α,
        (∀ u ∈ U, ‖F u‖ = ‖H u‖) → Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by rfl

/-- Monotonicity of Fock phase-retrieval uniqueness sets. -/
theorem IsFockPhaseRetrievalSet.mono {α : ℝ} [Fact (0 < α)] {U₁ U₂ : Set ℂ}
    (hsub : U₁ ⊆ U₂) (hU : IsFockPhaseRetrievalSet α U₁) : IsFockPhaseRetrievalSet α U₂ :=
  fun F H hFH ↦ hU F H fun u hu ↦ hFH u (hsub hu)

/-- A subset `Λ ⊆ ℂ` is a Liouville set for a family `V : Set (ℂ → ℂ)` of functions if every
`F ∈ V` that is bounded on `Λ` is constant on `ℂ`. -/
def IsLiouvilleSet (V : Set (ℂ → ℂ)) (Λ : Set ℂ) : Prop :=
  ∀ F ∈ V, (∃ M : ℝ, ∀ z ∈ Λ, ‖F z‖ ≤ M) → ∃ c : ℂ, ∀ z : ℂ, F z = c

/-- Definitional equation for `IsLiouvilleSet`. -/
theorem isLiouvilleSet_def (V : Set (ℂ → ℂ)) (Λ : Set ℂ) :
    IsLiouvilleSet V Λ =
      (∀ F ∈ V, (∃ M : ℝ, ∀ z ∈ Λ, ‖F z‖ ≤ M) → ∃ c : ℂ, ∀ z : ℂ, F z = c) := by rfl

/-- Characterization of `IsLiouvilleSet`. -/
@[simp, grind =]
theorem isLiouvilleSet_iff {V : Set (ℂ → ℂ)} {Λ : Set ℂ} :
    IsLiouvilleSet V Λ ↔
      ∀ F ∈ V, (∃ M : ℝ, ∀ z ∈ Λ, ‖F z‖ ≤ M) → ∃ c : ℂ, ∀ z : ℂ, F z = c := by rfl

/-- Monotonicity of `IsLiouvilleSet` in the point set `Λ`. -/
theorem IsLiouvilleSet.mono {V : Set (ℂ → ℂ)} {Λ₁ Λ₂ : Set ℂ}
    (hsub : Λ₁ ⊆ Λ₂) (hΛ : IsLiouvilleSet V Λ₁) : IsLiouvilleSet V Λ₂ :=
  fun F hF ⟨M, hM⟩ ↦ hΛ F hF ⟨M, fun z hz ↦ hM z (hsub hz)⟩

/-- Antitonicity of `IsLiouvilleSet` in the function class `V`. -/
theorem IsLiouvilleSet.anti_class {V₁ V₂ : Set (ℂ → ℂ)} {Λ : Set ℂ}
    (hsub : V₁ ⊆ V₂) (hΛ : IsLiouvilleSet V₂ Λ) : IsLiouvilleSet V₁ Λ :=
  fun F hF hb ↦ hΛ F (hsub hF) hb

/-- Specialization of `IsLiouvilleSet` to `Complex.BargmannFockSpace α`: every `F` in
`Complex.BargmannFockSpace α` that is bounded on `Λ` is constant. -/
def IsFockLiouvilleSet (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) : Prop :=
  IsLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ

/-- Definitional equation for `IsFockLiouvilleSet`. -/
theorem isFockLiouvilleSet_def (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) :
    IsFockLiouvilleSet α Λ =
      IsLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ := by rfl

/-- Direct characterization of `IsFockLiouvilleSet α Λ`. -/
@[simp, grind =]
theorem isFockLiouvilleSet_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    IsFockLiouvilleSet α Λ ↔
      ∀ F : Complex.BargmannFockSpace α, (∃ M : ℝ, ∀ z ∈ Λ, ‖F z‖ ≤ M) →
        ∃ c : ℂ, ∀ z : ℂ, F z = c := by
  simp only [isFockLiouvilleSet_def, isLiouvilleSet_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Monotonicity of `IsFockLiouvilleSet`. -/
theorem IsFockLiouvilleSet.mono {α : ℝ} [Fact (0 < α)] {Λ₁ Λ₂ : Set ℂ}
    (hsub : Λ₁ ⊆ Λ₂) (hΛ : IsFockLiouvilleSet α Λ₁) : IsFockLiouvilleSet α Λ₂ :=
  IsLiouvilleSet.mono hsub hΛ

/-- Antitonicity of `IsFockLiouvilleSet` in the Fock weight `α`. -/
theorem IsFockLiouvilleSet.anti_weight {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hαβ : α ≤ β) {Λ : Set ℂ} (hΛ : IsFockLiouvilleSet β Λ) : IsFockLiouvilleSet α Λ := by
  rw [isFockLiouvilleSet_iff] at hΛ ⊢
  intro F hM
  simpa [Complex.BargmannFockSpace.mono_apply] using
    hΛ (Complex.BargmannFockSpace.mono α β hαβ F)
      (by simpa [Complex.BargmannFockSpace.mono_apply] using hM)

/-- A planar set `U ⊆ ℂ` is uniformly distributed with uniform density `d ≥ 0` if it has bounded
closed-disk counts and both `minDiskCount U r / (π r²)` and `maxDiskCount U r / (π r²)` converge
to `d` as `r → ∞` (equivalently `#(U ∩ B_r(z)) = d π r² + o(r²)` uniformly in `z ∈ ℂ`). -/
def IsUniformlyDistributed (U : Set ℂ) (d : ℝ) : Prop :=
  0 ≤ d ∧ Complex.HasBoundedDiskCounts U ∧
    Tendsto (fun r : ℝ ↦ (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d) ∧
    Tendsto (fun r : ℝ ↦ (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d)

/-- Definitional equation for `IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_def (U : Set ℂ) (d : ℝ) :
    IsUniformlyDistributed U d =
      (0 ≤ d ∧ Complex.HasBoundedDiskCounts U ∧
        Tendsto (fun r : ℝ ↦ (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d) ∧
        Tendsto (fun r : ℝ ↦ (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d)) := by
  rfl

/-- Characterization of `IsUniformlyDistributed`. -/
@[simp, grind =]
theorem isUniformlyDistributed_iff {U : Set ℂ} {d : ℝ} :
    IsUniformlyDistributed U d ↔
      0 ≤ d ∧ Complex.HasBoundedDiskCounts U ∧
        Tendsto (fun r : ℝ ↦ (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d) ∧
        Tendsto (fun r : ℝ ↦ (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 d) := by
  rfl

/-- Uniformly distributed sets satisfy the uniform `o(r²)` closed-ball counting asymptotic
`#(U ∩ B_r(z)) = d π r² + o(r²)` uniformly in `z ∈ ℂ`. -/
theorem IsUniformlyDistributed.tendsto_uniform_closedBall_sub {U : Set ℂ} {d : ℝ}
    (hU : IsUniformlyDistributed U d) :
    ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ z : ℂ,
      |((U ∩ Metric.closedBall z r).ncard : ℝ) - d * (Real.pi * r ^ 2)| ≤ ε * r ^ 2 := by
  rcases hU with ⟨_, hB, hmin, hmax⟩
  intro ε hε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hεpi : 0 < ε / Real.pi := div_pos hε hpi_pos
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hmin (ε / Real.pi) hεpi
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hmax (ε / Real.pi) hεpi
  refine ⟨max 1 (max R₁ R₂), by positivity, fun r hr z ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
  have hpir_pos : 0 < Real.pi * r ^ 2 := by positivity
  have h1 := hR₁ r ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  have h2 := hR₂ r ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hle_min : (Complex.minDiskCount U r : ℝ) ≤ (U ∩ Metric.closedBall z r).ncard :=
    Nat.cast_le.mpr (Complex.minDiskCount_le_ncard U r z)
  have hle_max : ((U ∩ Metric.closedBall z r).ncard : ℝ) ≤ Complex.maxDiskCount U r :=
    Nat.cast_le.mpr (Complex.ncard_le_maxDiskCount hB hr_pos z)
  have hlow : d - ε / Real.pi < (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2) := by
    linarith [h1.1]
  have hhigh : (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2) < d + ε / Real.pi := by
    linarith [h2.2]
  have hlow' : (d - ε / Real.pi) * (Real.pi * r ^ 2) < Complex.minDiskCount U r :=
    (lt_div_iff₀ hpir_pos).mp hlow
  have hhigh' : (Complex.maxDiskCount U r : ℝ) < (d + ε / Real.pi) * (Real.pi * r ^ 2) :=
    (div_lt_iff₀ hpir_pos).mp hhigh
  have hmul : (ε / Real.pi) * (Real.pi * r ^ 2) = ε * r ^ 2 := by field_simp [hpi_pos.ne']
  rw [abs_le]
  constructor <;> nlinarith

/-- If a set satisfies the uniform `o(r²)` closed-ball counting asymptotic with bounded disk
counts, it is uniformly distributed with density `d`. -/
theorem isUniformlyDistributed_of_uniform_closedBall_sub {U : Set ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hB : Complex.HasBoundedDiskCounts U)
    (ho : ∀ ε > 0, ∃ R > 0, ∀ r ≥ R, ∀ z : ℂ,
      |((U ∩ Metric.closedBall z r).ncard : ℝ) - d * (Real.pi * r ^ 2)| ≤ ε * r ^ 2) :
    IsUniformlyDistributed U d := by
  refine ⟨hd, hB, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨R, hR, ho'⟩ := ho (Real.pi * δ / 2) (by positivity)
    refine ⟨max 1 R, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
    have hpir_pos : 0 < Real.pi * r ^ 2 := by positivity
    have hne : ((fun z : ℂ ↦ (U ∩ Metric.closedBall z r).ncard) '' univ).Nonempty :=
      ⟨_, 0, mem_univ 0, rfl⟩
    obtain ⟨z, -, hz⟩ := Nat.sInf_mem hne
    rw [← Complex.minDiskCount_def] at hz
    dsimp only at hz
    have hbound := ho' r ((le_max_right _ _).trans hr) z
    rw [hz, abs_le] at hbound
    rw [Real.dist_eq, abs_lt]
    have h1 : d - δ / 2 ≤ (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2) := by
      rw [le_div_iff₀ hpir_pos]
      linarith [hbound.1, show (Real.pi * δ / 2) * r ^ 2 = (δ / 2) * (Real.pi * r ^ 2) by ring]
    have h2 : (Complex.minDiskCount U r : ℝ) / (Real.pi * r ^ 2) ≤ d + δ / 2 := by
      rw [div_le_iff₀ hpir_pos]
      linarith [hbound.2, show (Real.pi * δ / 2) * r ^ 2 = (δ / 2) * (Real.pi * r ^ 2) by ring]
    exact ⟨by linarith, by linarith⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨R, hR, ho'⟩ := ho (Real.pi * δ / 2) (by positivity)
    refine ⟨max 1 R, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
    have hpir_pos : 0 < Real.pi * r ^ 2 := by positivity
    have hne : ((fun z : ℂ ↦ (U ∩ Metric.closedBall z r).ncard) '' univ).Nonempty :=
      ⟨_, 0, mem_univ 0, rfl⟩
    obtain ⟨K, hK⟩ := hB.forall_radius hr_pos
    have hbdd : BddAbove ((fun z : ℂ ↦ (U ∩ Metric.closedBall z r).ncard) '' univ) :=
      ⟨K, by rintro _ ⟨w, -, rfl⟩; exact (hK w).2⟩
    obtain ⟨z, -, hz⟩ := Nat.sSup_mem hne hbdd
    rw [← Complex.maxDiskCount_def] at hz
    dsimp only at hz
    have hbound := ho' r ((le_max_right _ _).trans hr) z
    rw [hz, abs_le] at hbound
    rw [Real.dist_eq, abs_lt]
    have h1 : d - δ / 2 ≤ (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2) := by
      rw [le_div_iff₀ hpir_pos]
      linarith [hbound.1, show (Real.pi * δ / 2) * r ^ 2 = (δ / 2) * (Real.pi * r ^ 2) by ring]
    have h2 : (Complex.maxDiskCount U r : ℝ) / (Real.pi * r ^ 2) ≤ d + δ / 2 := by
      rw [div_le_iff₀ hpir_pos]
      linarith [hbound.2, show (Real.pi * δ / 2) * r ^ 2 = (δ / 2) * (Real.pi * r ^ 2) by ring]
    exact ⟨by linarith, by linarith⟩

/-- A uniformly distributed set of density `d` has both lower and upper Beurling densities equal
to `d`. -/
theorem IsUniformlyDistributed.beurlingDensity_eq {U : Set ℂ} {d : ℝ}
    (hU : IsUniformlyDistributed U d) :
    Complex.lowerBeurlingDensity U = d ∧ Complex.upperBeurlingDensity U = d :=
  ⟨hU.2.2.1.liminf_eq, hU.2.2.2.limsup_eq⟩

/-- Period parallelogram area `s(Λ) = |(conj ω₁ * ω₂).im|` of a planar lattice generated by
`ω₁, ω₂ : ℂ`. -/
def latticeArea (ω₁ ω₂ : ℂ) : ℝ :=
  |(starRingEnd ℂ ω₁ * ω₂).im|

/-- Definitional equation for `latticeArea`. -/
theorem latticeArea_def (ω₁ ω₂ : ℂ) :
    latticeArea ω₁ ω₂ = |(starRingEnd ℂ ω₁ * ω₂).im| := by rfl

/-- Evaluation of `latticeArea`. -/
@[simp, grind =]
theorem latticeArea_apply (ω₁ ω₂ : ℂ) :
    latticeArea ω₁ ω₂ = |(starRingEnd ℂ ω₁ * ω₂).im| := by rfl

/-! ### 2. f-Closeness and Triangle Noncollinearity -/

/-- A sequence `a : ι → ℂ` is `f`-close to `b : ι → ℂ` (for `f : ℂ → ℝ`) if there exists `κ > 0`
such that `‖a j - b j‖ ≤ κ * f (b j)` for all `j : ι`. -/
def IsFClose {ι : Type*} (a b : ι → ℂ) (f : ℂ → ℝ) : Prop :=
  ∃ κ > 0, ∀ j : ι, ‖a j - b j‖ ≤ κ * f (b j)

/-- Definitional equation for `IsFClose`. -/
theorem isFClose_def {ι : Type*} (a b : ι → ℂ) (f : ℂ → ℝ) :
    IsFClose a b f = (∃ κ > 0, ∀ j : ι, ‖a j - b j‖ ≤ κ * f (b j)) := by rfl

/-- Characterization of `IsFClose`. -/
@[simp, grind =]
theorem isFClose_iff {ι : Type*} {a b : ι → ℂ} {f : ℂ → ℝ} :
    IsFClose a b f ↔ ∃ κ > 0, ∀ j : ι, ‖a j - b j‖ ≤ κ * f (b j) := by rfl

/-- Sequence-level `Δ`-uniform closeness between `a, b : ι → ℂ`: `‖a j - b j‖ ≤ Δ` for all `j`. -/
def IsDeltaUniformlyClose {ι : Type*} (Δ : ℝ) (a b : ι → ℂ) : Prop :=
  0 ≤ Δ ∧ ∀ j : ι, ‖a j - b j‖ ≤ Δ

/-- Definitional equation for `IsDeltaUniformlyClose`. -/
theorem isDeltaUniformlyClose_def {ι : Type*} (Δ : ℝ) (a b : ι → ℂ) :
    IsDeltaUniformlyClose Δ a b = (0 ≤ Δ ∧ ∀ j : ι, ‖a j - b j‖ ≤ Δ) := by rfl

/-- Characterization of `IsDeltaUniformlyClose`. -/
@[simp, grind =]
theorem isDeltaUniformlyClose_iff {ι : Type*} {Δ : ℝ} {a b : ι → ℂ} :
    IsDeltaUniformlyClose Δ a b ↔ 0 ≤ Δ ∧ ∀ j : ι, ‖a j - b j‖ ≤ Δ := by rfl

/-- A set `A ⊆ ℂ` is uniformly close to `B ⊆ ℂ` if there exist an index type `ι` and bijections
`a : ι ≃ A`, `b : ι ≃ B` with bounded pointwise displacement `‖(a j : ℂ) - (b j : ℂ)‖ ≤ Δ`. -/
def IsUniformlyClose (A B : Set ℂ) : Prop :=
  ∃ (ι : Type) (a : ι ≃ A) (b : ι ≃ B) (Δ : ℝ),
    0 ≤ Δ ∧ ∀ j : ι, ‖(a j : ℂ) - (b j : ℂ)‖ ≤ Δ

/-- Definitional equation for `IsUniformlyClose`. -/
theorem isUniformlyClose_def (A B : Set ℂ) :
    IsUniformlyClose A B =
      (∃ (ι : Type) (a : ι ≃ A) (b : ι ≃ B) (Δ : ℝ),
        0 ≤ Δ ∧ ∀ j : ι, ‖(a j : ℂ) - (b j : ℂ)‖ ≤ Δ) := by rfl

/-- Characterization of `IsUniformlyClose`. -/
@[simp, grind =]
theorem isUniformlyClose_iff {A B : Set ℂ} :
    IsUniformlyClose A B ↔
      ∃ (ι : Type) (a : ι ≃ A) (b : ι ≃ B) (Δ : ℝ),
        0 ≤ Δ ∧ ∀ j : ι, ‖(a j : ℂ) - (b j : ℂ)‖ ≤ Δ := by rfl

/-- Interior angle at vertex `p` in the planar triangle `(p, q, r)` (`0` if degenerate). -/
def triVertexAngle (p q r : ℂ) : ℝ :=
  if p = q ∨ p = r then 0
  else Real.arccos (((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖))

/-- Definitional equation for `triVertexAngle`. -/
theorem triVertexAngle_def (p q r : ℂ) :
    triVertexAngle p q r =
      if p = q ∨ p = r then 0
      else Real.arccos (((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖)) := by rfl

/-- The normalized inner product inside `triVertexAngle` lies in `[-1, 1]`. -/
theorem triVertexAngle_cos_mem_Icc (p q r : ℂ) :
    ((starRingEnd ℂ (q - p) * (r - p)).re) / (‖q - p‖ * ‖r - p‖) ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases h : ‖q - p‖ * ‖r - p‖ = 0
  · simp [h]
  · have hpos : 0 < ‖q - p‖ * ‖r - p‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hnorm : |(starRingEnd ℂ (q - p) * (r - p)).re| ≤ ‖q - p‖ * ‖r - p‖ := by
      have h1 : |(starRingEnd ℂ (q - p) * (r - p)).re| ≤ ‖starRingEnd ℂ (q - p) * (r - p)‖ :=
        Complex.abs_re_le_norm _
      rwa [norm_mul, Complex.norm_conj] at h1
    rw [Set.mem_Icc, div_le_one hpos, le_div_iff₀ hpos, neg_one_mul]
    exact ⟨(abs_le.mp hnorm).1, (abs_le.mp hnorm).2⟩

/-- `triVertexAngle p q r` lies in `[0, π]`. -/
theorem triVertexAngle_mem_Icc (p q r : ℂ) : triVertexAngle p q r ∈ Set.Icc 0 Real.pi := by
  rw [triVertexAngle_def]
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Symmetry of `triVertexAngle` in its second and third arguments. -/
theorem triVertexAngle_comm (p q r : ℂ) : triVertexAngle p q r = triVertexAngle p r q := by
  rw [triVertexAngle_def, triVertexAngle_def]
  by_cases h1 : p = q <;> by_cases h2 : p = r <;> simp only [h1, h2, or_true, true_or,
    or_false, ↓reduceIte]
  have hre : (starRingEnd ℂ (q - p) * (r - p)).re = (starRingEnd ℂ (r - p) * (q - p)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hre, mul_comm ‖q - p‖ ‖r - p‖]

/-- Middle interior angle `φ(a, b, c) ∈ [0, π/2]` of the triangle with vertices `a, b, c : ℂ`,
defined to be `0` when `a, b, c` are collinear. -/
def triMiddleAngle (a b c : ℂ) : ℝ :=
  if (starRingEnd ℂ (b - a) * (c - a)).im = 0 then 0
  else
    let α := triVertexAngle a b c
    let β := triVertexAngle b c a
    let γ := triVertexAngle c a b
    max (min α β) (max (min β γ) (min γ α))

/-- Definitional equation for `triMiddleAngle`. -/
theorem triMiddleAngle_def (a b c : ℂ) :
    triMiddleAngle a b c =
      if (starRingEnd ℂ (b - a) * (c - a)).im = 0 then 0
      else
        let α := triVertexAngle a b c
        let β := triVertexAngle b c a
        let γ := triVertexAngle c a b
        max (min α β) (max (min β γ) (min γ α)) := by rfl

/-- Nonnegativity of `triMiddleAngle`. -/
theorem triMiddleAngle_nonneg (a b c : ℂ) : 0 ≤ triMiddleAngle a b c := by
  rw [triMiddleAngle_def]
  split_ifs
  · exact le_rfl
  · exact le_max_of_le_left
      (le_min (triVertexAngle_mem_Icc a b c).1 (triVertexAngle_mem_Icc b c a).1)

/-- `triMiddleAngle` vanishes when `a, b, c` satisfy the collinearity determinant identity. -/
theorem triMiddleAngle_eq_zero_of_im_eq_zero {a b c : ℂ}
    (h : (starRingEnd ℂ (b - a) * (c - a)).im = 0) : triMiddleAngle a b c = 0 := by
  simp only [triMiddleAngle_def, h, ↓reduceIte]

/-- Collinearity determinant identity is invariant under cyclic permutation and reflection. -/
theorem im_conj_sub_mul_sub_eq_zero_iff (a b c : ℂ) :
    (starRingEnd ℂ (b - a) * (c - a)).im = 0 ↔
      Collinear ℝ ({a, b, c} : Set ℂ) := by
  have him_eq : (starRingEnd ℂ (b - a) * (c - a)).im =
      (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]; ring
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · intro h
    rw [him_eq] at h
    by_cases hab : b = a
    · refine ⟨a, c - a, fun x hx ↦ ?_⟩
      rcases hx with hxa | hxb | hxc
      · rw [hxa]; exact ⟨0, by simp⟩
      · rw [hxb, hab]; exact ⟨0, by simp⟩
      · rw [hxc]; exact ⟨1, by simp⟩
    · refine ⟨a, b - a, fun x hx ↦ ?_⟩
      rcases hx with hxa | hxb | hxc
      · rw [hxa]; exact ⟨0, by simp⟩
      · rw [hxb]; exact ⟨1, by simp⟩
      · rw [hxc]
        have hne : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
          intro hz
          apply hab
          apply Complex.ext <;> nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)]
        by_cases hre : b.re - a.re ≠ 0
        · refine ⟨(c.re - a.re) / (b.re - a.re), Complex.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Complex.real_smul, Complex.add_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul,
              sub_zero]
            field_simp [hre]; ring
          · simp only [vadd_eq_add, Complex.real_smul, Complex.add_im, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul,
              add_zero]
            field_simp [hre]; linarith
        · push Not at hre
          have him : b.im - a.im ≠ 0 := fun hi ↦ hne (by rw [hre, hi]; norm_num)
          have hcre : c.re - a.re = 0 := by
            rw [hre, zero_mul, zero_sub, neg_eq_zero] at h
            exact (mul_eq_zero.mp h).resolve_left him
          refine ⟨(c.im - a.im) / (b.im - a.im), Complex.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Complex.real_smul, Complex.add_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul,
              sub_zero]
            rw [hre, mul_zero, zero_add]; linarith
          · simp only [vadd_eq_add, Complex.real_smul, Complex.add_im, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul,
              add_zero]
            field_simp [him]; ring
  · rintro ⟨p₀, v, hv⟩
    obtain ⟨ta, hta⟩ := hv a (by simp)
    obtain ⟨tb, htb⟩ := hv b (by simp)
    obtain ⟨tc, htc⟩ := hv c (by simp)
    have hb_sub : b - a = ((tb - ta : ℝ) : ℂ) * v := by
      rw [htb, hta]; simp [vadd_eq_add, Complex.real_smul]; ring
    have hc_sub : c - a = ((tc - ta : ℝ) : ℂ) * v := by
      rw [htc, hta]; simp [vadd_eq_add, Complex.real_smul]; ring
    rw [hb_sub, hc_sub]
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Sequences `a, b, c : ι → ℂ` are noncollinear if `a j, b j, c j` are noncollinear for all
`j : ι`. -/
def AreNoncollinear {ι : Type*} (a b c : ι → ℂ) : Prop :=
  ∀ j : ι, ¬ Collinear ℝ ({a j, b j, c j} : Set ℂ)

/-- Definitional equation for `AreNoncollinear`. -/
theorem areNoncollinear_def {ι : Type*} (a b c : ι → ℂ) :
    AreNoncollinear a b c = (∀ j : ι, ¬ Collinear ℝ ({a j, b j, c j} : Set ℂ)) := by rfl

/-- Characterization of `AreNoncollinear`. -/
@[simp, grind =]
theorem areNoncollinear_iff {ι : Type*} {a b c : ι → ℂ} :
    AreNoncollinear a b c ↔ ∀ j : ι, ¬ Collinear ℝ ({a j, b j, c j} : Set ℂ) := by rfl

/-- Sequences `a, b, c : ι → ℂ` are uniformly noncollinear if there exists `θ ∈ (0, π / 2)`
bounding `triMiddleAngle (a j) (b j) (c j)` from below for all `j : ι`. -/
def AreUniformlyNoncollinear {ι : Type*} (a b c : ι → ℂ) : Prop :=
  ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ι, θ ≤ triMiddleAngle (a j) (b j) (c j)

/-- Definitional equation for `AreUniformlyNoncollinear`. -/
theorem areUniformlyNoncollinear_def {ι : Type*} (a b c : ι → ℂ) :
    AreUniformlyNoncollinear a b c =
      (∃ θ ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ι, θ ≤ triMiddleAngle (a j) (b j) (c j)) := by rfl

/-- Characterization of `AreUniformlyNoncollinear`. -/
@[simp, grind =]
theorem areUniformlyNoncollinear_iff {ι : Type*} {a b c : ι → ℂ} :
    AreUniformlyNoncollinear a b c ↔
      ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ι, θ ≤ triMiddleAngle (a j) (b j) (c j) := by rfl

/-- The exponential angle-decay condition: there exist `β ∈ (0, γ - 2α)` and
`L > 0` such that `‖λ‖ * exp (-β ‖λ‖²) ≤ L * φ(a_λ, b_λ, c_λ)` for all `λ ∈ Λ`. Writing the
inequality without dividing avoids `0/0` artifacts at `λ = 0`. -/
def IsAngleCondition (α γ : ℝ) (Λ : Set ℂ) (a b c : Λ → ℂ) : Prop :=
  ∃ β ∈ Set.Ioo 0 (γ - 2 * α), ∃ L > 0,
    ∀ z : Λ, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤ L * triMiddleAngle (a z) (b z) (c z)

/-- Definitional equation for `IsAngleCondition`. -/
theorem isAngleCondition_def (α γ : ℝ) (Λ : Set ℂ) (a b c : Λ → ℂ) :
    IsAngleCondition α γ Λ a b c =
      (∃ β ∈ Set.Ioo 0 (γ - 2 * α), ∃ L > 0,
        ∀ z : Λ, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤
          L * triMiddleAngle (a z) (b z) (c z)) := by rfl

/-- Characterization of `IsAngleCondition`. -/
@[simp, grind =]
theorem isAngleCondition_iff {α γ : ℝ} {Λ : Set ℂ} {a b c : Λ → ℂ} :
    IsAngleCondition α γ Λ a b c ↔
      ∃ β ∈ Set.Ioo 0 (γ - 2 * α), ∃ L > 0,
        ∀ z : Λ, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤
          L * triMiddleAngle (a z) (b z) (c z) := by rfl

/-- Whenever `0 < triMiddleAngle (a z) (b z) (c z)` for all `z ∈ Λ`, `IsAngleCondition` is
equivalent to the quotient condition `‖z‖ exp (-β ‖z‖²) / φ(a_z, b_z, c_z) ≤ L`. -/
theorem isAngleCondition_iff_div {α γ : ℝ} {Λ : Set ℂ} {a b c : Λ → ℂ}
    (hpos : ∀ z : Λ, 0 < triMiddleAngle (a z) (b z) (c z)) :
    IsAngleCondition α γ Λ a b c ↔
      ∃ β ∈ Set.Ioo 0 (γ - 2 * α), ∃ L > 0,
        ∀ z : Λ, ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) /
          triMiddleAngle (a z) (b z) (c z) ≤ L := by
  simp only [isAngleCondition_iff]
  refine exists_congr fun β ↦ and_congr_right fun _ ↦
    exists_congr fun L ↦ and_congr_right fun _ ↦
      forall_congr' fun z ↦ (div_le_iff₀ (hpos z)).symm

/-- Uniform noncollinearity implies `IsAngleCondition` whenever `γ > 2 * α`. -/
theorem AreUniformlyNoncollinear.isAngleCondition {α γ : ℝ} (hγ : 2 * α < γ)
    {Λ : Set ℂ} {a b c : Λ → ℂ} (huc : AreUniformlyNoncollinear a b c) :
    IsAngleCondition α γ Λ a b c := by
  rcases huc with ⟨θ, ⟨hθ0, _⟩, hθ⟩
  set β : ℝ := (γ - 2 * α) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  refine ⟨β, ⟨hβ, by dsimp only [β]; linarith⟩, (Real.sqrt β * θ)⁻¹, by positivity, fun z ↦ ?_⟩
  have hr : ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2) ≤ (Real.sqrt β)⁻¹ := by
    by_cases h0 : ‖(z : ℂ)‖ = 0
    · simp only [h0, zero_mul]
      exact (inv_pos.mpr (Real.sqrt_pos.mpr hβ)).le
    · have hsq : Real.sqrt β * ‖(z : ℂ)‖ ≤ Real.exp (β * ‖(z : ℂ)‖ ^ 2) := by
        have hmul := Real.add_one_le_exp (β * ‖(z : ℂ)‖ ^ 2)
        have hsqrt : (Real.sqrt β * ‖(z : ℂ)‖) ^ 2 = β * ‖(z : ℂ)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hβ.le]
        nlinarith [sq_nonneg (Real.sqrt β * ‖(z : ℂ)‖ - 1)]
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      calc ‖(z : ℂ)‖ = (Real.sqrt β)⁻¹ * (Real.sqrt β * ‖(z : ℂ)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hβ).ne', one_mul]
        _ ≤ (Real.sqrt β)⁻¹ * Real.exp (β * ‖(z : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  have hmul : (Real.sqrt β * θ)⁻¹ * θ ≤ (Real.sqrt β * θ)⁻¹ * triMiddleAngle (a z) (b z) (c z) :=
    mul_le_mul_of_nonneg_left (hθ z) (by positivity)
  have hLθ : (Real.sqrt β * θ)⁻¹ * θ = (Real.sqrt β)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hθ0.ne', mul_one]
  linarith [hr, hmul, hLθ]

/-- Degenerate `triVertexAngle` when the second vertex equals the first. -/
@[simp]
theorem triVertexAngle_self_left (p r : ℂ) : triVertexAngle p p r = 0 := by
  rw [triVertexAngle_def]; simp

/-- Degenerate `triVertexAngle` when the third vertex equals the first. -/
@[simp]
theorem triVertexAngle_self_right (p q : ℂ) : triVertexAngle p q p = 0 := by
  rw [triVertexAngle_def]; simp

/-- Complex conjugation preserves `triVertexAngle`. -/
theorem triVertexAngle_conj (p q r : ℂ) :
    triVertexAngle (starRingEnd ℂ p) (starRingEnd ℂ q) (starRingEnd ℂ r) =
      triVertexAngle p q r := by
  rw [triVertexAngle_def, triVertexAngle_def]
  simp only [(starRingEnd ℂ).injective.eq_iff]
  split_ifs
  · rfl
  · have hre : (starRingEnd ℂ (starRingEnd ℂ q - starRingEnd ℂ p) *
        (starRingEnd ℂ r - starRingEnd ℂ p)).re = (starRingEnd ℂ (q - p) * (r - p)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    have hn1 : ‖starRingEnd ℂ q - starRingEnd ℂ p‖ = ‖q - p‖ := by
      rw [← map_sub, Complex.norm_conj]
    have hn2 : ‖starRingEnd ℂ r - starRingEnd ℂ p‖ = ‖r - p‖ := by
      rw [← map_sub, Complex.norm_conj]
    rw [hre, hn1, hn2]

/-- Negation preserves `triVertexAngle`. -/
theorem triVertexAngle_neg (p q r : ℂ) : triVertexAngle (-p) (-q) (-r) = triVertexAngle p q r := by
  rw [triVertexAngle_def, triVertexAngle_def]
  simp only [neg_inj]
  split_ifs
  · rfl
  · have hre : (starRingEnd ℂ (-q - -p) * (-r - -p)).re = (starRingEnd ℂ (q - p) * (r - p)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im]; ring
    have hn1 : ‖-q - -p‖ = ‖q - p‖ := by rw [neg_sub_neg, norm_sub_rev]
    have hn2 : ‖-r - -p‖ = ‖r - p‖ := by rw [neg_sub_neg, norm_sub_rev]
    rw [hre, hn1, hn2]

/-- Translation preserves `triVertexAngle`. -/
theorem triVertexAngle_add_const (p q r z : ℂ) :
    triVertexAngle (p + z) (q + z) (r + z) = triVertexAngle p q r := by
  rw [triVertexAngle_def, triVertexAngle_def]
  simp only [add_left_inj, add_sub_add_right_eq_sub]

/-- Nonzero complex multiplication (rotation and dilation) preserves `triVertexAngle`. -/
theorem triVertexAngle_const_mul (p q r : ℂ) {w : ℂ} (hw : w ≠ 0) :
    triVertexAngle (w * p) (w * q) (w * r) = triVertexAngle p q r := by
  rw [triVertexAngle_def, triVertexAngle_def]
  simp only [mul_eq_mul_left_iff, hw, or_false]
  split_ifs
  · rfl
  · have hprod : (starRingEnd ℂ (w * q - w * p) * (w * r - w * p)).re =
        ‖w‖ ^ 2 * (starRingEnd ℂ (q - p) * (r - p)).re := by
      rw [← mul_sub, ← mul_sub, map_mul,
        show starRingEnd ℂ w * starRingEnd ℂ (q - p) * (w * (r - p)) =
          (starRingEnd ℂ w * w) * (starRingEnd ℂ (q - p) * (r - p)) by ring,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hn : ‖w * q - w * p‖ * ‖w * r - w * p‖ = ‖w‖ ^ 2 * (‖q - p‖ * ‖r - p‖) := by
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]; ring
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [hprod, hn, mul_div_mul_left _ _ hw2]

/-- Swapping the last two arguments preserves `triMiddleAngle`. -/
theorem triMiddleAngle_comm_23 (a b c : ℂ) : triMiddleAngle a c b = triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  have hcol : (starRingEnd ℂ (c - a) * (b - a)).im = 0 ↔
      (starRingEnd ℂ (b - a) * (c - a)).im = 0 := by
    rw [im_conj_sub_mul_sub_eq_zero_iff, im_conj_sub_mul_sub_eq_zero_iff, Set.pair_comm b c]
  by_cases h : (starRingEnd ℂ (b - a) * (c - a)).im = 0
  · simp only [h, hcol.mpr h, ↓reduceIte]
  · simp only [h, mt hcol.mp h, ↓reduceIte]
    rw [triVertexAngle_comm a c b, triVertexAngle_comm c b a, triVertexAngle_comm b a c]
    rw [min_comm (triVertexAngle c a b) (triVertexAngle b c a),
      min_comm (triVertexAngle b c a) (triVertexAngle a b c),
      min_comm (triVertexAngle a b c) (triVertexAngle c a b)]
    rw [max_comm (min (triVertexAngle c a b) (triVertexAngle a b c)),
      max_comm (min (triVertexAngle b c a) (triVertexAngle c a b)), ← max_assoc, max_assoc]

/-- Cyclic permutation preserves `triMiddleAngle`. -/
theorem triMiddleAngle_cycle (a b c : ℂ) : triMiddleAngle b c a = triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  have hcol : (starRingEnd ℂ (c - b) * (a - b)).im = 0 ↔
      (starRingEnd ℂ (b - a) * (c - a)).im = 0 := by
    rw [im_conj_sub_mul_sub_eq_zero_iff, im_conj_sub_mul_sub_eq_zero_iff]
    have hset : ({b, c, a} : Set ℂ) = {a, b, c} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
  by_cases h : (starRingEnd ℂ (b - a) * (c - a)).im = 0
  · simp only [h, hcol.mpr h, ↓reduceIte]
  · simp only [h, mt hcol.mp h, ↓reduceIte]
    rw [max_comm (min (triVertexAngle c a b) (triVertexAngle a b c)), ← max_assoc,
      max_comm (min (triVertexAngle b c a) (triVertexAngle c a b)), max_assoc]

/-- Swapping the first two arguments preserves `triMiddleAngle`. -/
theorem triMiddleAngle_comm_12 (a b c : ℂ) : triMiddleAngle b a c = triMiddleAngle a b c := by
  rw [← triMiddleAngle_comm_23 b a c, triMiddleAngle_cycle]

/-- Complex conjugation preserves `triMiddleAngle`. -/
theorem triMiddleAngle_conj (a b c : ℂ) :
    triMiddleAngle (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) =
      triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  have him : (starRingEnd ℂ (starRingEnd ℂ b - starRingEnd ℂ a) *
      (starRingEnd ℂ c - starRingEnd ℂ a)).im = -((starRingEnd ℂ (b - a) * (c - a)).im) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  by_cases h : (starRingEnd ℂ (b - a) * (c - a)).im = 0
  · have h' : (starRingEnd ℂ (starRingEnd ℂ b - starRingEnd ℂ a) *
        (starRingEnd ℂ c - starRingEnd ℂ a)).im = 0 := by rw [him, h, neg_zero]
    simp only [h, h', ↓reduceIte]
  · have h' : (starRingEnd ℂ (starRingEnd ℂ b - starRingEnd ℂ a) *
        (starRingEnd ℂ c - starRingEnd ℂ a)).im ≠ 0 := by rw [him, neg_ne_zero]; exact h
    simp only [h, h', ↓reduceIte, triVertexAngle_conj]

/-- Negation preserves `triMiddleAngle`. -/
theorem triMiddleAngle_neg (a b c : ℂ) : triMiddleAngle (-a) (-b) (-c) = triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  have him : (starRingEnd ℂ (-b - -a) * (-c - -a)).im = (starRingEnd ℂ (b - a) * (c - a)).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im]; ring
  rw [him]
  split_ifs
  · rfl
  · simp only [triVertexAngle_neg]

/-- Translation preserves `triMiddleAngle`. -/
theorem triMiddleAngle_add_const (a b c z : ℂ) :
    triMiddleAngle (a + z) (b + z) (c + z) = triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  simp only [add_sub_add_right_eq_sub, triVertexAngle_add_const]

/-- Nonzero complex multiplication preserves `triMiddleAngle`. -/
theorem triMiddleAngle_const_mul (a b c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    triMiddleAngle (w * a) (w * b) (w * c) = triMiddleAngle a b c := by
  rw [triMiddleAngle_def, triMiddleAngle_def]
  have him : (starRingEnd ℂ (w * b - w * a) * (w * c - w * a)).im =
      ‖w‖ ^ 2 * (starRingEnd ℂ (b - a) * (c - a)).im := by
    rw [← mul_sub, ← mul_sub, map_mul,
      show starRingEnd ℂ w * starRingEnd ℂ (b - a) * (w * (c - a)) =
        (starRingEnd ℂ w * w) * (starRingEnd ℂ (b - a) * (c - a)) by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  by_cases h : (starRingEnd ℂ (b - a) * (c - a)).im = 0
  · have h' : (starRingEnd ℂ (w * b - w * a) * (w * c - w * a)).im = 0 := by
      rw [him, h, mul_zero]
    simp only [h, h', ↓reduceIte]
  · have h' : (starRingEnd ℂ (w * b - w * a) * (w * c - w * a)).im ≠ 0 := by
      rw [him]; exact mul_ne_zero hw2 h
    simp only [h, h', ↓reduceIte, triVertexAngle_const_mul _ _ _ hw]

/-! ### 3. Gabor Transform, Subspaces, and Symmetric Liouville Sets -/

/-- The unnormalized Gaussian Gabor transform
`𝒢f(x, ω) = ∫ f(t) exp (-π (t - x)²) exp (-2π i ω t) dt` for `f : L²(ℝ, ℂ)`, expressed as a
constant multiple of `Gabor.stft Gabor.gaussianWindowLp f x ω`. -/
def gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * Gabor.stft Gabor.gaussianWindowLp f x ω

/-- Definitional equation for `gaborTransform`. -/
theorem gaborTransform_def (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * Gabor.stft Gabor.gaussianWindowLp f x ω := by rfl

/-- Evaluation of `gaborTransform`. -/
@[simp, grind =]
theorem gaborTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * Gabor.stft Gabor.gaussianWindowLp f x ω := by rfl

/-- Rescaling identity recovering `Gabor.stft Gabor.gaussianWindowLp` from `gaborTransform`. -/
theorem two_rpow_quarter_mul_gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * gaborTransform f x ω =
      Gabor.stft Gabor.gaussianWindowLp f x ω := by
  have h2 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [gaborTransform_apply, mul_inv_cancel_left₀ h2]

/-- Integral representation `𝒢f(x, ω) = ∫ f(t) exp (-π(t-x)²) exp (-2π i ω t) dt`. -/
theorem gaborTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω =
      ∫ t : ℝ, (f : ℝ → ℂ) t * Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [gaborTransform_apply, Gabor.stft_eq_integral, ← integral_const_mul]
  have h2 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hg_sub : (fun t : ℝ ↦ (Gabor.gaussianWindowLp : ℝ → ℂ) (t - x)) =ᵐ[volume]
      fun t : ℝ ↦ Gabor.gaussianWindow (t - x) :=
    (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
      Gabor.coeFn_gaussianWindowLp
  refine integral_congr_ae ?_
  filter_upwards [hg_sub] with t ht
  rw [ht, Gabor.star_gaussianWindow, Gabor.gaussianWindow_apply, Complex.ofReal_mul,
    Complex.ofReal_pow, ← neg_mul (Real.pi : ℂ)]
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
        ((f : ℝ → ℂ) t * ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)))
      = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          ((f : ℝ → ℂ) t * Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h2, one_mul]

/-- Exact Bargmann--Gabor relation `𝒢f(z.re, -z.im) * bargmannEta z = 2^{-1/4} * B_π f z`. -/
theorem gaborTransform_mul_bargmannEta (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    gaborTransform f z.re (-z.im) * Gabor.bargmannEta z =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * Gabor.bargmannTransformPi f z := by
  rw [gaborTransform_apply, mul_assoc, Gabor.stft_gaussianWindowLp_mul_bargmannEta]

/-- Global phase equivalence preserves `‖gaborTransform f x ω‖`. -/
theorem norm_gaborTransform_of_lpPhaseEquiv {f h : Lp ℂ 2 (volume : Measure ℝ)}
    (hfh : Gabor.LpPhaseEquiv f h) (x ω : ℝ) :
    ‖gaborTransform f x ω‖ = ‖gaborTransform h x ω‖ := by
  rw [gaborTransform_apply, gaborTransform_apply, norm_mul, norm_mul,
    Gabor.norm_stft_of_lpPhaseEquiv Gabor.gaussianWindowLp hfh]

/-- A subset `U ⊆ ℂ ≃ ℝ²` is a uniqueness set for the Gabor phase retrieval problem in
`X ⊆ L²(ℝ, ℂ)` if `‖𝒢f(u)‖ = ‖𝒢h(u)‖` on `U` implies `Gabor.LpPhaseEquiv f h` for all
`f, h ∈ X`. -/
def IsGaborPhaseRetrievalSet (X : Set (Lp ℂ 2 (volume : Measure ℝ))) (U : Set ℂ) : Prop :=
  ∀ f ∈ X, ∀ h ∈ X,
    (∀ u ∈ U, ‖gaborTransform f u.re u.im‖ = ‖gaborTransform h u.re u.im‖) → Gabor.LpPhaseEquiv f h

/-- Definitional equation for `IsGaborPhaseRetrievalSet`. -/
theorem isGaborPhaseRetrievalSet_def (X : Set (Lp ℂ 2 (volume : Measure ℝ))) (U : Set ℂ) :
    IsGaborPhaseRetrievalSet X U =
      (∀ f ∈ X, ∀ h ∈ X,
        (∀ u ∈ U, ‖gaborTransform f u.re u.im‖ = ‖gaborTransform h u.re u.im‖) →
          Gabor.LpPhaseEquiv f h) := by rfl

/-- Characterization of `IsGaborPhaseRetrievalSet`. -/
@[simp, grind =]
theorem isGaborPhaseRetrievalSet_iff {X : Set (Lp ℂ 2 (volume : Measure ℝ))} {U : Set ℂ} :
    IsGaborPhaseRetrievalSet X U ↔
      ∀ f ∈ X, ∀ h ∈ X,
        (∀ u ∈ U, ‖gaborTransform f u.re u.im‖ = ‖gaborTransform h u.re u.im‖) →
          Gabor.LpPhaseEquiv f h := by rfl

/-- Monotonicity of `IsGaborPhaseRetrievalSet` in the sampling set `U`. -/
theorem IsGaborPhaseRetrievalSet.mono {X : Set (Lp ℂ 2 (volume : Measure ℝ))} {U₁ U₂ : Set ℂ}
    (hsub : U₁ ⊆ U₂) (hU : IsGaborPhaseRetrievalSet X U₁) : IsGaborPhaseRetrievalSet X U₂ :=
  fun f hf h hh heq ↦ hU f hf h hh fun u hu ↦ heq u (hsub hu)

/-- Antitonicity of `IsGaborPhaseRetrievalSet` in the signal class `X`. -/
theorem IsGaborPhaseRetrievalSet.anti_class {X₁ X₂ : Set (Lp ℂ 2 (volume : Measure ℝ))}
    {U : Set ℂ} (hsub : X₁ ⊆ X₂) (hU : IsGaborPhaseRetrievalSet X₂ U) :
    IsGaborPhaseRetrievalSet X₁ U :=
  fun f hf h hh heq ↦ hU f (hsub hf) h (hsub hh) heq

/-- Subclass `L²(ℝ, ℝ)` of almost-everywhere real-valued functions in `L²(ℝ, ℂ)`. -/
def realL2 : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0}

/-- Membership characterization for `realL2`. -/
@[simp, grind =]
theorem mem_realL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ realL2 ↔ ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0 := by rfl

/-- Subclass `L²_e(ℝ)` of almost-everywhere even functions in `L²(ℝ, ℂ)`. -/
def evenL2 : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | ∀ᵐ t : ℝ, (f : ℝ → ℂ) (-t) = (f : ℝ → ℂ) t}

/-- Membership characterization for `evenL2`. -/
@[simp, grind =]
theorem mem_evenL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ evenL2 ↔ ∀ᵐ t : ℝ, (f : ℝ → ℂ) (-t) = (f : ℝ → ℂ) t := by rfl

/-- Subclass `L²_e(ℝ, ℝ)` of almost-everywhere even real-valued functions in `L²(ℝ, ℂ)`. -/
def evenRealL2 : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  evenL2 ∩ realL2

/-- Membership characterization for `evenRealL2`. -/
@[simp, grind =]
theorem mem_evenRealL2_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ evenRealL2 ↔
      (∀ᵐ t : ℝ, (f : ℝ → ℂ) (-t) = (f : ℝ → ℂ) t) ∧
      (∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0) := by rfl

/-- Class `S_-` of even entire functions on `ℂ`. -/
def symEven : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ ∀ z : ℂ, F (-z) = F z}

/-- Membership characterization for `symEven`. -/
@[simp, grind =]
theorem mem_symEven_iff {F : ℂ → ℂ} :
    F ∈ symEven ↔ Differentiable ℂ F ∧ ∀ z : ℂ, F (-z) = F z := by rfl

/-- Class `S^*` of conjugate-symmetric entire functions `F^*(z) = F(z)` on `ℂ`. -/
def symConj : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ ∀ z : ℂ, starRingEnd ℂ (F (starRingEnd ℂ z)) = F z}

/-- Membership characterization for `symConj`. -/
@[simp, grind =]
theorem mem_symConj_iff {F : ℂ → ℂ} :
    F ∈ symConj ↔ Differentiable ℂ F ∧ ∀ z : ℂ, starRingEnd ℂ (F (starRingEnd ℂ z)) = F z := by
  rfl

/-- Class `S^*_- = S_- ∩ S^*` of even conjugate-symmetric entire functions on `ℂ`. -/
def symEvenConj : Set (ℂ → ℂ) :=
  symEven ∩ symConj

/-- Membership characterization for `symEvenConj`. -/
@[simp, grind =]
theorem mem_symEvenConj_iff {F : ℂ → ℂ} :
    F ∈ symEvenConj ↔
      Differentiable ℂ F ∧ (∀ z : ℂ, F (-z) = F z) ∧
      (∀ z : ℂ, starRingEnd ℂ (F (starRingEnd ℂ z)) = F z) := by
  simp only [symEvenConj, Set.mem_inter_iff, mem_symEven_iff, mem_symConj_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩

/-- A set `Λ ⊆ ℂ` is a `1/2`-Liouville set for `V ⊆ O(ℂ)` if `Λ ∪ conj Λ` is a Liouville set for
`V`. -/
def IsHalfLiouvilleSet (V : Set (ℂ → ℂ)) (Λ : Set ℂ) : Prop :=
  IsLiouvilleSet V (Λ ∪ (starRingEnd ℂ '' Λ))

/-- Definitional equation for `IsHalfLiouvilleSet`. -/
theorem isHalfLiouvilleSet_def (V : Set (ℂ → ℂ)) (Λ : Set ℂ) :
    IsHalfLiouvilleSet V Λ = IsLiouvilleSet V (Λ ∪ (starRingEnd ℂ '' Λ)) := by rfl

/-- Characterization of `IsHalfLiouvilleSet`. -/
@[simp, grind =]
theorem isHalfLiouvilleSet_iff {V : Set (ℂ → ℂ)} {Λ : Set ℂ} :
    IsHalfLiouvilleSet V Λ ↔ IsLiouvilleSet V (Λ ∪ (starRingEnd ℂ '' Λ)) := by rfl

/-- Specialization of `IsHalfLiouvilleSet` to `Complex.BargmannFockSpace α`. -/
def IsFockHalfLiouvilleSet (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) : Prop :=
  IsHalfLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ

/-- Definitional equation for `IsFockHalfLiouvilleSet`. -/
theorem isFockHalfLiouvilleSet_def (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) :
    IsFockHalfLiouvilleSet α Λ =
      IsHalfLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ := by
  rfl

/-- Characterization of `IsFockHalfLiouvilleSet`. -/
@[simp, grind =]
theorem isFockHalfLiouvilleSet_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    IsFockHalfLiouvilleSet α Λ ↔ IsFockLiouvilleSet α (Λ ∪ (starRingEnd ℂ '' Λ)) := by rfl

/-- A set `Λ ⊆ ℂ` is a `1/4`-Liouville set for `V ⊆ O(ℂ)` if `Λ ∪ conj Λ ∪ (-Λ) ∪ (-conj Λ)` is
a Liouville set for `V`. -/
def IsQuarterLiouvilleSet (V : Set (ℂ → ℂ)) (Λ : Set ℂ) : Prop :=
  IsLiouvilleSet V
    (Λ ∪ (starRingEnd ℂ '' Λ) ∪ (Neg.neg '' Λ) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ)))

/-- Definitional equation for `IsQuarterLiouvilleSet`. -/
theorem isQuarterLiouvilleSet_def (V : Set (ℂ → ℂ)) (Λ : Set ℂ) :
    IsQuarterLiouvilleSet V Λ =
      IsLiouvilleSet V
        (Λ ∪ (starRingEnd ℂ '' Λ) ∪ (Neg.neg '' Λ) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ))) := by
  rfl

/-- Characterization of `IsQuarterLiouvilleSet`. -/
@[simp, grind =]
theorem isQuarterLiouvilleSet_iff {V : Set (ℂ → ℂ)} {Λ : Set ℂ} :
    IsQuarterLiouvilleSet V Λ ↔
      IsLiouvilleSet V
        (Λ ∪ (starRingEnd ℂ '' Λ) ∪ (Neg.neg '' Λ) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ))) := by
  rfl

/-- Specialization of `IsQuarterLiouvilleSet` to `Complex.BargmannFockSpace α`. -/
def IsFockQuarterLiouvilleSet (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) : Prop :=
  IsQuarterLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ

/-- Definitional equation for `IsFockQuarterLiouvilleSet`. -/
theorem isFockQuarterLiouvilleSet_def (α : ℝ) [Fact (0 < α)] (Λ : Set ℂ) :
    IsFockQuarterLiouvilleSet α Λ =
      IsQuarterLiouvilleSet (Set.range fun F : Complex.BargmannFockSpace α ↦ (F : ℂ → ℂ)) Λ := by
  rfl

/-- Characterization of `IsFockQuarterLiouvilleSet`. -/
@[simp, grind =]
theorem isFockQuarterLiouvilleSet_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    IsFockQuarterLiouvilleSet α Λ ↔
      IsFockLiouvilleSet α
        (Λ ∪ (starRingEnd ℂ '' Λ) ∪ (Neg.neg '' Λ) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ))) := by
  rfl

/-- Diagonal `2 × 2` generator matrix `diag(p, q)` for rectangular reflection-invariant lattices. -/
def rectLatticeMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => q

/-- Centered rectangular `2 × 2` generator matrix `[p, p; q, -q]` for diamond
reflection-invariant lattices. -/
def diagSymLatticeMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p
    | 0, 1 => p
    | 1, 0 => q
    | 1, 1 => -q

/-- Determinant of `rectLatticeMatrix p q` is `p * q`. -/
@[simp]
theorem det_rectLatticeMatrix (p q : ℝ) : (rectLatticeMatrix p q).det = p * q := by
  simp [rectLatticeMatrix, Matrix.det_fin_two]

/-- Determinant of `diagSymLatticeMatrix p q` is `-2 * p * q`. -/
@[simp]
theorem det_diagSymLatticeMatrix (p q : ℝ) : (diagSymLatticeMatrix p q).det = -2 * p * q := by
  simp [diagSymLatticeMatrix, Matrix.det_fin_two]; ring

/-- Membership in `Complex.realMatrixLattice (rectLatticeMatrix p q)`. -/
@[simp]
theorem mem_realMatrixLattice_rectLatticeMatrix_iff {p q : ℝ} {z : ℂ} :
    z ∈ Complex.realMatrixLattice (rectLatticeMatrix p q) ↔
      ∃ m n : ℤ, z = ((p * (m : ℝ) : ℝ) : ℂ) + ((q * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.mem_realMatrixLattice_iff]
  simp [rectLatticeMatrix]

/-- Membership in `Complex.realMatrixLattice (diagSymLatticeMatrix p q)`. -/
@[simp]
theorem mem_realMatrixLattice_diagSymLatticeMatrix_iff {p q : ℝ} {z : ℂ} :
    z ∈ Complex.realMatrixLattice (diagSymLatticeMatrix p q) ↔
      ∃ m n : ℤ, z = ((p * (m : ℝ) + p * (n : ℝ) : ℝ) : ℂ) +
        ((q * (m : ℝ) - q * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.mem_realMatrixLattice_iff]
  simp [diagSymLatticeMatrix, sub_eq_add_neg]

/-- The family `ℒ` of planar lattices invariant under reflection across either coordinate axis. -/
def reflectionInvariantLattices : Set (Set ℂ) :=
  {Λ | ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧
    (Λ = Complex.realMatrixLattice (rectLatticeMatrix p q) ∨
      Λ = Complex.realMatrixLattice (diagSymLatticeMatrix p q))}

/-- Membership characterization for `reflectionInvariantLattices`. -/
theorem mem_reflectionInvariantLattices_iff {Λ : Set ℂ} :
    Λ ∈ reflectionInvariantLattices ↔
      ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧
        (Λ = Complex.realMatrixLattice (rectLatticeMatrix p q) ∨
          Λ = Complex.realMatrixLattice (diagSymLatticeMatrix p q)) := by rfl

/-- Any lattice in `reflectionInvariantLattices` is invariant under complex conjugation. -/
theorem conj_mem_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) {z : ℂ} (hz : z ∈ Λ) :
    starRingEnd ℂ z ∈ Λ := by
  rcases hΛ with ⟨p, q, _, _, rfl | rfl⟩ <;>
    rw [Complex.mem_realMatrixLattice_iff] at hz ⊢ <;>
    rcases hz with ⟨m, n, rfl⟩
  · refine ⟨m, -n, Complex.ext ?_ ?_⟩ <;>
      simp [rectLatticeMatrix]
  · refine ⟨n, m, Complex.ext ?_ ?_⟩ <;>
      simp [diagSymLatticeMatrix]; ring

/-- Any lattice in `reflectionInvariantLattices` is invariant under negation. -/
theorem neg_mem_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) {z : ℂ} (hz : z ∈ Λ) : -z ∈ Λ := by
  rcases hΛ with ⟨p, q, _, _, rfl | rfl⟩ <;>
    rw [Complex.mem_realMatrixLattice_iff] at hz ⊢ <;>
    rcases hz with ⟨m, n, rfl⟩
  · refine ⟨-m, -n, Complex.ext ?_ ?_⟩ <;> simp [rectLatticeMatrix]
  · refine ⟨-m, -n, Complex.ext ?_ ?_⟩ <;> simp [diagSymLatticeMatrix] <;> ring

/-- Any lattice in `reflectionInvariantLattices` has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) : Complex.HasBoundedDiskCounts Λ := by
  rcases hΛ with ⟨p, q, hp, hq, rfl | rfl⟩
  · exact Complex.hasBoundedDiskCounts_realMatrixLattice (by simp [hp, hq])
  · exact Complex.hasBoundedDiskCounts_realMatrixLattice (by simp [hp, hq])

/-- Any lattice in `reflectionInvariantLattices` is countable. -/
theorem countable_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) : Λ.Countable := by
  rcases hΛ with ⟨p, q, _, _, rfl | rfl⟩
  · refine (Set.countable_range fun mn : ℤ × ℤ ↦
      ((rectLatticeMatrix p q 0 0 * mn.1 + rectLatticeMatrix p q 0 1 * mn.2 : ℝ) : ℂ) +
      ((rectLatticeMatrix p q 1 0 * mn.1 + rectLatticeMatrix p q 1 1 * mn.2 : ℝ) : ℂ) *
        Complex.I).mono ?_
    intro z hz
    obtain ⟨m, n, rfl⟩ := (Complex.mem_realMatrixLattice_iff _ _).mp hz
    exact ⟨(m, n), rfl⟩
  · refine (Set.countable_range fun mn : ℤ × ℤ ↦
      ((diagSymLatticeMatrix p q 0 0 * mn.1 + diagSymLatticeMatrix p q 0 1 * mn.2 : ℝ) : ℂ) +
      ((diagSymLatticeMatrix p q 1 0 * mn.1 + diagSymLatticeMatrix p q 1 1 * mn.2 : ℝ) : ℂ) *
        Complex.I).mono ?_
    intro z hz
    obtain ⟨m, n, rfl⟩ := (Complex.mem_realMatrixLattice_iff _ _).mp hz
    exact ⟨(m, n), rfl⟩

/-- Reproducing kernel metric `dist_α(z, w) = ‖k_z - k_w‖_{F_α(ℂ^d)}` on `ℂ^d`. -/
def fockKernelDist (α : ℝ) [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) : ℝ :=
  ‖Complex.multiFockKernel α z - Complex.multiFockKernel α w‖

/-- Definitional equation for `fockKernelDist`. -/
theorem fockKernelDist_def (α : ℝ) [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    fockKernelDist α z w = ‖Complex.multiFockKernel α z - Complex.multiFockKernel α w‖ := by rfl

/-- Evaluation of `fockKernelDist`. -/
@[simp, grind =]
theorem fockKernelDist_apply (α : ℝ) [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    fockKernelDist α z w = ‖Complex.multiFockKernel α z - Complex.multiFockKernel α w‖ := by rfl

/-- Nonnegativity of `fockKernelDist`. -/
theorem fockKernelDist_nonneg (α : ℝ) [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    0 ≤ fockKernelDist α z w := norm_nonneg _

/-- Symmetry of `fockKernelDist`. -/
theorem fockKernelDist_symm (α : ℝ) [Fact (0 < α)] {d : ℕ} (z w : Fin d → ℂ) :
    fockKernelDist α z w = fockKernelDist α w z := by
  simp only [fockKernelDist_apply, norm_sub_rev]

/-- One-dimensional reproducing kernel metric `‖k_z - k_w‖_{F_α(ℂ)}`. -/
def fockKernelDist1 (α : ℝ) [Fact (0 < α)] (z w : ℂ) : ℝ :=
  ‖Complex.fockKernel α z - Complex.fockKernel α w‖

/-- Definitional equation for `fockKernelDist1`. -/
theorem fockKernelDist1_def (α : ℝ) [Fact (0 < α)] (z w : ℂ) :
    fockKernelDist1 α z w = ‖Complex.fockKernel α z - Complex.fockKernel α w‖ := by rfl

/-- Evaluation of `fockKernelDist1`. -/
@[simp, grind =]
theorem fockKernelDist1_apply (α : ℝ) [Fact (0 < α)] (z w : ℂ) :
    fockKernelDist1 α z w = ‖Complex.fockKernel α z - Complex.fockKernel α w‖ := by rfl

/-- Directional derivative `δ_θ[Q](z) = d/dt|_{t=0} Q(z + t e^{iθ})` for `Q : ℂ → ℝ`. -/
def dirDeriv (θ : ℝ) (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun t : ℝ ↦ Q (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0

/-- Definitional equation for `dirDeriv`. -/
theorem dirDeriv_def (θ : ℝ) (Q : ℂ → ℝ) (z : ℂ) :
    dirDeriv θ Q z =
      deriv (fun t : ℝ ↦ Q (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 := by rfl

/-- Evaluation of `dirDeriv`. -/
@[simp, grind =]
theorem dirDeriv_apply (θ : ℝ) (Q : ℂ → ℝ) (z : ℂ) :
    dirDeriv θ Q z =
      deriv (fun t : ℝ ↦ Q (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 := by rfl

end Papers.arxiv_2308_00385
